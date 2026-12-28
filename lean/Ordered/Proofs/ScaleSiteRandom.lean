-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScalePairKernels
public import Ordered.Proofs.ScaleRandomProduct

/-! Convergence of local polynomial derivatives at random fields satisfying the coupled moment bounds. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

variable {P : ℝ → X × X → ℝ}

open Along

def extension (f : ∀ n, Ω → (G n).I → ℝ) (n : ℕ) (z : Ω × X) :=
  f n z.1 ((G n).cells.site z.2)

def current (hq : 1 ≤ q) (n : ℕ) := Site.current ((G n).mesh.concrete hq) q

theorem wick_data (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    Along.Bounded ν (quartic G) ∧ Along.Bounded ν (mass G) ∧
      Along.Bounded ν (diagonal G q) := by
  obtain ⟨D,hD,hd⟩ := diagonal_limit G hp hq
  exact ⟨⟨_,hc.coupling_meas,hc.lambda,d,quartic_bound G⟩,
    ⟨_,hc.residual_meas,hc.massLimit,d,mass_bound G⟩,⟨D,hD,hd,_,diagonal_bound G hq⟩⟩

theorem low_random (hp : HeatLimit G P) (hq : 1 ≤ q) :
    Random F.prob.toMeasure ν (extension G (fun n => noise G n 0 q)) := by
  have he := in_measure G F hp (le_refl (0:ℝ)) (zero_le_one.trans hq)
  rw [zero_add] at he
  have hd : 0 ≤ varianceCap d a q :=
    by
      have hu := (G 0).mesh.bounds.nonneg
      unfold varianceCap freeConst Scale.Graph.sliceBound
      positivity
  exact ⟨he,fun r => ⟨_,mul_nonneg (moment_nonneg r) (pow_nonneg hd r),
    fun n x => moment_site G F hq n r ((G n).cells.site x)⟩⟩

variable [IsProbabilityMeasure γ] {Y : ∀ n, Ω → (G n).I → ℝ}

theorem deriv_one (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hY : Random γ ν (extension G Y)) :
    Random γ ν (extension G (fun n z i => (current G hq n).deriv₁ i (Y n z i))) := by
  obtain ⟨hk,hb,hd⟩ := wick_data G hp hc hq
  have h1 := ((Random.const γ ν 4).mul (Random.spatial hk)).mul
    ((hY.pow 3).sub (((Random.const γ ν 3).mul (Random.spatial hd)).mul hY))
  exact h1.add (((Random.const γ ν 2).mul (Random.spatial hb)).mul hY)

theorem deriv_two (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hY : Random γ ν (extension G Y)) :
    Random γ ν (extension G (fun n z i => (current G hq n).deriv₂ i (Y n z i))) := by
  obtain ⟨hk,hb,hd⟩ := wick_data G hp hc hq
  have h1 := ((Random.const γ ν 12).mul (Random.spatial hk)).mul
    ((hY.pow 2).sub (Random.spatial hd))
  exact h1.add ((Random.const γ ν 2).mul (Random.spatial hb))

theorem pair_mean {K : ∀ n, (G n).I → (G n).I → ℝ}
    {Z : ∀ n, Ω → (G n).I → (G n).I → ℝ}
    (hp : HeatLimit G P)
    (hk : Mean (ν.prod ν) (fun n p => K n ((G n).cells.site p.1) ((G n).cells.site p.2)))
    (hz : Random γ (ν.prod ν) (fun n p => Z n p.1 ((G n).cells.site p.2.1)
      ((G n).cells.site p.2.2))) :
    Mean γ (fun n z => Scale.pair (G n).mesh.G.w (fun i j => K n i j * Z n z i j)) := by
  have hd := (density_pair_bound G hp).pull Prod.snd measurable_snd
    (Measure.quasiMeasurePreserving_snd (μ := γ))
  exact (((hz.product hk).weight hd).rows).congr fun n z =>
    integrate_pair G n (fun i j => K n i j * Z n z i j)

end Grid

end Ordered.ScaleEvolution
end
