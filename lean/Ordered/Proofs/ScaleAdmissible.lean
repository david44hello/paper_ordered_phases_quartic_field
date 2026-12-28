-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicPair

/-! Inputs to the fixed-time convergence proof of the third polynomial. Moment bounds pass from points of the common space to all cells of positive volume. -/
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
variable (G : ℕ → Grid ν d a b)

open Along
variable [IsProbabilityMeasure γ]
    {P : ℝ → X × X → ℝ}
    {Y X' : ∀ n, Ω → (G n).I → ℝ}

def increment (Y : ∀ n, Ω → (G n).I → ℝ) (n : ℕ) (i j : (G n).I) (z : Ω) :=
  Y n z i - Y n z j

structure Admissible (γ : Measure Ω) (s : ℝ) (Y : ∀ n, Ω → (G n).I → ℝ) : Prop where
  meas : ∀ n, Measurable (Y n)
  random : Random γ ν (extension G Y)
  trace : ∃ D, ∀ n t, t ∈ Ioc 0 s⁻¹ →
    (∫ z, ∑ i, ∑ j, heatWeight G n t i j * increment G Y n i j z ^ 128 ∂γ) ≤ D * √t

omit [IsFiniteMeasure ν] in
lemma site_exists (n : ℕ) (i : (G n).I) : ∃ x, (G n).cells.site x = i := by
  by_contra h
  have he : {x | (G n).cells.site x = i} = ∅ :=
    eq_empty_of_forall_notMem (fun x hx => h ⟨x,hx⟩)
  have hp := (G n).mesh.valid.pos i
  rw [(G n).cells.mass,he,measureReal_empty,mul_zero] at hp
  exact (lt_irrefl _ hp)

omit [IsProbabilityMeasure γ] [IsFiniteMeasure ν] in
lemma moments (hr : Random γ ν (extension G Y)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i, Integrable (fun z => Y n z i ^ (2*r)) γ ∧
      (∫ z, Y n z i ^ (2*r) ∂γ) ≤ C := by
  obtain ⟨C,hc,h⟩ := hr.bounds r
  refine ⟨C,hc,fun n i => ?_⟩
  obtain ⟨x,rfl⟩ := site_exists G n i
  exact h n x

omit [IsProbabilityMeasure γ] [IsFiniteMeasure ν] in
lemma pair_moments {W : ∀ n, (G n).I → (G n).I → Ω → ℝ}
    (hr : Random γ (ν.prod ν) (pairField G W)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i j, Integrable (fun z => W n i j z ^ (2*r)) γ ∧
      (∫ z, W n i j z ^ (2*r) ∂γ) ≤ C := by
  obtain ⟨C,hc,h⟩ := hr.bounds r
  refine ⟨C,hc,fun n i j => ?_⟩
  obtain ⟨x,rfl⟩ := site_exists G n i
  obtain ⟨y,rfl⟩ := site_exists G n j
  exact h n (x,y)

theorem increment_mean {U : ∀ n, (G n).I → (G n).I → Ω → ℝ}
    (hp : HeatLimit G P) (hs : 1 ≤ s) (hY : Admissible G γ s Y)
    (hU : Random γ (ν.prod ν) (pairField G U)) :
    Mean γ (fun n z => Scale.pair (G n).mesh.G.w (fun i j =>
      (G n).system.kernel s i j ^ 3 * (U n i j z * (Y n z i-Y n z j)))) := by
  have hv : Random γ (ν.prod ν) (pairField G (increment G Y)) :=
    hY.random.left.sub hY.random.right
  obtain ⟨C,hC,hc⟩ := pair_moments G hU 1
  obtain ⟨D,hD⟩ := hY.trace
  have hu (n) (i j : (G n).I) : Measurable (U n i j) := by
    obtain ⟨x,rfl⟩ := site_exists G n i
    obtain ⟨y,rfl⟩ := site_exists G n j
    obtain ⟨_,_,h⟩ := hU.lim
    exact (h.meas n).comp (measurable_id.prodMk (measurable_const (a := (x,y))))
  refine cubic G (times G U (increment G Y)) hp hs (hU.mul hv)
    (K := flowCap d a * (d*(C+1)+D)) ?_
  intro n t ht
  have hm (i : (G n).I) := (measurable_pi_apply i).comp (hY.meas n)
  obtain ⟨_,_,hij⟩ := pair_moments G hv 64
  exact test_bound G (U := U) (W := increment G Y) (D := D) hs n ht hC (hu n)
    (fun i j => (hm i).sub (hm j)) (hc n) (fun i j => (hij n i j).1) (hD n t ht)

end Grid

end Ordered.ScaleEvolution
end
