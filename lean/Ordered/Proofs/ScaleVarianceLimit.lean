-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleShiftedLimit

/-! Strong resolvent convergence determines the diagonal Wick subtraction through the mixed product of the two resolvent rows. -/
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

variable {P : ℝ → X × X → ℝ}

def diagonal (q : ℝ) (n : ℕ) (x : X) :=
  let i := (G n).cells.site x
  (G n).mesh.valid.C i i - (G n).system.kernel q i i

lemma diagonal_bound (hq : 1 ≤ q) (n : ℕ) (x : X) :
    |diagonal G q n x| ≤ varianceCap d a q := by
  let i := (G n).cells.site x
  change |(G n).mesh.valid.C i i - (G n).system.kernel q i i| ≤ _
  rw [← (G n).sum_sq hq i,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (G n).coeff_bound hq i

theorem diagonal_limit (B : HeatLimit G P) (hq : 1 ≤ q) :
    ∃ D : X → ℝ, Measurable D ∧ Converges ν (diagonal G q) D := by
  have hs := zero_le_one.trans hq
  obtain ⟨U,hU,hu⟩ := B.shifted_limit (le_refl (0:ℝ))
  obtain ⟨V,hV,hv⟩ := B.shifted_limit hs
  let K (s : ℝ) := fun n => (G n).system.kernel s
  let Q := fun n => (G n).cells
  have hp : Converges (ν.prod ν) (Cells.second Q (fun _ _ => 1)) (fun _ => 1) := by
    refine (Moments.pull B.density_conv Prod.snd measurable_snd
      (Measure.quasiMeasurePreserving_snd (μ := ν))).congr ?_ (fun _ => rfl)
    intro n z
    simp [Cells.second,Q,density]
  have hb (n : ℕ) : ∀ᵐ z ∂ν.prod ν, |Cells.second Q (fun _ _ => 1) n z| ≤ B.D^2 := by
    filter_upwards with z
    simpa only [Cells.second,mul_one] using! B.density_le n z.2
  have hh := Cells.product_rows (U := K 0) (V := K q) Q hu hv hp hb
  let D := fun x => q * ∫ y, (1:ℝ) * (U (x,y) * V (x,y)) ∂ν
  have hm : Measurable D :=
    measurable_const.mul (measurable_const.mul (hU.mul hV)).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨D,hm,((Converges.const ν q).mul hh).congr ?_ (fun x => rfl)⟩
  intro n z
  let i := (G n).cells.site z
  have he := Modes.kernel_resolvent (G n).ortho hs i i
  have hc : diagonal G q n z =
      q * TruePair.comp (G n).mesh.G.w (K 0 n) (K q n) i i := by
    unfold diagonal
    dsimp only
    rw [← (G n).mass_one]
    unfold K
    linear_combination -he
  rw [hc]
  refine congrArg (q * ·) (Finset.sum_congr rfl fun j _ => ?_)
  change (G n).mesh.G.w j * K 0 n i j * (1 * K q n i j) = _
  rw [one_mul]
  exact congrArg (_ * ·) ((G n).system.symmetric q j i)

def quartic (n : ℕ) (x : X) := (G n).mesh.k ((G n).cells.site x)
def mass (n : ℕ) (x : X) := (G n).mesh.residual ((G n).cells.site x) / 2

structure Coefficients where
  coupling : X → ℝ
  residual : X → ℝ
  coupling_meas : Measurable coupling
  residual_meas : Measurable residual
  lambda : Converges ν (quartic G) coupling
  massLimit : Converges ν (mass G) residual

lemma quartic_bound (n : ℕ) (x : X) : |quartic G n x| ≤ d := by
  rw [quartic,abs_of_pos ((G n).mesh.positive _)]
  exact (G n).mesh.upper _

lemma mass_bound (n : ℕ) (x : X) : |mass G n x| ≤ d := by
  rw [mass,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [(G n).mesh.mass ((G n).cells.site x),(G n).mesh.base_nonneg]

end Grid

end Ordered.ScaleEvolution
end
