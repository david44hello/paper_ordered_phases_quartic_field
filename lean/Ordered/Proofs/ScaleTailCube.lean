-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailSquare

/-! Differentiate the cube before integrating. Its derivative is controlled by the heat kernel divided by the time. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace ResolventTail
variable {g : Model I} (b : TruePair.Block.Path g) {p : Heat g}
variable {s t u M : ℝ}

def drop (p : Heat g) (s : ℝ) (i j : I) :=
  b.C s i j ^ 3 - value b p s i j s⁻¹ ^ 3

def density (p : Heat g) (s : ℝ) (i j : I) (u : ℝ) :=
  3 * value b p s i j u ^ 2 * (exp (-(1+s)*u) * p.H u i j)

theorem integral_drop (he : HeatEquation p) (hs : 1 ≤ s) (i j : I) :
    IntegrableOn (density b p s i j) (Ioc 0 s⁻¹) ∧
    (∫ u in Ioc 0 s⁻¹, density b p s i j u) = drop b p s i j := by
  have hp := inv_nonneg.mpr (zero_le_one.trans hs)
  have hd (u) (hu : u ∈ uIcc 0 s⁻¹) := flow b he hs i j
    (show 0 ≤ u from ((uIcc_of_le hp) ▸ hu : u ∈ Icc 0 s⁻¹).1)
  have hc : ContinuousOn (value b p s i j) (uIcc 0 s⁻¹) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (density b p s i j) volume 0 s⁻¹ := by
    unfold density
    exact ((continuousOn_const.mul (hc.pow 2)).mul
      ((continuous_const.mul continuous_id).rexp.mul (p.diff i j).continuous).continuousOn).intervalIntegrable
  refine ⟨hi.1,?_⟩
  have hf (u) (hu : u ∈ uIcc 0 s⁻¹) :
      HasDerivAt (fun v => -(value b p s i j v ^ 3)) (density b p s i j u) u := by
    convert! ((hd u hu).pow 3).neg using 1
    norm_num [density]
  rw [← intervalIntegral.integral_of_le hp,intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi,
    init b he,drop]
  ring

theorem density_bound (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s)
    (hu : u ∈ Ioc 0 s⁻¹) (i j : I) :
    0 ≤ density b p s i j u ∧ density b p s i j u ≤ 24 * M^2 * (u⁻¹ * p.H u i j) := by
  have hh := p.nonneg _ hu.1.le i j
  have hm := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith : -(1+s) ≤ 0) hu.1.le)
  unfold density
  refine ⟨by positivity,?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (square_bound b he h hs hu i j) (by norm_num))
    (mul_le_of_le_one_left hh hm) (by positivity) (by have := hu.1; positivity)).trans_eq
      (by rw [div_eq_mul_inv]; ring)

end ResolventTail

end Ordered.ScaleEvolution
end
