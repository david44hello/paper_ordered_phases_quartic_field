-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientUniform

/-! The square root of a resolvent increment is Lipschitz in the initial
resolvent, with constant equal to the square root of the scale increment. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {E I : Type} {s h x y : ℝ}

open Real
namespace Overlap

def φ (h x : ℝ) := sqrt h * x / sqrt (1+h*x)

lemma φ_nonneg (h : ℝ) (hx : 0 ≤ x) : 0 ≤ φ h x := by
  unfold φ
  exact div_nonneg (mul_nonneg (sqrt_nonneg _) hx) (sqrt_nonneg _)

lemma φ_sq (hh : 0 ≤ h) (hx : 0 ≤ x) :
    (φ h x)^2 = h*x^2 / (1+h*x) := by
  rw [φ,div_pow,mul_pow,sq_sqrt hh,sq_sqrt (by positivity : 0 ≤ 1+h*x)]

lemma φ_mono (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ h x ≤ φ h y := by
  have hy := hx.trans hxy
  apply (sq_le_sq₀ (φ_nonneg h hx) (φ_nonneg h hy)).mp
  rw [φ_sq hh hx,φ_sq hh hy,
    div_le_div_iff₀ (by positivity : 0 < 1+h*x) (by positivity : 0 < 1+h*y),
    ← sub_nonneg]
  have he : h*y^2*(1+h*x) - h*x^2*(1+h*y) =
      h*(y-x)*(x+y+h*x*y) := by ring
  rw [he]
  exact mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hxy)) (by positivity)

lemma φ_sub_sq_le_of_le (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (φ h y - φ h x)^2 ≤ h*(y-x)^2 := by
  have hd : 1 ≤ sqrt (1+h*x) :=
    one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg hh hx))
  have he : sqrt (1+h*x) ≤ sqrt (1+h*y) :=
    sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hh))
  have hu : φ h y ≤ sqrt h * y / sqrt (1+h*x) :=
    div_le_div_of_nonneg_left (mul_nonneg (sqrt_nonneg h) (hx.trans hxy))
      (zero_lt_one.trans_le hd) he
  have hv : φ h y - φ h x ≤ sqrt h * (y-x) := by
    refine (sub_le_sub hu le_rfl).trans ?_
    rw [φ,← sub_div,← mul_sub]
    exact div_le_self (mul_nonneg (sqrt_nonneg h) (sub_nonneg.mpr hxy)) hd
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (φ_mono hh hx hxy)) hv 2).trans_eq ?_
  rw [mul_pow,sq_sqrt hh]

theorem φ_sub_sq_le (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (φ h x - φ h y)^2 ≤ h*(x-y)^2 := by
  rcases le_total y x with hxy|hxy
  · exact φ_sub_sq_le_of_le hh hy hxy
  · rw [sub_sq_comm (φ h x) (φ h y),sub_sq_comm x y]
    exact φ_sub_sq_le_of_le hh hx hxy

theorem φ_sq_le (hh : 0 ≤ h) (hx : 0 ≤ x) :
    (φ h x)^2 ≤ h*x^2 := by
  rw [φ_sq hh hx]
  exact div_le_self (mul_nonneg hh (sq_nonneg x))
    (le_add_of_nonneg_right (mul_nonneg hh hx))

theorem inc_eq_φ (M : Modes E I) (hs : 0 ≤ s) (hh : 0 ≤ h) (i : I) :
    M.inc s (s+h) i = φ h (M.r s i) := by
  have hr := (M.r_pos hs i).le
  have ha := add_pos_of_pos_of_nonneg (M.pos i) hs
  have hb := add_pos_of_pos_of_nonneg ha hh
  have hd : 0 < 1+h*M.r s i := by positivity
  have he : M.r s i - M.r (s+h) i = (φ h (M.r s i))^2 := by
    rw [φ_sq hh hr,eq_div_iff hd.ne']
    unfold Modes.r
    rw [← add_assoc]
    field_simp [ha.ne',hb.ne']; ring
  rw [Modes.inc,he,sqrt_sq (φ_nonneg h hr)]

end Overlap

end Ordered.ScaleEvolution
end
