-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderRow

/-! Section 19. Control the square-root remainder in the fourth
row on each punctured unit shell, uniformly in the inner cutoff. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
namespace Ordered.FiniteParts.Flux
open Ordered.Curvature Ordered.Singular

variable {R η : ℝ}

def major (r : ℝ) := (Iic (1:ℝ)).indicator (fun t => √t / t^3) r

theorem major_E3 :
    Integrable (fun z : E3 => major ‖z‖) volume ∧ (∫ z : E3, major ‖z‖) = 8*π := by
  have h := integrableOn_and_setIntegral_sqrt_div_cube_unitBall_R3 0
  simp only [sub_zero] at h
  have he : (fun z : E3 => major ‖z‖) =
      (closedBall (0:E3) 1).indicator (fun z => √‖z‖ / ‖z‖^3) := by
    funext z
    by_cases hz : ‖z‖ ≤ 1 <;> simp [major,indicator,hz,mem_closedBall,dist_zero_right]
  rw [he,integral_indicator measurableSet_closedBall]
  exact ⟨((integrableOn_congr_set_ae (ball_ae_eq_closedBall_R3 0 1)).mp h.1).integrable_indicator
    measurableSet_closedBall,(setIntegral_congr_set (ball_ae_eq_closedBall_R3 0 1)).symm.trans h.2⟩

theorem major_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ major r := by
  by_cases h : r ≤ 1
  · rw [major,indicator_of_mem (show r ∈ Iic 1 from h)]
    positivity
  simp [major,h]

theorem annulus_bound (hR : 0 < R) (x : Cyl R) (hη : 0 ≤ η) :
    IntegrableOn (fun y => √(chord x y) * (yukawaG (chord x y))^3)
      {y | η < chord x y ∧ chord x y ≤ 1} (cylMeasure R) ∧
    (∫ y in {y | η < chord x y ∧ chord x y ≤ 1},
      √(chord x y) * (yukawaG (chord x y))^3 ∂cylMeasure R) ≤ 1/(8*π^2) := by
  let f := fun y => √(chord x y) * (yukawaG (chord x y))^3
  let g := fun y => (1/(4*π)^3) * major (chord x y)
  let A := {y | η < chord x y ∧ chord x y ≤ 1}
  have hm : Measurable major :=
    Measurable.indicator (by fun_prop) measurableSet_Iic
  obtain ⟨hi,hv⟩ := radial hR x hm (fun _ hr => major_nonneg hr) major_E3.1
  have hg : Integrable g (cylMeasure R) := hi.const_mul _
  have hn (y) : 0 ≤ g y :=
    mul_nonneg (by positivity) (major_nonneg (cylDist_nonneg ..))
  have hd : Measurable (chord x) := chord_at x
  have hf : Measurable f := by unfold f yukawaG; fun_prop
  have he (y) (hy : y ∈ A) : ‖f y‖ ≤ g y := by
    let r := chord x y
    have hr : 0 < r := hη.trans_lt hy.1
    have hG : 0 ≤ yukawaG r := by unfold yukawaG; positivity
    have ht : yukawaG r ≤ 1/(4*π*r) := div_le_div_of_nonneg_right
      (exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)) (by positivity)
    change ‖√r * (yukawaG r)^3‖ ≤ 1/(4*π)^3 * major r
    rw [Real.norm_of_nonneg (by positivity),major,indicator_of_mem (show r ∈ Iic 1 from hy.2)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG ht 3) (sqrt_nonneg r)).trans_eq ?_
    ring
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hd).inter
    (measurableSet_le hd measurable_const)
  have ha : IntegrableOn f A (cylMeasure R) :=
    hg.integrableOn.mono' hf.aestronglyMeasurable
      ((ae_restrict_mem hA).mono he)
  have hle : f ≤ᵐ[(cylMeasure R).restrict A] g := by
    filter_upwards [ae_restrict_mem hA] with y hy
    exact (le_abs_self (f y)).trans ((Real.norm_eq_abs (f y)).symm.le.trans (he y hy))
  refine ⟨ha,(integral_mono_ae ha hg.integrableOn hle).trans ?_⟩
  refine (setIntegral_le_integral hg (ae_of_all _ hn)).trans ?_
  unfold g
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hv.trans_eq major_E3.2) (by positivity : 0 ≤ 1/(4*π)^3)).trans_eq ?_
  field_simp
  ring

end Ordered.FiniteParts.Flux
end
