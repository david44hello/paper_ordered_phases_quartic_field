-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.LatitudeGeoCubicGreen

/-! The Fourier formula of the lattice kernel is the Green function of the infinite cubic lattice. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts QuarticField

theorem match_step (z : QuarticField.Site) (k : Fin 3) :
    Charts.Grid.step z (k,true) = z + Pi.single k 1 ∧ Charts.Grid.step z (k,false) = z - Pi.single k 1 := by
  constructor <;> funext j <;> by_cases h : j = k
  · subst h; simp [Charts.Grid.step]
  · simp [Charts.Grid.step,h]
  · subst h; simp [Charts.Grid.step,sub_eq_add_neg]
  · simp [Charts.Grid.step,h]

theorem match_green (n : ℕ) : IsGreen (QuarticField.mesh n) (QuarticField.green n) := by
  have hh := QuarticField.mesh_pos n
  have hr : CubicWindow.E (QuarticField.mesh n) = (Cubic.reference hh).E := by
    refine Cubic.unique hh ⟨11664/QuarticField.mesh n,fun z => ?_⟩ (CubicWindow.E_equation hh)
    rw [abs_of_nonneg (CubicWindow.E_nn hh z)]
    exact CubicWindow.E_mesh hh z
  rw [CubicWindow.green_eq]
  refine ⟨?_,CubicWindow.E_nn hh,fun z => ?_⟩
  · rw [hr]
    by_contra hs
    have hn : ¬Summable (fun z => QuarticField.mesh n ^ 3 * (Cubic.reference hh).E z) := fun h =>
      hs ((summable_mul_left_iff (pow_pos hh 3).ne').mp h)
    have hm := Cubic.mass hh
    rw [tsum_eq_zero_of_not_summable hn] at hm
    exact zero_ne_one hm
  · have h := CubicWindow.E_equation hh z
    rw [CubicWindow.lap_split] at h
    simp only [(match_step z _).1,(match_step z _).2] at h
    have hs : (QuarticField.mesh n)^(-2:ℤ) * ∑ d : Fin 3, (2*CubicWindow.E (QuarticField.mesh n) z -
        CubicWindow.E (QuarticField.mesh n) (z + Pi.single d 1) -
          CubicWindow.E (QuarticField.mesh n) (z - Pi.single d 1)) =
        ∑ d : Fin 3, ((CubicWindow.E (QuarticField.mesh n) z -
          CubicWindow.E (QuarticField.mesh n) (z + Pi.single d 1))/(QuarticField.mesh n)^2 +
          (CubicWindow.E (QuarticField.mesh n) z -
            CubicWindow.E (QuarticField.mesh n) (z - Pi.single d 1))/(QuarticField.mesh n)^2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show (-2:ℤ) = -(2:ℕ) by norm_num,zpow_neg,zpow_natCast]
      field_simp
      ring
    rw [one_mul,hs,h,Walk.hit]
    rw [show (-3:ℤ) = -(3:ℕ) by norm_num,zpow_neg,zpow_natCast]
    split <;> simp

end Ordered.Profile.Built
end
