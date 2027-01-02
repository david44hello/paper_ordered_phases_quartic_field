-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesTime
public import Ordered.Proofs.CollarsChart

/-! The profile, the distance to the strips and the mask are Lipschitz, with constants that do not grow with the radius. -/
@[expose] public section
noncomputable section
open Filter Set
namespace Ordered.Profile.Built.SlicesRamp
open Collars Pressure SlicesTime

variable {R b x : ℝ}

theorem profile_step (hR : 0 < R) {s t : ℝ} (hs : s ∈ Icc 0 (period R)) (ht : t ∈ Icc 0 (period R)) :
    |profile R s - profile R t| ≤ 5/R*|s-t| := by
  have key {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ halfTime R) :
      |rise R v - rise R u| ≤ 5/R*(v-u) := by
    have h1 := (rise_mem hR ⟨hu.trans huv,hv⟩).2
    have h2 : rise R u = rise R v*Real.exp (-((v-u)/R)) := by
      unfold rise
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have h3 := Real.add_one_le_exp (-((v-u)/R))
    have h4 : 0 < rise R v := Real.exp_pos _
    have h5 : 0 ≤ (v-u)/R := div_nonneg (sub_nonneg.mpr huv) hR.le
    have h6 : Real.exp (-((v-u)/R)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [h2,abs_of_nonneg (by nlinarith)]
    calc _ = rise R v*(1-Real.exp (-((v-u)/R))) := by ring
      _ ≤ 5*((v-u)/R) := mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
      _ = _ := by ring
  have hm (r : ℝ) (hr : r ∈ Icc 0 (period R)) : 0 ≤ min r (2*halfTime R-r) ∧
      min r (2*halfTime R-r) ≤ halfTime R := by
    refine ⟨le_min hr.1 (sub_nonneg.mpr hr.2),?_⟩
    rcases le_total r (halfTime R) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hl : |min s (2*halfTime R-s) - min t (2*halfTime R-t)| ≤ |s-t| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  unfold profile
  rcases le_total (min s (2*halfTime R-s)) (min t (2*halfTime R-t)) with h | h
  · rw [abs_sub_comm,abs_sub_comm (min s _),abs_of_nonneg (sub_nonneg.mpr h)]
    exact key (hm s hs).1 h (hm t ht).2
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact key (hm t ht).1 h (hm s hs).2

theorem gap_step (R s t : ℝ) : |gap R s - gap R t| ≤ |s-t| := by
  unfold gap
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_abs_sub_abs_le_abs_sub _ _) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by congr 1; ring)

theorem gap_nonneg (R t : ℝ) : 0 ≤ gap R t := le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))
theorem gap_ends (R : ℝ) : gap R 0 = 0 ∧ gap R (period R) = 0 := by
  constructor
  · exact le_antisymm ((min_le_left _ _).trans (by simp)) (gap_nonneg _ _)
  · exact le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans (by simp))) (gap_nonneg _ _)

theorem mask_step (hb : 0 < b) (s t : ℝ) : |(ramp R hb).χ s - (ramp R hb).χ t| ≤ |s-t|/b := by
  change |max 0 (min 1 ((gap R s-b)/b)) - max 0 (min 1 ((gap R t-b)/b))| ≤ _
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hb]
  exact div_le_div_of_nonneg_right (gap_step R s t) hb.le

theorem mask_one (hb : 0 < b) {t : ℝ} (ht : 2*b ≤ gap R t) : (ramp R hb).χ t = 1 := by
  change max 0 (min 1 ((gap R t-b)/b)) = 1
  rw [min_eq_left ((le_div_iff₀ hb).mpr (by linarith)),max_eq_right zero_le_one]

theorem mask_ends (hb : 0 < b) : (ramp R hb).χ 0 = 0 ∧ (ramp R hb).χ (period R) = 0 := by
  have h (t : ℝ) (ht : gap R t = 0) : (ramp R hb).χ t = 0 := by
    change max 0 (min 1 ((gap R t-b)/b)) = 0
    rw [ht]
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le))
  exact ⟨h _ (gap_ends R).1,h _ (gap_ends R).2⟩

theorem profile_ends (R : ℝ) : profile R 0 = profile R (period R) := by
  unfold profile period
  congr 1
  rw [sub_self,sub_zero,min_comm]

end Ordered.Profile.Built.SlicesRamp
end
