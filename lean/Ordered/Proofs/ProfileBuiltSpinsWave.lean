-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingPeriod

/-! The patched profile as a function of the circular distance to time zero.
This gives a periodic extension of the closed period with one Lipschitz constant
for every radius at least one and every parameter in the interval. -/
@[expose] public section
noncomputable section
open Set
namespace Ordered.Profile.Built
open Collars Pressure

variable {R b x : ℝ}

/-- Distance to zero on the circle of length one period. -/
def spinsRound (R t : ℝ) : ℝ := ‖(t : AddCircle (Collars.period R))‖

theorem spins_round_periodic (R : ℝ) : Function.Periodic (spinsRound R) (Collars.period R) :=
  fun t => by unfold spinsRound; rw [AddCircle.coe_add_period]

theorem spins_round_lip (R s t : ℝ) : |spinsRound R s - spinsRound R t| ≤ |s-t| := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem spins_round_mem (hR : 0 < R) (t : ℝ) : spinsRound R t ∈ Icc 0 (halfTime R) := by
  have hp := Collars.period_pos hR
  refine ⟨norm_nonneg _,(AddCircle.norm_le_half_period _ hp.ne').trans_eq ?_⟩
  rw [abs_of_pos hp]
  unfold Collars.period
  ring

theorem spins_round_left (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (halfTime R)) :
    spinsRound R t = t := by
  have hp := Collars.period_pos hR
  rw [spinsRound,(AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr,abs_of_nonneg ht.1]
  rw [abs_of_nonneg ht.1,abs_of_pos hp]
  unfold Collars.period
  linarith [ht.2]

theorem spins_round_right (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (halfTime R) (Collars.period R)) :
    spinsRound R t = Collars.period R - t := by
  have hp := Collars.period_pos hR
  have he : ((t - Collars.period R : ℝ) : AddCircle (Collars.period R)) = t := by
    rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
  have hn : t - Collars.period R ≤ 0 := sub_nonpos.mpr ht.2
  rw [spinsRound,← he,(AddCircle.norm_coe_eq_abs_iff _ hp.ne').mpr,abs_of_nonpos hn,neg_sub]
  rw [abs_of_nonpos hn,abs_of_pos hp]
  have h := ht.1
  unfold Collars.period at *
  linarith

/-- The cutoff as a function of the distance to time zero. -/
def spinsCut (R b s : ℝ) := max 0 (min 1 ((min s (halfTime R - s) - b)/b))
def spinsShape (R b x s : ℝ) := rise R s + spinsCut R b s * (x - rise R s)
def spinsWave (R b x t : ℝ) := spinsShape R b x (spinsRound R t)

theorem spins_wave_eq (hR : 0 < R) (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc 0 (Collars.period R)) :
    spinsWave R b x t = (ramp R hb).patch x t := by
  have hh := halfTime_pos hR
  have hp : Collars.period R = 2 * halfTime R := rfl
  change _ = profile R t + max 0 (min 1 ((gap R t - b)/b)) * (x - profile R t)
  unfold spinsWave spinsShape spinsCut profile gap
  rcases le_total t (halfTime R) with h | h
  · rw [spins_round_left hR ⟨ht.1,h⟩,min_eq_left (show t ≤ 2*halfTime R - t by linarith),
      abs_of_nonneg ht.1,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr ht.2),
      min_eq_left (show -(t - halfTime R) ≤ -(t - Collars.period R) by rw [hp]; linarith),neg_sub]
  · have hs : halfTime R - (Collars.period R - t) = t - halfTime R := by rw [hp]; ring
    rw [spins_round_right hR ⟨h,ht.2⟩,min_eq_right (show 2*halfTime R - t ≤ t by linarith),
      abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr ht.2),
      neg_sub,hs,min_comm (t - halfTime R),← min_assoc,
      min_eq_right (show Collars.period R - t ≤ t by rw [hp]; linarith),hp]

theorem spins_cut_mem (R b s : ℝ) : spinsCut R b s ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem spins_cut_lip (hb : 0 < b) (s t : ℝ) :
    |spinsCut R b s - spinsCut R b t| ≤ |s-t|/b := by
  unfold spinsCut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hb]
  refine div_le_div_of_nonneg_right ((abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)) hb.le
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem spins_rise_lip (hR : 1 ≤ R) {s t : ℝ} (hs : s ∈ Icc 0 (halfTime R))
    (ht : t ∈ Icc 0 (halfTime R)) : |rise R s - rise R t| ≤ 5*|s-t| := by
  have hR' := zero_lt_one.trans_le hR
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm,abs_sub_comm s]
    exact this ht hs (le_of_not_ge h)
  have hd := sub_nonneg.mpr h
  have he : rise R t = rise R s * Real.exp (-((s-t)/R)) := by
    unfold rise
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ := Real.add_one_le_exp (-((s-t)/R))
  have h₂ : (s-t)/R ≤ s-t := div_le_self hd hR
  have h₃ := rise_mem hR' hs
  have h₄ : Real.exp (-((s-t)/R)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hd hR'.le))
  rw [abs_of_nonneg hd,he,← mul_one_sub,abs_of_nonneg
    (mul_nonneg (zero_le_one.trans h₃.1) (sub_nonneg.mpr h₄))]
  exact mul_le_mul h₃.2 (by linarith) (sub_nonneg.mpr h₄) (by norm_num)

theorem spins_shape_mem (hR : 0 < R) (hx : x ∈ Icc (1:ℝ) 5) {s : ℝ}
    (hs : s ∈ Icc 0 (halfTime R)) : spinsShape R b x s ∈ Icc (1:ℝ) 5 := by
  have hr := rise_mem hR hs
  have hc := spins_cut_mem R b s
  unfold spinsShape
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 hc.1,
      mul_le_mul_of_nonneg_left hr.1 (sub_nonneg.mpr hc.2)]
  · linarith [mul_le_mul_of_nonneg_left hx.2 hc.1,
      mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr hc.2)]

theorem spins_shape_lip (hR : 1 ≤ R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5) {s t : ℝ}
    (hs : s ∈ Icc 0 (halfTime R)) (ht : t ∈ Icc 0 (halfTime R)) :
    |spinsShape R b x s - spinsShape R b x t| ≤ (5+4/b)*|s-t| := by
  have hc := spins_cut_mem R b s
  have hr := rise_mem (zero_lt_one.trans_le hR) ht
  have he : spinsShape R b x s - spinsShape R b x t =
      (1 - spinsCut R b s) * (rise R s - rise R t) +
        (spinsCut R b s - spinsCut R b t) * (x - rise R t) := by
    unfold spinsShape; ring
  have h₁ : |x - rise R t| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1,hr.2],by linarith [hx.2,hr.1]⟩
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc.2)]
  have h₂ : (1 - spinsCut R b s) * |rise R s - rise R t| ≤ 1 * (5*|s-t|) :=
    mul_le_mul (by linarith [hc.1]) (spins_rise_lip hR hs ht) (abs_nonneg _) zero_le_one
  have h₃ := mul_le_mul (spins_cut_lip (R := R) hb s t) h₁ (abs_nonneg _) (by positivity)
  refine (add_le_add h₂ h₃).trans_eq (by ring)

theorem spins_wave_mem (hR : 0 < R) (hx : x ∈ Icc (1:ℝ) 5) (t : ℝ) :
    spinsWave R b x t ∈ Icc (1:ℝ) 5 := spins_shape_mem hR hx (spins_round_mem hR t)

theorem spins_wave_periodic (R b x : ℝ) : Function.Periodic (spinsWave R b x) (Collars.period R) :=
  (spins_round_periodic R).comp _

theorem spins_wave_lip (hR : 1 ≤ R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5) (s t : ℝ) :
    |spinsWave R b x s - spinsWave R b x t| ≤ (5+4/b)*|s-t| := by
  have hR' := zero_lt_one.trans_le hR
  exact (spins_shape_lip hR hb hx (spins_round_mem hR' s) (spins_round_mem hR' t)).trans
    (mul_le_mul_of_nonneg_left (spins_round_lip R s t) (by positivity))

end Ordered.Profile.Built
end
