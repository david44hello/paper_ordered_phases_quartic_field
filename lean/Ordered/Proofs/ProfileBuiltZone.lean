-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.LatitudeGeoZone

/-! The pressure comparison uses the general zone with ρ = 1/4 on both copies, at the smoothing width 1/100. The base profile and the masked test profiles are Lipschitz profiles, with one constant for all test values. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open QuarticField Collars Pressure

theorem width_zone : 20*width ≤ (1/4:ℝ) := by norm_num [width]

variable (P : Charts.Physical) {v : E} {a : Motion.Axes v}

/-- A label of the Cartesian law is in its zone if and only if it is in the general zone
on its own copy. -/
theorem FoldedLaw.zone_iff {P : Charts.Physical} {a : Motion.Axes v} {n : ℕ} {c : ℝ}
    {Y : P.Folded a (factor P) n c} {C : Cartesian P.R P.lam P.mu} (h : FoldedLaw P a Y C) :
    ∃ e : Fin C.n ≃ Y.I, (∀ i, C.G.w i = Y.G.w (e i)) ∧
      Free C.G (fun i j => Y.G.c (e i) (e j)) ∧ (∀ i, C.time i = Y.time (e i)) ∧
      (∀ i, C.exterior i = Y.quartic (e i)) ∧
      ∀ i, i ∈ C.zone ↔ ∃ s, Y.InnerOf (1/4) s (e i) := by
  obtain ⟨e,hw,hf,hz,ht,hk⟩ := h.label
  exact ⟨e,hw,hf,ht,hk,fun i => (hz i).trans
    ⟨fun hi => ⟨_,rfl,hi⟩,fun ⟨_,_,hi⟩ => hi⟩⟩

theorem zone_profile_eq : P.profile = profile P.R := rfl

theorem zone_profile_lip {t u : ℝ} (ht : t ∈ Icc 0 P.period) (hu : u ∈ Icc 0 P.period) :
    |P.profile t - P.profile u| ≤ 5 * |t-u| := by
  have hr := P.radius_pos
  have key {t u : ℝ} (ht : t ∈ Icc 0 P.period) : P.profile t - P.profile u ≤ 5 * |t-u| := by
    let x := min t (P.period-t) / P.R
    let y := min u (P.period-u) / P.R
    have h1 : Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
      rw [← Real.exp_add,add_sub_cancel] at h
      linarith
    have h2 : |x-y| ≤ |t-u| := by
      have h := (abs_min_sub_min_le_max t (P.period-t) u (P.period-u)).trans_eq (by
        rw [sub_sub_sub_cancel_left,abs_sub_comm u t,max_self])
      rw [← sub_div,abs_div,abs_of_pos hr]
      exact (div_le_self (abs_nonneg _) P.hR).trans h
    have h3 : Real.exp x ≤ 5 := (profile_mem hr ht).2
    calc
      _ ≤ Real.exp x * (x-y) := h1
      _ ≤ Real.exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos x).le
      _ ≤ 5 * |t-u| := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
  rw [abs_sub_le_iff]
  exact ⟨key ht,(key hu).trans_eq (by rw [abs_sub_comm])⟩

theorem zone_gap_lip (R t u : ℝ) : |gap R t - gap R u| ≤ |t-u| := by
  have h (c : ℝ) : abs (abs (t-c) - abs (u-c)) ≤ |t-u| :=
    (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  have h0 : abs (abs t - abs u) ≤ |t-u| := abs_abs_sub_abs_le _ _
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le h0 ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (h _) (h _))))

theorem zone_ramp_lip (R : ℝ) {b : ℝ} (hb : 0 < b) (t u : ℝ) :
    |(ramp R hb).χ t - (ramp R hb).χ u| ≤ |t-u| / b := by
  have h1 : |(gap R t - b)/b - (gap R u - b)/b| ≤ |t-u| / b := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hb]
    exact div_le_div_of_nonneg_right (zone_gap_lip R t u) hb.le
  have h0 : 0 ≤ |t-u| / b := by positivity
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h0)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h0) h1)))

/-- The masked test profiles have one Lipschitz constant for all test values. -/
theorem patch_profile {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5) :
    P.LipProfile (5+4/b) ((ramp P.R hb).patch x) := by
  have hr := P.radius_pos
  have ht : (0:ℝ) ≤ P.period := P.period_pos.le
  refine ⟨fun t h => (ramp P.R hb).patch_mem hr hx h,fun t h u h' => ?_,?_⟩
  · have h1 : |profile P.R t - profile P.R u| ≤ 5 * |t-u| := zone_profile_lip P h h'
    have h2 := zone_ramp_lip P.R hb t u
    have h3 := (ramp P.R hb).range t
    have h4 := profile_mem hr h'
    have he : (ramp P.R hb).patch x t - (ramp P.R hb).patch x u =
        (1-(ramp P.R hb).χ t)*(profile P.R t - profile P.R u) +
          ((ramp P.R hb).χ t - (ramp P.R hb).χ u)*(x - profile P.R u) := by
      unfold Mask.patch
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h3.2)]
    have h5 : |x - profile P.R u| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1,h4.2],by linarith [hx.2,h4.1]⟩
    have h6 := mul_le_mul h2 h5 (abs_nonneg _) (by positivity)
    have h7 := mul_le_of_le_one_left (abs_nonneg (profile P.R t - profile P.R u))
      (sub_le_self 1 h3.1)
    calc
      _ ≤ 5*|t-u| + |t-u|/b*4 := add_le_add (h7.trans h1) h6
      _ = _ := by ring
  · have h0 : gap P.R 0 ≤ b := (min_le_left _ _).trans (by rw [abs_zero]; exact hb.le)
    have h1 : gap P.R P.period ≤ b := by
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [show Collars.period P.R = P.period from rfl,sub_self,abs_zero]
      exact hb.le
    rw [ramp_buffer P.R 0 hb h0,ramp_buffer P.R P.period hb h1]
    change P.profile 0 = P.profile P.period
    unfold Charts.Physical.profile
    rw [sub_zero,sub_self,min_eq_left ht,min_eq_right ht]

/-- The base profile is a Lipschitz profile. -/
theorem base_profile : P.LipProfile 5 P.profile := by
  have ht : (0:ℝ) ≤ P.period := P.period_pos.le
  refine ⟨fun t h => profile_mem P.radius_pos h,fun t h u h' => zone_profile_lip P h h',?_⟩
  unfold Charts.Physical.profile
  rw [sub_zero,sub_self,min_eq_left ht,min_eq_right ht]

/-- The test profiles converge at every time when the test values do. -/
theorem patch_limit {b : ℝ} (hb : 0 < b) {y : ℕ → ℝ} {x : ℝ} (hy : Tendsto y atTop (𝓝 x)) (t : ℝ) :
    Tendsto (fun i => (ramp P.R hb).patch (y i) t) atTop (𝓝 ((ramp P.R hb).patch x t)) :=
  ((hy.sub_const _).const_mul _).const_add _

end Ordered.Profile.Built
end
