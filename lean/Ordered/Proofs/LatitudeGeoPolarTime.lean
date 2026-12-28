-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoChart

/-! One-dimensional substitutions for the two copies. On each half period the
radius R p(t) runs once through (R,5R) with derivative ±p(t). The coordinate
measures are integrals over open intervals, since the endpoints are null. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ordered.Charts

theorem AxisCells.weighted_lintegral {T : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x, g x ∂weighted T w = ∫⁻ x in Ioo 0 T, ENNReal.ofReal (w x) * g x := by
  rw [weighted,setLIntegral_withDensity_eq_setLIntegral_mul _ hw.measurable.ennreal_ofReal hg
    measurableSet_Ico,← setLIntegral_congr Ioo_ae_eq_Ico]
  rfl

namespace Physical
variable (P : Physical)

/-- Times of either copy, without the two joining times. -/
def halfPeriod (b : Bool) : Set ℝ :=
  if b then Ioo (P.period/2) P.period else Ioo 0 (P.period/2)

def radius (t : ℝ) := P.R * P.profile t

variable {P} {b : Bool} {t : ℝ}

theorem halfPeriod_meas (b : Bool) : MeasurableSet (P.halfPeriod b) := by
  cases b <;> exact measurableSet_Ioo

theorem halfPeriod_mem (h : t ∈ P.halfPeriod b) : t ∈ Ioo 0 P.period := by
  have hp := P.period_pos
  cases b
  · exact ⟨h.1,h.2.trans (by linarith)⟩
  · exact ⟨lt_trans (by linarith) h.1,h.2⟩

theorem radius_eq (h : t ∈ P.halfPeriod b) :
    P.radius t = P.R * exp ((if b then P.period - t else t)/P.R) := by
  cases b
  · have h2 : t < P.period/2 := h.2
    rw [radius,profile,min_eq_left (by linarith)]
    rfl
  · have h1 : P.period/2 < t := h.1
    rw [radius,profile,min_eq_right (by linarith)]
    rfl

theorem radius_log (h : t ∈ P.halfPeriod b) :
    P.R * log (P.radius t / P.R) = if b then P.period - t else t := by
  have hr := P.radius_pos.ne'
  rw [radius_eq h,mul_div_cancel_left₀ _ hr,log_exp,mul_div_cancel₀ _ hr]

theorem radius_height (h : t ∈ P.halfPeriod b) : P.heightTime b (P.radius t) = t := by
  have hl := radius_log h
  cases b
  · exact hl
  · change P.period - P.R*log (P.radius t/P.R) = t
    rw [hl]
    exact sub_sub_cancel _ _

theorem radius_image (b : Bool) : P.radius '' P.halfPeriod b = Ioo P.R (5*P.R) := by
  have hr := P.radius_pos
  have hT : P.period/2 = P.R*log 5 := by unfold period; ring
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hs : (if b then P.period-t else t) ∈ Ioo 0 (P.R*log 5) := by
      rw [← hT]
      cases b
      · exact ht
      · exact ⟨sub_pos.mpr ht.2,by have h1 : P.period/2 < t := ht.1; simp only [ite_true]; linarith⟩
    rw [radius_eq ht]
    constructor
    · exact lt_mul_of_one_lt_right hr (one_lt_exp_iff.mpr (div_pos hs.1 hr))
    · rw [mul_comm 5]
      refine mul_lt_mul_of_pos_left ?_ hr
      rw [← lt_log_iff_exp_lt (by norm_num),div_lt_iff₀ hr,mul_comm]
      exact hs.2
  · intro h
    have h0 : 0 < r/P.R := div_pos (hr.trans h.1) hr
    have h1 : 0 < P.R*log (r/P.R) := mul_pos hr (log_pos ((one_lt_div hr).mpr h.1))
    have h2 : P.R*log (r/P.R) < P.period/2 := by
      rw [hT]
      exact mul_lt_mul_of_pos_left (log_lt_log h0 ((div_lt_iff₀ hr).mpr h.2)) hr
    have hm : P.heightTime b r ∈ P.halfPeriod b := by
      cases b
      · exact ⟨h1,h2⟩
      · change P.period - P.R*log (r/P.R) ∈ Ioo (P.period/2) P.period
        exact ⟨by linarith,by linarith⟩
    refine ⟨_,hm,?_⟩
    have he : (if b then P.period - P.heightTime b r else P.heightTime b r) = P.R*log (r/P.R) := by
      cases b
      · rfl
      · exact sub_sub_cancel _ _
    rw [radius_eq hm,he,mul_div_cancel_left₀ _ hr.ne',exp_log h0,mul_div_cancel₀ _ hr.ne']

theorem radius_deriv (h : t ∈ P.halfPeriod b) :
    HasDerivWithinAt P.radius (if b then -P.profile t else P.profile t) (P.halfPeriod b) t := by
  have hr := P.radius_pos.ne'
  have he := radius_eq h
  have hp : P.profile t = exp ((if b then P.period - t else t)/P.R) := mul_left_cancel₀ hr he
  have hd : HasDerivAt (fun s => P.R * exp ((if b then P.period - s else s)/P.R))
      (if b then -P.profile t else P.profile t) t := by
    rw [hp]
    cases b
    · refine ((((hasDerivAt_id t).div_const P.R).exp).const_mul P.R).congr_deriv ?_
      change P.R * (exp (t/P.R) * (1/P.R)) = exp (t/P.R)
      field_simp
    · refine (((((hasDerivAt_id t).const_sub P.period).div_const P.R).exp).const_mul P.R).congr_deriv ?_
      change P.R * (exp ((P.period-t)/P.R) * (-1/P.R)) = -exp ((P.period-t)/P.R)
      field_simp
  exact hd.hasDerivWithinAt.congr (fun s hs => radius_eq hs) he

/-- Replace the radius by the time of either copy. -/
theorem radius_integral (b : Bool) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioo P.R (5*P.R), g r =
      ∫⁻ t in P.halfPeriod b, ENNReal.ofReal (P.profile t) * g (P.radius t) := by
  have hi : InjOn P.radius (P.halfPeriod b) := fun x hx y hy hxy => by
    rw [← radius_height hx,← radius_height hy,hxy]
  rw [← radius_image b,lintegral_image_eq_lintegral_abs_deriv_mul (halfPeriod_meas b)
    (fun t ht => radius_deriv ht) hi]
  refine setLIntegral_congr_fun (halfPeriod_meas b) fun t _ => ?_
  have hp : 0 < P.profile t := exp_pos _
  have ha : |if b then -P.profile t else P.profile t| = P.profile t := by
    cases b
    · exact abs_of_pos hp
    · exact (abs_neg _).trans (abs_of_pos hp)
  rw [ha]

variable (P)

theorem arc_set (b : Bool) :
    {t | decide (P.period/2 < AxisCells.rep P.period t) = b} ∩ Ioo 0 P.period =ᵐ[volume]
      P.halfPeriod b := by
  have hn : ∀ᵐ t : ℝ, t ≠ P.period/2 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with t ht
  change (decide (P.period/2 < AxisCells.rep P.period t) = b ∧ t ∈ Ioo 0 P.period) ↔ t ∈ P.halfPeriod b
  constructor
  · rintro ⟨h1,h2⟩
    rw [AxisCells.rep_eq ⟨h2.1.le,h2.2⟩] at h1
    cases b
    · exact ⟨h2.1,lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h1)) ht⟩
    · exact ⟨of_decide_eq_true h1,h2.2⟩
  · intro h
    have h2 := halfPeriod_mem h
    refine ⟨?_,h2⟩
    rw [AxisCells.rep_eq ⟨h2.1.le,h2.2⟩]
    cases b
    · exact decide_eq_false (not_lt.mpr (show t < P.period/2 from h.2).le)
    · exact decide_eq_true h.1

theorem arc_meas (b : Bool) :
    MeasurableSet {t | decide (P.period/2 < AxisCells.rep P.period t) = b} := by
  have h : MeasurableSet {t | P.period/2 < AxisCells.rep P.period t} :=
    measurableSet_lt measurable_const (AxisCells.rep_measurable _)
  cases b
  · simpa only [decide_eq_false_iff_not] using! h.compl
  · simpa only [decide_eq_true_eq] using! h

theorem clock_integral (F : Factor P) (b : Bool) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ t in {t | decide (P.period/2 < AxisCells.rep P.period t) = b}, g t ∂P.clockMeasure F =
      ∫⁻ t in P.halfPeriod b, ENNReal.ofReal (F.f t ^ 3) * g t := by
  let S := {t | decide (P.period/2 < AxisCells.rep P.period t) = b}
  have he (t : ℝ) : ENNReal.ofReal (F.volumeFactor t) * S.indicator g t =
      S.indicator (fun t => ENNReal.ofReal (F.f t ^ 3) * g t) t :=
    (indicator_mul_right S (fun t => ENNReal.ofReal (F.volumeFactor t)) g).symm
  rw [← lintegral_indicator (P.arc_meas b),clockMeasure,
    AxisCells.weighted_lintegral F.volume_continuous _ (hg.indicator (P.arc_meas b))]
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun t _ => he t),setLIntegral_indicator (P.arc_meas b),setLIntegral_congr (P.arc_set b)]

theorem sphere_integral (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂P.latMeasure.prod lonMeasure = ENNReal.ofReal (P.R^2) *
      ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ) * ∫⁻ θ in Ioo 0 (2*π), g (P.R*φ,θ) := by
  have hr := P.radius_pos
  have hl (s : ℝ) : ∫⁻ θ, g (s,θ) ∂lonMeasure = ∫⁻ θ in Ioo 0 (2*π), g (s,θ) := by
    have h := AxisCells.weighted_lintegral (T := 2*π) (continuous_const (y := (1:ℝ)))
      (fun θ => g (s,θ)) (hg.comp measurable_prodMk_left)
    simpa only [ENNReal.ofReal_one,one_mul] using! h
  have hm : Measurable fun s : ℝ => ∫⁻ θ in Ioo 0 (2*π), g (s,θ) := hg.lintegral_prod_right'
  have hi : (fun φ => P.R*φ) '' Ioo 0 π = Ioo 0 P.latLength := by
    rw [image_mul_left_Ioo hr,mul_zero,latLength,mul_comm]
  have hq : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ) *
      ∫⁻ θ in Ioo 0 (2*π), g (P.R*φ,θ) :=
    measurable_sin.ennreal_ofReal.mul (hm.comp (measurable_id.const_mul P.R))
  rw [lintegral_prod _ hg.aemeasurable]
  simp_rw [hl]
  rw [latMeasure,AxisCells.weighted_lintegral P.meridian_cont _ hm,← hi,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (f' := fun _ => P.R) (fun φ _ => by simpa using! ((hasDerivAt_id φ).const_mul P.R).hasDerivWithinAt)
      (fun x _ y _ h => mul_left_cancel₀ hr.ne' h),← lintegral_const_mul _ hq]
  refine lintegral_congr fun φ => ?_
  rw [abs_of_pos hr,meridianDensity,mul_div_cancel_left₀ _ hr.ne',sq,ENNReal.ofReal_mul hr.le,
    ENNReal.ofReal_mul hr.le]
  ring

end Physical
end Ordered.Charts
end
