-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar

/-! Volume estimates for preimages of Euclidean sets on either copy, from the change of variables. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem fold_clock_mem (x : Coordinates) : P.clock x ∈ Ico 0 P.period := AxisCells.rep_mem P.period_pos _

theorem fold_clock_measurable : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst

theorem fold_arc_measurable : Measurable P.arc := by
  refine measurable_to_bool ?_
  have he : P.arc ⁻¹' {true} = {x | P.period/2 < P.clock x} := by
    ext x
    simp [arc]
  rw [he]
  exact measurableSet_lt measurable_const P.fold_clock_measurable

theorem fold_profile_range {t : ℝ} (ht : t ∈ Ico 0 P.period) : P.profile t ∈ Icc (1:ℝ) 5 := by
  have hr := P.radius_pos
  have hh : min t (P.period - t) ≤ P.R * log 5 := by
    have h1 := min_le_left t (P.period-t)
    have h2 := min_le_right t (P.period-t)
    have h3 : P.period = 2*(P.R*log 5) := rfl
    linarith
  constructor
  · exact one_le_exp (div_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2.le)) hr.le)
  · refine (exp_le_exp.mpr ((div_le_iff₀ hr).mpr (hh.trans_eq (mul_comm _ _)))).trans_eq ?_
    exact exp_log (by norm_num)

theorem fold_place_mem (x : Coordinates) : P.place a x ∈ P.shell := by
  obtain ⟨h1,h2⟩ := P.fold_profile_range (P.fold_clock_mem x)
  have hr := P.radius_pos
  change ‖P.place a x‖ ∈ Icc P.R (5*P.R)
  rw [P.place_norm]
  exact ⟨by nlinarith,by nlinarith⟩

theorem fold_height_clock (x : Coordinates) :
    P.heightTime (P.arc x) (P.R * P.profile (P.clock x)) = P.clock x := by
  have hr := P.radius_pos
  have he : P.R * log (P.R * P.profile (P.clock x) / P.R) =
      min (P.clock x) (P.period - P.clock x) := by
    rw [mul_div_cancel_left₀ _ hr.ne',profile,log_exp,mul_div_cancel₀ _ hr.ne']
  unfold heightTime
  rw [he]
  by_cases hx : P.period/2 < P.clock x
  · have hb : P.arc x = true := decide_eq_true hx
    rw [ite_eq_left hb,min_eq_right (by linarith)]
    ring
  · have hb : ¬P.arc x = true := by simpa [arc] using hx
    rw [ite_eq_right hb,min_eq_left (by linarith)]

theorem fold_shell_measurable : MeasurableSet P.shell :=
  measurableSet_Icc.preimage measurable_norm

theorem fold_push_apply (F : Factor P) (b : Bool) {S : Set E} (hS : MeasurableSet S) :
    P.coordMeasure F ({x | P.arc x = b} ∩ P.place a ⁻¹' S) =
      ∫⁻ z in S ∩ P.shell, ENNReal.ofReal (P.conformal F b z ^ 3) := by
  have h := congrArg (fun μ : Measure E => μ S) (P.push a F b)
  have hp := P.place_measurable a
  rw [← Measure.restrict_restrict hS,← withDensity_apply _ hS]
  refine Eq.trans ?_ h
  rw [Measure.map_apply hp hS,Measure.restrict_apply (hp hS),inter_comm]

theorem fold_push_null (F : Factor P) {S : Set E} (h0 : volume S = 0) :
    P.coordMeasure F (P.place a ⁻¹' S) = 0 := by
  let T := toMeasurable volume S
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have h1 : volume T = 0 := (measure_toMeasurable S).trans h0
  have hb (b : Bool) : P.coordMeasure F ({x | P.arc x = b} ∩ P.place a ⁻¹' T) = 0 := by
    rw [P.fold_push_apply a F b hT]
    exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left h1)
  refine measure_mono_null ?_ (measure_union_null (hb false) (hb true))
  intro x hx
  have hx' : x ∈ P.place a ⁻¹' T := subset_toMeasurable _ _ hx
  cases h : P.arc x
  · exact .inl ⟨h,hx'⟩
  · exact .inr ⟨h,hx'⟩

theorem fold_push_ae (F : Factor P) {q : E → Prop} (h : ∀ᵐ z, q z) :
    ∀ᵐ x ∂P.coordMeasure F, q (P.place a x) := P.fold_push_null a F h

theorem fold_conformal_bounds (b : Bool) {z : E} (hz : z ∈ P.shell) :
    1/5 ≤ P.conformal (P.smoothFactor ℓ hℓ hT) b z ∧
      P.conformal (P.smoothFactor ℓ hℓ hT) b z ≤ 25 := by
  obtain ⟨hf,hg⟩ := P.smooth_bounds hℓ hT (P.heightTime b ‖z‖)
  have hr := P.radius_pos
  have hn : 0 < ‖z‖ := hr.trans_le hz.1
  have h1 : ‖z‖ ≤ 5*P.R := hz.2
  have h2 : P.R ≤ ‖z‖ := hz.1
  unfold conformal
  exact ⟨by rw [div_le_div_iff₀ (by norm_num) hn]; nlinarith,
    by rw [div_le_iff₀ hn]; nlinarith⟩

local notation "ν" => P.coordMeasure (P.smoothFactor ℓ hℓ hT)

theorem fold_mass_lower (b : Bool) {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ P.shell) :
    volume.real S ≤ 125 * (ν).real ({x | P.arc x = b} ∩ P.place a ⁻¹' S) := by
  have h : ENNReal.ofReal (1/125) * volume S ≤ ν ({x | P.arc x = b} ∩ P.place a ⁻¹' S) := by
    rw [P.fold_push_apply a _ b hS,inter_eq_left.mpr hs,← setLIntegral_const]
    refine setLIntegral_mono' hS fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := pow_le_pow_left₀ (by norm_num) (P.fold_conformal_bounds hℓ hT b (hs hz)).1 3
    exact le_trans (by norm_num) this
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at h'
  change _ * volume.real S ≤ (ν).real _ at h'
  linarith

theorem fold_mass_upper (b : Bool) {S : Set E} (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    (ν).real ({x | P.arc x = b} ∩ P.place a ⁻¹' S) ≤ 25^3 * volume.real S := by
  have h : ν ({x | P.arc x = b} ∩ P.place a ⁻¹' S) ≤ ENNReal.ofReal (25^3) * volume S := by
    rw [P.fold_push_apply a _ b hS]
    refine (setLIntegral_mono' (hS.inter P.fold_shell_measurable)
      (g := fun _ => ENNReal.ofReal (25^3)) fun z hz => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · obtain ⟨h1,h2⟩ := P.fold_conformal_bounds hℓ hT b hz.2
      exact pow_le_pow_left₀ (le_trans (by norm_num) h1) h2 3
    · rw [setLIntegral_const]
      gcongr
      exact inter_subset_left
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at h'

theorem fold_mass_flat (F : Factor P) (b : Bool) {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ P.shell)
    (h1 : ∀ z ∈ S, P.conformal F b z = 1) :
    (P.coordMeasure F).real ({x | P.arc x = b} ∩ P.place a ⁻¹' S) = volume.real S := by
  refine congrArg ENNReal.toReal ?_
  rw [P.fold_push_apply a _ b hS,inter_eq_left.mpr hs,setLIntegral_congr_fun hS
    (g := fun _ => 1) (fun z hz => by simp [h1 z hz]),setLIntegral_one]

end Ordered.Charts.Physical
end
