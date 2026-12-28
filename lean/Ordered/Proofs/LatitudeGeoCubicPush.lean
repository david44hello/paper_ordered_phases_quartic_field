-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicWindow

/-! Measure facts for the flat part of the first copy, and regularity of the coordinates in the open box. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical
open Profile.Annular.Data (polarArc)

variable (P : Physical) {v : E} (a : Motion.Axes v) {F : Factor P} {s : Bool} {W : Set ℝ} (B : P.CubicBand F s W)

/-- The part of space in which the metric is flat. -/
def cubic_region : Set E := {z | ‖z‖ ∈ Ioo B.lo B.hi}

/-- The points of the band. -/
def cubic_set (s : Bool) (W : Set ℝ) : Set Coordinates := {x | P.R*P.profile (P.clock x) ∈ W ∧ P.arc x = s}

theorem cubic_clock_measurable : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst

theorem cubic_arc_measurable (b : Bool) : MeasurableSet {x | P.arc x = b} := by
  have h : MeasurableSet {x | P.period/2 < P.clock x} := measurableSet_lt measurable_const P.cubic_clock_measurable
  cases b
  · have : {x | P.arc x = false} = {x | P.period/2 < P.clock x}ᶜ := by
      ext x
      simp [arc]
    rw [this]
    exact h.compl
  · have : {x | P.arc x = true} = {x | P.period/2 < P.clock x} := by
      ext x
      simp [arc]
    rw [this]
    exact h

theorem cubic_zone_place {x : Coordinates} (hx : x ∈ P.cubic_set s W) : ‖P.place a x‖ ∈ W := by
  rw [P.place_norm]
  exact hx.1

/-- Balls of radius 2r around points of the band are flat. -/
theorem cubic_zone_ball {x : Coordinates} (hx : x ∈ P.cubic_set s W) {r : ℝ} (hr : r ≤ 2*B.r) :
    Metric.ball (P.place a x) r ⊆ P.cubic_region B := by
  intro z hz
  have h1 := B.inside (P.cubic_zone_place a hx)
  rw [Metric.mem_ball,dist_eq_norm] at hz
  have h2 := norm_sub_norm_le z (P.place a x)
  have h3 := norm_sub_norm_le (P.place a x) z
  rw [norm_sub_rev] at h3
  have := B.pos
  constructor <;> linarith [h1.1,h1.2]

theorem cubic_region_shell : P.cubic_region B ⊆ P.shell := by
  intro z hz
  have h1 := B.pos
  have h2 := B.low
  have h3 := B.high
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

/-- The measure on copy s. -/
def cubic_firstMeasure (F : Factor P) (s : Bool) : Measure E := ((P.coordMeasure F).restrict {x | P.arc x = s}).map (P.place a)

theorem cubic_region_push {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ P.cubic_region B) :
    (P.cubic_firstMeasure a F s).restrict S = volume.restrict S := by
  rw [cubic_firstMeasure,P.push,restrict_withDensity hS,Measure.restrict_restrict hS,
    inter_eq_left.mpr (hs.trans (P.cubic_region_shell B))]
  rw [withDensity_congr_ae (g := 1)]
  · exact withDensity_one
  · filter_upwards [ae_restrict_mem hS] with z hz
    simp [P.cubic_flat_conformal B (hs hz)]

theorem cubic_first_ae {p : E → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂P.cubic_firstMeasure a F s, p z) ↔
      ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → p (P.place a y) := by
  rw [cubic_firstMeasure,ae_map_iff (P.place_measurable a).aemeasurable hp,
    ae_restrict_iff' (P.cubic_arc_measurable s)]
  rfl

theorem cubic_null_push {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ P.cubic_region B) (h0 : volume S = 0) :
    ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → P.place a y ∉ S := by
  rw [← P.cubic_first_ae a hS.compl,ae_iff]
  have : {z | ¬ z ∉ S} = S := by ext z; simp
  rw [this,← Measure.restrict_apply_self,P.cubic_region_push a B hS hs,Measure.restrict_apply_self,h0]

theorem cubic_exists_push {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ P.cubic_region B) (h0 : volume S ≠ 0)
    {p : Coordinates → Prop} (hp : ∀ᵐ y ∂P.coordMeasure F, p y) :
    ∃ y, p y ∧ P.arc y = s ∧ P.place a y ∈ S := by
  by_contra! hn
  have h1 : ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → P.place a y ∉ S := by
    filter_upwards [hp] with y hy h2 h3
    exact hn y hy h2 h3
  rw [← P.cubic_first_ae a hS.compl,ae_iff] at h1
  have : {z | ¬ z ∉ S} = S := by ext z; simp
  rw [this,← Measure.restrict_apply_self,P.cubic_region_push a B hS hs,Measure.restrict_apply_self] at h1
  exact h0 h1

theorem cubic_first_integrable {g : E → ℝ} (hg : Measurable g) :
    Integrable g (P.cubic_firstMeasure a F s) ↔
    Integrable (fun y => if P.arc y = s then g (P.place a y) else 0) (P.coordMeasure F) := by
  rw [cubic_firstMeasure,integrable_map_measure hg.aestronglyMeasurable (P.place_measurable a).aemeasurable,
    ← IntegrableOn,← integrable_indicator_iff (P.cubic_arc_measurable s)]
  refine iff_of_eq (congrArg (fun f => Integrable f _) ?_)
  funext y
  simp [Set.indicator]

theorem cubic_first_integral {g : E → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂P.cubic_firstMeasure a F s =
    ∫ y, (if P.arc y = s then g (P.place a y) else 0) ∂P.coordMeasure F := by
  rw [cubic_firstMeasure,integral_map (P.place_measurable a).aemeasurable hg.aestronglyMeasurable,
    ← integral_indicator (P.cubic_arc_measurable s)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [Set.indicator]

/-- Integrability on the first copy from integrability in space. -/
theorem cubic_flat_integrable {S : Set E} (hS : MeasurableSet S) (hs : S ⊆ P.cubic_region B) {g : E → ℝ} (hg : Measurable g)
    (hi : IntegrableOn g S) :
    Integrable (fun y => if P.arc y = s ∧ P.place a y ∈ S then g (P.place a y) else 0)
      (P.coordMeasure F) := by
  have h1 : Integrable (S.indicator g) (P.cubic_firstMeasure a F s) := by
    rw [integrable_indicator_iff hS,IntegrableOn,P.cubic_region_push a B hS hs]
    exact hi
  rw [P.cubic_first_integrable a (hg.indicator hS)] at h1
  refine h1.congr (ae_of_all _ fun y => ?_)
  by_cases h2 : P.arc y = s <;> by_cases h3 : P.place a y ∈ S <;> simp [h2,h3]

theorem cubic_conformal_measurable (F : Factor P) (b : Bool) : Measurable (P.conformal F b) := by
  have h1 : Measurable (P.heightTime b) := by
    unfold heightTime
    cases b <;> simp <;> fun_prop
  have h2 : Continuous F.f := F.continuous.pow 2
  exact ((h2.measurable.comp (h1.comp measurable_norm)).mul_const _).div measurable_norm

theorem cubic_conformal_pos (F : Factor P) (b : Bool) {z : E} (hz : 0 < ‖z‖) : 0 < P.conformal F b z :=
  div_pos (mul_pos (pow_pos (F.pos _) 2) P.radius_pos) hz

/-- Change of variables on the whole first copy. -/
theorem cubic_shell_integral {g : E → ℝ} (hg : Measurable g) (hi : IntegrableOn g P.shell) :
    Integrable (fun y => if P.arc y = s then
        g (P.place a y)/P.conformal F s (P.place a y)^3 else 0)
      (P.coordMeasure F) ∧
    ∫ y, (if P.arc y = s then
        g (P.place a y)/P.conformal F s (P.place a y)^3 else 0)
      ∂P.coordMeasure F = ∫ z in P.shell, g z := by
  let q := P.conformal F s
  have hq : Measurable q := P.cubic_conformal_measurable _ _
  have hgq : Measurable fun z => g z/q z^3 := hg.div (hq.pow_const 3)
  have hd : Measurable fun z => ENNReal.ofReal (q z^3) := (hq.pow_const 3).ennreal_ofReal
  have hSm : MeasurableSet P.shell := measurable_norm measurableSet_Icc
  have he : ∀ᵐ z ∂volume.restrict P.shell, (ENNReal.ofReal (q z^3)).toReal • (g z/q z^3) = g z := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    have h1 : 0 < q z := P.cubic_conformal_pos _ _ (P.radius_pos.trans_le hz.1)
    rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    field_simp
  have hlt : ∀ᵐ z ∂volume.restrict P.shell, ENNReal.ofReal (q z^3) < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · apply (P.cubic_first_integrable a hgq).mp
    rw [cubic_firstMeasure,P.push,integrable_withDensity_iff_integrable_smul' hd hlt]
    exact hi.congr (he.mono fun _ h => h.symm)
  · refine (P.cubic_first_integral a hgq).symm.trans ?_
    rw [cubic_firstMeasure,P.push,integral_withDensity_eq_integral_toReal_smul hd hlt]
    exact integral_congr_ae he

/-! The open coordinate box. -/

def cubic_openBox : Set Coordinates := Ioo 0 P.period ×ˢ (Ioo 0 P.latLength ×ˢ Ioo 0 (2*π))

theorem cubic_openBox_open : IsOpen P.cubic_openBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem cubic_weighted_ae (T : ℝ) (f : ℝ → ℝ) : ∀ᵐ x ∂AxisCells.weighted T f, x ∈ Ioo 0 T := by
  have h1 : ∀ᵐ x ∂AxisCells.weighted T f, x ∈ Ico 0 T := ae_restrict_mem measurableSet_Ico
  have h2 : ∀ᵐ x ∂AxisCells.weighted T f, x ≠ 0 := by
    apply Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    apply withDensity_absolutelyContinuous
    simp
  filter_upwards [h1,h2] with x hx h0
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0),hx.2⟩

theorem cubic_box_ae (F : Factor P) : ∀ᵐ x ∂P.coordMeasure F, x ∈ P.cubic_openBox := by
  have h1 := cubic_weighted_ae P.period F.volumeFactor
  have h2 := cubic_weighted_ae P.latLength P.meridianDensity
  have h3 := cubic_weighted_ae (2*π) (fun _ => 1)
  unfold coordMeasure
  have h4 : ∀ᵐ y ∂P.latMeasure.prod lonMeasure, y ∈ Ioo 0 P.latLength ×ˢ Ioo 0 (2*π) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h2,Measure.quasiMeasurePreserving_snd.ae h3] with y a1 a2
    exact ⟨a1,a2⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,Measure.quasiMeasurePreserving_snd.ae h4] with y a1 a2
  exact ⟨a1,a2⟩

theorem cubic_weighted_dominates {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x ∈ Ioo 0 T, 0 < f x) :
    (volume : Measure ℝ).restrict (Ioo 0 T) ≪ AxisCells.weighted T f := by
  have h1 : (volume : Measure ℝ).restrict (Ioo 0 T) ≪
      (volume.restrict (Ioo 0 T)).withDensity fun x => ENNReal.ofReal (f x) := by
    apply withDensity_absolutelyContinuous' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ENNReal.ofReal_pos.mpr (hp x hx)).ne'
  refine h1.trans ?_
  rw [← restrict_withDensity measurableSet_Ioo]
  exact Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)

theorem cubic_box_dominates (F : Factor P) : (volume : Measure Coordinates).restrict P.cubic_openBox ≪ P.coordMeasure F := by
  have hr := P.radius_pos
  have h1 : (volume : Measure ℝ).restrict (Ioo 0 P.period) ≪ P.clockMeasure F :=
    cubic_weighted_dominates F.volume_continuous fun t _ => pow_pos (pow_pos (F.pos t) 2) 3
  have h2 : (volume : Measure ℝ).restrict (Ioo 0 P.latLength) ≪ P.latMeasure :=
    cubic_weighted_dominates P.meridian_cont fun x hx => mul_pos hr (sin_pos_of_pos_of_lt_pi (div_pos hx.1 hr)
      ((div_lt_iff₀ hr).mpr hx.2))
  have h3 : (volume : Measure ℝ).restrict (Ioo 0 (2*π)) ≪ lonMeasure :=
    cubic_weighted_dominates continuous_const fun _ _ => one_pos
  have := P.lat_finite
  have := P.clock_finite F
  have h4 := h1.prod (h2.prod h3)
  rw [Measure.prod_restrict,Measure.prod_restrict] at h4
  exact h4

theorem cubic_rep_continuous {T x : ℝ} (hx : x ∈ Ioo 0 T) : ContinuousAt (AxisCells.rep T) x := by
  refine continuousAt_id.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (ite_eq_left (Ioo_subset_Ico_self hy)).symm

theorem cubic_place_continuous {x : Coordinates} (hx : x ∈ P.cubic_openBox) : ContinuousAt (P.place a) x := by
  have h1 : ContinuousAt P.clock x := (cubic_rep_continuous hx.1).comp continuousAt_fst
  have h2 : ContinuousAt (fun y : Coordinates => AxisCells.rep P.latLength y.2.1) x :=
    ContinuousAt.comp (g := AxisCells.rep P.latLength) (f := fun y : Coordinates => y.2.1)
      (cubic_rep_continuous hx.2.1) (by fun_prop)
  have h3 : ContinuousAt (fun y : Coordinates => AxisCells.rep (2*π) y.2.2) x :=
    ContinuousAt.comp (g := AxisCells.rep (2*π)) (f := fun y : Coordinates => y.2.2)
      (cubic_rep_continuous hx.2.2) (by fun_prop)
  have h4 : Continuous P.profile := by unfold profile; fun_prop
  have h5 : Continuous (polarArc (R := P.R) a) := by
    unfold Profile.Annular.Data.polarArc
    fun_prop
  have h6 : Continuous a.matrix := a.smooth.continuous
  have h7 : ContinuousAt (P.direction a) x := by
    change ContinuousAt (fun y : Coordinates => a.matrix (AxisCells.rep (2*π) y.2.2)
      (polarArc (R := P.R) a (AxisCells.rep P.latLength y.2.1))) x
    exact (h6.continuousAt.comp h3).clm_apply (h5.continuousAt.comp h2)
  exact ((h4.continuousAt.comp h1).const_mul P.R).smul h7

include B in
theorem cubic_zone_open {x : Coordinates} (hx : x ∈ P.cubic_openBox) (hz : x ∈ P.cubic_set s W) :
    ∀ᶠ y in 𝓝 x, y ∈ P.cubic_openBox ∧ P.arc y = s := by
  have h1 : ContinuousAt P.clock x := (cubic_rep_continuous hx.1).comp continuousAt_fst
  have hr := P.radius_pos
  have hne : P.clock x ≠ P.period/2 := by
    intro h
    have h2 : P.profile (P.clock x) = 5 := by
      rw [h,profile,show min (P.period/2) (P.period-P.period/2) = P.R*log 5 by
        rw [min_eq_left (by linarith)]; unfold period; ring,mul_div_cancel_left₀ _ hr.ne',exp_log (by norm_num)]
    have h3 := (B.inside hz.1).2
    rw [h2] at h3
    linarith [B.pos,B.high]
  have h2 : ∀ᶠ y in 𝓝 x, P.arc y = P.arc x := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [h1.eventually (gt_mem_nhds h)] with y hy
      have hy' : P.clock y < P.period/2 := hy
      rw [arc,arc,decide_eq_false hy'.not_gt,decide_eq_false h.not_gt]
    · filter_upwards [h1.eventually (lt_mem_nhds h)] with y hy
      have hy' : P.period/2 < P.clock y := hy
      rw [arc,arc,decide_eq_true hy',decide_eq_true h]
  filter_upwards [P.cubic_openBox_open.mem_nhds hx,h2] with y h3 h4
  exact ⟨h3,h4.trans hz.2⟩

end Ordered.Charts.Physical
end
