-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicPair
public import Ordered.Proofs.LatitudeGeoZoneFrame

/-! The averages of the regular part, and the limit of the cube difference at a point by dominated convergence. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {F : Factor P} {s : Bool} {W : Set ℝ} (B : P.CubicBand F s W)
  (S : P.HeatFamily F)

theorem cubic_resolvent_measurable : Measurable (P.resolvent S) := by
  have h : Measurable fun p : (Coordinates × Coordinates) × ℝ => exp (-1*p.2) * (S.kernel p.2).val p.1 :=
    (by fun_prop : Measurable fun p : (Coordinates × Coordinates) × ℝ => exp (-1*p.2)).mul S.measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem cubic_yukawa_measurable : Measurable Curvature.yukawaG := by
  unfold Curvature.yukawaG
  fun_prop

theorem cubic_flatPair_measurable (x : Coordinates) : Measurable (P.flatPair a x) :=
  cubic_yukawa_measurable.comp (measurable_norm.comp (measurable_const.sub (P.place_measurable a)))

variable {a}

/-- The averages of the regular part converge to its regular value. -/
theorem cubic_regular_average {A₀ : ℝ} (hK : 0 ≤ P.cubic_slope B A₀) {x : Coordinates} (hb : x ∈ P.cubic_openBox) (hx : x ∈ P.cubic_set s W) {L : ℝ}
    (hL : P.CubicRegularAt B S a A₀ x L) :
    Tendsto (fun r => ⨍ y in Metric.ball x r, (P.resolvent S (x,y) - P.flatPair a x y)) (𝓝[>] 0) (𝓝 L) := by
  have hρ := B.pos
  have hu : Measurable fun y => P.resolvent S (x,y) - P.flatPair a x y :=
    ((P.cubic_resolvent_measurable S).comp measurable_prodMk_left).sub (P.cubic_flatPair_measurable a x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := min (B.r/8) (ε/(2*(P.cubic_slope B A₀+1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have h1 : ∀ᶠ y in 𝓝 x, (y ∈ P.cubic_openBox ∧ P.arc y = s) ∧ ‖P.place a y - P.place a x‖ < t := by
    refine (P.cubic_zone_open B hb hx).and ?_
    have := (P.cubic_place_continuous a hb).tendsto.sub_const (P.place a x)
    rw [sub_self] at this
    simpa using this.norm.eventually (gt_mem_nhds (by simpa using ht))
  obtain ⟨r₀,hr₀,hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hsub : Metric.ball x r ⊆ P.cubic_openBox := fun y hy =>
    (hball y (Metric.ball_subset_ball hr.2.le hy)).1.1
  have hae : ∀ᵐ y ∂volume.restrict (Metric.ball x r),
      P.resolvent S (x,y) - P.flatPair a x y ∈ Metric.closedBall L (ε/2) := by
    have h2 := (P.cubic_box_dominates F).ae_le hL
    have h3 := ae_mono (Measure.restrict_mono hsub le_rfl) h2
    filter_upwards [h3,ae_restrict_mem Metric.isOpen_ball.measurableSet] with y h4 h5
    obtain ⟨⟨-,h6⟩,h7⟩ := hball y (Metric.ball_subset_ball hr.2.le h5)
    rw [Metric.mem_closedBall,Real.dist_eq]
    refine (h4 h6 (h7.trans_le (min_le_left _ _))).trans ?_
    calc
      _ ≤ (P.cubic_slope B A₀+1)*(ε/(2*(P.cubic_slope B A₀+1))) :=
        mul_le_mul (by linarith) (h7.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hfin : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hint : IntegrableOn (fun y => P.resolvent S (x,y) - P.flatPair a x y) (Metric.ball x r) := by
    refine Measure.integrableOn_of_bounded (M := |L|+ε/2) hfin hu.aestronglyMeasurable ?_
    filter_upwards [hae] with y hy
    rw [Metric.mem_closedBall,Real.dist_eq] at hy
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (P.resolvent S (x,y) - P.flatPair a x y) L
    linarith
  have := (convex_closedBall L (ε/2)).set_average_mem Metric.isClosed_closedBall
    (Metric.measure_ball_pos volume x hr.1).ne' hfin hae hint
  exact (Metric.mem_closedBall.mp this).trans_lt (by linarith)

/-- The outer lattice integrand moved to the base point. -/
def cubic_outerPart (z₀ z : E) (r : ℝ) : ℝ := if ‖z₀ - z‖ < r then 0 else Curvature.yukawaG ‖z₀ - z‖^3

theorem cubic_outer_integrable {r : ℝ} (hr : 0 < r) :
    Integrable fun x : E => if ‖x‖ < r then 0 else Curvature.yukawaG ‖x‖^3 := by
  have hY := (Singular.integrable_and_integral_yukawaG_sq_R3 0).1
  simp only [sub_zero] at hY
  refine (hY.const_mul (1/(4*π*r))).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const
      ((cubic_yukawa_measurable.comp measurable_norm).pow_const 3)).aestronglyMeasurable
  · have hn := CubicWindow.yukawa_nn (norm_nonneg x)
    have hp := pi_pos
    split
    · rw [norm_zero]
      positivity
    · rename_i h
      have hx : r ≤ ‖x‖ := not_lt.mp h
      have h1 : Curvature.yukawaG ‖x‖ ≤ 1/(4*π*r) := by
        unfold Curvature.yukawaG
        apply div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith)) (by positivity)
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ = Curvature.yukawaG ‖x‖*Curvature.yukawaG ‖x‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem cubic_outer_moved {r : ℝ} (hr : 0 < r) (z₀ : E) :
    Integrable (fun z => cubic_outerPart z₀ z r) ∧ ∫ z, cubic_outerPart z₀ z r = CubicWindow.outerCube r := by
  constructor
  · exact (cubic_outer_integrable hr).comp_sub_left z₀
  · exact integral_sub_left_eq_self (fun x : E => if ‖x‖ < r then (0:ℝ) else Curvature.yukawaG ‖x‖^3) volume z₀

theorem cubic_outer_measurable (z₀ : E) (r : ℝ) : Measurable fun z => cubic_outerPart z₀ z r := by
  have h : Measurable fun z : E => ‖z₀ - z‖ := by fun_prop
  exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const ((cubic_yukawa_measurable.comp h).pow_const 3)

/-- The limiting integrand after removal of the exterior lattice part. -/
def cubic_innerPart (a : Motion.Axes v) (x y : Coordinates) : ℝ :=
  if P.arc y = s ∧ ‖P.place a y - P.place a x‖ < B.r then
    P.flatPair a x y^3 - P.resolvent S (x,y)^3 else -P.resolvent S (x,y)^3

/-- The target of the cube limit, split at the comparison ball. -/
theorem cubic_target_split {x : Coordinates} (hx : x ∈ P.cubic_set s W)
    (hi : Integrable (P.cubic_innerPart B S a x) (P.coordMeasure F)) :
    Integrable (P.flatCubicOf a F S s x) (P.coordMeasure F) ∧
    (∫ y, P.flatCubicOf a F S s x y ∂P.coordMeasure F) + P.flatTail a x =
      CubicWindow.outerCube B.r + ∫ y, P.cubic_innerPart B S a x y ∂P.coordMeasure F := by
  have hr := P.radius_pos
  have hρ := B.pos
  let z₀ := P.place a x
  obtain ⟨ho,hoi⟩ := cubic_outer_moved hρ z₀
  obtain ⟨h1,h2⟩ := P.cubic_shell_integral a (cubic_outer_measurable z₀ B.r) ho.integrableOn
  have he : P.flatCubicOf a F S s x = fun y => P.cubic_innerPart B S a x y +
      (if P.arc y = s then cubic_outerPart z₀ (P.place a y) B.r/
        P.conformal F s (P.place a y)^3 else 0) := by
    funext y
    unfold flatCubicOf cubic_innerPart
    by_cases ha : P.arc y = s
    · by_cases hd : ‖P.place a y - P.place a x‖ < B.r
      · have hq : P.conformal F s (P.place a y) = 1 := by
          apply P.cubic_flat_conformal B
          apply P.cubic_zone_ball a B hx (r := B.r) (by linarith)
          rwa [Metric.mem_ball,dist_eq_norm]
        have hd' : ‖z₀ - P.place a y‖ < B.r := by rwa [norm_sub_rev]
        rw [ite_eq_left ha,ite_eq_left ha,ite_eq_left ⟨ha,hd⟩,hq,cubic_outerPart,ite_eq_left hd']
        ring
      · have hd' : ¬‖z₀ - P.place a y‖ < B.r := by rwa [norm_sub_rev]
        rw [ite_eq_left ha,ite_eq_left ha,ite_eq_right fun h => hd h.2,cubic_outerPart,ite_eq_right hd',flatPair]
        ring
    · rw [ite_eq_right ha,ite_eq_right ha,ite_eq_right fun h => ha h.1]
      ring
  have htail : P.flatTail a x = ∫ z in P.shellᶜ, cubic_outerPart z₀ z B.r := by
    apply setIntegral_congr_fun (measurable_norm measurableSet_Icc).compl
    intro z hz
    have hn : ¬‖z₀ - z‖ < B.r := by
      intro h
      apply hz
      apply P.cubic_region_shell B
      apply P.cubic_zone_ball a B hx (r := B.r) (by linarith)
      rwa [Metric.mem_ball,dist_eq_norm,norm_sub_rev]
    exact (ite_eq_right hn).symm
  have hSm : MeasurableSet P.shell := measurable_norm measurableSet_Icc
  have hsum : (∫ z in P.shell, cubic_outerPart z₀ z B.r) + ∫ z in P.shellᶜ, cubic_outerPart z₀ z B.r =
      ∫ z, cubic_outerPart z₀ z B.r := integral_add_compl hSm ho
  rw [he]
  refine ⟨hi.add h1,?_⟩
  rw [integral_add hi h1,h2,htail,add_assoc,hsum,hoi,add_comm]

section many
variable {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {C A₀ : ℝ}
    (Y : ∀ i, P.Folded a F (n i) C)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)

/-- The integrand of the cube difference on the mesh. -/
def cubic_innerMesh {n : ℕ} (Y : P.Folded a F n C) (x y : Coordinates) : ℝ :=
  if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) B.r (Y.vertex y) then
    CubicWindow.E (mesh n) (P.cubic_shift Y x y)^3 - Y.valid.C (Y.vertex x) (Y.vertex y)^3
  else -Y.valid.C (Y.vertex x) (Y.vertex y)^3

theorem cubic_innerMesh_measurable {n : ℕ} (Y : P.Folded a F n C) (x : Coordinates) :
    Measurable (P.cubic_innerMesh B Y x) :=
  Y.cells.step fun j => if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) B.r j then
    CubicWindow.E (mesh n) (Y.site j - Y.site (Y.vertex x))^3 - Y.valid.C (Y.vertex x) j^3
    else -Y.valid.C (Y.vertex x) j^3

theorem cubic_near_iff {n : ℕ} (Y : P.Folded a F n C) (x y : Coordinates) :
    CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) B.r (Y.vertex y) ↔
      P.arc y = s ∧ ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < B.r := by
  unfold CubicWindow.Flat.Near
  rw [P.cubic_shift_gap]
  refine and_congr (iff_of_eq (congrArg (· = s) (Y.side y))) ?_
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) B.pos.le (by norm_num)

theorem cubic_cube_mesh {n : ℕ} (Y : P.Folded a F n C) (hs : 32*mesh n ≤ B.r) (h1 : mesh n ≤ 1)
    {x : Coordinates} (hx : Y.CubicInner s W (Y.vertex x)) :
    Y.cube x = CubicWindow.cubeTail (mesh n) B.r +
      ∫ y, P.cubic_innerMesh B Y x y ∂P.coordMeasure F := by
  have hr := P.radius_pos
  have hρ := B.pos
  have X := P.cubic_folded_flat B Y hs
  have hroom := P.cubic_inner_room B Y hx
  have hroom' : CubicWindow.Flat.Room (mesh n) Y.site (P.cubic_flatZone B n) (Y.vertex x) B.r := fun z hz =>
    hroom z (hz.trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))
  have h2 := X.split h1 Y.valid.C hρ (by linarith [mesh_pos n]) hroom'
  have h3 := Y.cells.sum_eq fun j =>
    if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) B.r j then
      CubicWindow.E (mesh n) (Y.site j - Y.site (Y.vertex x))^3 - Y.valid.C (Y.vertex x) j^3
    else -Y.valid.C (Y.vertex x) j^3
  simp only [Y.exact,one_mul] at h3
  rw [← h3] at h2
  have h4 : Y.G.row Y.valid.C 1 (Y.vertex x) = ∑ j, Y.G.w j*Y.valid.C (Y.vertex x) j^3 := by simp [Mesh.row]
  rw [Folded.cube,CubicWindow.green_eq,h4]
  exact h2

/-- Integrable majorant of the mesh integrands. -/
def cubic_cubeMajor (a : Motion.Axes v) (A₀ : ℝ) (x y : Coordinates) : ℝ :=
  5*P.cubic_windowConst B A₀*(174960*(4*π*exp (2*B.r)))^2*
    (if P.arc y = s ∧ P.place a y ∈ Metric.ball (P.place a x) (2*B.r) then
      Curvature.yukawaG ‖P.place a y - P.place a x‖^2 else 0) + 4*P.cubic_windowConst B A₀^3

theorem cubic_cubeMajor_integrable (A₀ : ℝ) {x : Coordinates} (hx : x ∈ P.cubic_set s W) :
    Integrable (P.cubic_cubeMajor B a A₀ x) (P.coordMeasure F) := by
  have hY := (Singular.integrable_and_integral_yukawaG_sq_R3 (P.place a x)).1
  have hm : Measurable fun z : E => Curvature.yukawaG ‖z - P.place a x‖^2 :=
    (cubic_yukawa_measurable.comp (by fun_prop : Measurable fun z : E => ‖z - P.place a x‖)).pow_const 2
  exact ((P.cubic_flat_integrable a B Metric.isOpen_ball.measurableSet
    (P.cubic_zone_ball a B hx (by linarith)) hm hY.integrableOn).const_mul _).add (integrable_const _)

theorem cubic_innerMesh_bound {n : ℕ} (Y : P.Folded a F n C)
    (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀)
    (hs : 32*mesh n ≤ B.r) {x y : Coordinates}
    (hx : Y.CubicInner s W (Y.vertex x)) (hne : P.arc y = s → ‖P.place a y - P.place a x‖ < 2*B.r → P.place a y ≠ P.place a x) :
    ‖P.cubic_innerMesh B Y x y‖ ≤ P.cubic_cubeMajor B a A₀ x y := by
  have hr := P.radius_pos
  have hρ := B.pos
  have hm := mesh_pos n
  have X := P.cubic_folded_flat B Y hs
  have hroom := P.cubic_inner_room B Y hx
  have hsmall : mesh n ≤ B.r/4 := by linarith
  let M := P.cubic_windowConst B A₀
  have hM : 0 ≤ M := CubicWindow.Flat.compare_nn hY hρ
  have hC := CubicWindow.Flat.green_nn hY Y.valid (Y.vertex x) (Y.vertex y)
  have hpi := pi_pos
  rw [Real.norm_eq_abs]
  unfold cubic_innerMesh
  split
  · rename_i hnear
    have h1 := X.compare hY Y.valid hx.1 hρ hsmall hroom _ hnear.2
    rw [CubicWindow.Flat.error,X.lift_at _ hnear.1] at h1
    have h2 := CubicWindow.Flat.cube_gap (CubicWindow.E_nn hm (P.cubic_shift Y x y)) hC h1
    obtain ⟨h3,h4⟩ := (P.cubic_near_iff B Y x y).mp hnear
    have h5 : ‖P.place a y - P.place a x‖ < 2*B.r := by
      have := norm_sub_norm_le (P.place a y - P.place a x) (CubicWindow.pt (mesh n) (P.cubic_shift Y x y))
      rw [norm_sub_rev (P.place a y - P.place a x) (CubicWindow.pt (mesh n) (P.cubic_shift Y x y))] at this
      linarith [P.cubic_shift_near Y x y]
    have h6 : 0 < ‖P.place a y - P.place a x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne h3 h5))
    have h7 := CubicWindow.inverse_yukawa h6 h5.le
    have h8 : CubicWindow.E (mesh n) (P.cubic_shift Y x y) ≤
        174960*(4*π*exp (2*B.r))*Curvature.yukawaG ‖P.place a y - P.place a x‖ := by
      have := P.cubic_shift_bound Y x y
      rw [← le_div_iff₀ h6,div_eq_mul_inv] at this
      refine this.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h7 (by norm_num)
    have h9 := pow_le_pow_left₀ (CubicWindow.E_nn hm _) h8 2
    unfold cubic_cubeMajor
    rw [ite_eq_left ⟨h3,by rwa [Metric.mem_ball,dist_eq_norm]⟩]
    have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 5*M)
    have h11 : 0 ≤ M^3 := by positivity
    change _ ≤ 5*M*(174960*(4*π*exp (2*B.r)))^2*Curvature.yukawaG ‖P.place a y - P.place a x‖^2 + 4*M^3
    change _ ≤ 5*M*_ + 3*M^3 at h2
    calc
      _ ≤ _ := h2
      _ ≤ 5*M*(174960*(4*π*exp (2*B.r))*Curvature.yukawaG ‖P.place a y - P.place a x‖)^2 + 4*M^3 := by linarith
      _ = _ := by ring
  · rename_i hnear
    have h1 := X.outside hY Y.valid hx.1 hρ hsmall hroom _ hnear
    have h2 := pow_le_pow_left₀ hC h1 3
    rw [abs_neg,abs_of_nonneg (by positivity)]
    unfold cubic_cubeMajor
    have h3 : 0 ≤ (if P.arc y = s ∧ P.place a y ∈ Metric.ball (P.place a x) (2*B.r) then
      Curvature.yukawaG ‖P.place a y - P.place a x‖^2 else 0) := by split <;> positivity
    have h4 : 0 ≤ M^3 := by positivity
    change _ ≤ 5*M*_*_ + 4*M^3
    have h5 : 0 ≤ 5*M*(174960*(4*π*exp (2*B.r)))^2*(if P.arc y = s ∧ P.place a y ∈ Metric.ball (P.place a x) (2*B.r) then
      Curvature.yukawaG ‖P.place a y - P.place a x‖^2 else 0) := by positivity
    change _ ≤ M^3 at h2
    linarith

include B hn hY

/-- Limit of the cube difference at a point of the zone. -/
theorem cubic_cube_limit_at {x : Coordinates} (hx : x ∈ P.cubic_set s W) (hin : ∀ᶠ i in atTop, (Y i).CubicInner s W ((Y i).vertex x))
    (hC : ∀ᵐ y ∂P.coordMeasure F,
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y)) atTop (𝓝 (P.resolvent S (x,y)))) :
    Integrable (P.flatCubicOf a F S s x) (P.coordMeasure F) ∧
    Tendsto (fun i => (Y i).cube x) atTop (𝓝 ((∫ y, P.flatCubicOf a F S s x y
      ∂P.coordMeasure F) + P.flatTail a x)) := by
  have hr := P.radius_pos
  have hρ := B.pos
  have hball : Metric.ball (P.place a x) (2*B.r) ⊆ P.cubic_region B := P.cubic_zone_ball a B hx (by linarith)
  have hsph : Metric.sphere (P.place a x) B.r ⊆ P.cubic_region B := fun z hz => hball (by
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_ball,hz]
    linarith)
  have hne : ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → P.place a y ∉ ({P.place a x} : Set E) :=
    P.cubic_null_push a B (measurableSet_singleton _)
      (singleton_subset_iff.mpr (hball (Metric.mem_ball_self (by positivity)))) (measure_singleton _)
  have hns := P.cubic_null_push a B Metric.isClosed_sphere.measurableSet hsph
    (Measure.addHaar_sphere volume (P.place a x) B.r)
  have hev : ∀ᶠ i in atTop, 32*mesh (n i) ≤ B.r ∧ mesh (n i) ≤ 1 := by
    filter_upwards [cubic_spacing_small hn (by positivity : 0 < B.r/32),cubic_spacing_small hn one_pos] with i h1 h2
    exact ⟨by linarith,h2⟩
  have hbound : ∀ᶠ i in atTop, ∀ᵐ y ∂P.coordMeasure F,
      ‖P.cubic_innerMesh B (Y i) x y‖ ≤ P.cubic_cubeMajor B a A₀ x y := by
    filter_upwards [hev,hin] with i h1 h2
    filter_upwards [hne] with y h3
    exact P.cubic_innerMesh_bound B (Y i) (hY i) h1.1 h2 fun h4 _ => h3 h4
  have hlim : ∀ᵐ y ∂P.coordMeasure F,
      Tendsto (fun i => P.cubic_innerMesh B (Y i) x y) atTop (𝓝 (P.cubic_innerPart B S a x y)) := by
    filter_upwards [hC,hne,hns] with y h1 h2 h3
    have hnorm : Tendsto (fun i => ‖CubicWindow.pt (mesh (n i)) (P.cubic_shift (Y i) x y)‖) atTop
        (𝓝 ‖P.place a y - P.place a x‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => (abs_norm_sub_norm_le _ _).trans
        (P.cubic_shift_near (Y i) x y)) ?_
      simpa using (cubic_spacing_limit hn).const_mul 4
    unfold cubic_innerPart
    by_cases ha : P.arc y = s
    · have hd : ‖P.place a y - P.place a x‖ ≠ B.r := by
        intro h4
        exact h3 ha (by rwa [Metric.mem_sphere,dist_eq_norm])
      rcases lt_or_gt_of_ne hd with h4 | h4
      · rw [ite_eq_left ⟨ha,h4⟩]
        refine (((P.cubic_shift_limit hn Y x y (h2 ha)).pow 3).sub (h1.pow 3)).congr' ?_
        filter_upwards [hnorm.eventually (gt_mem_nhds h4)] with i h5
        exact (ite_eq_left ((P.cubic_near_iff B (Y i) x y).mpr ⟨ha,h5⟩)).symm
      · rw [ite_eq_right fun h => h.2.not_gt h4]
        refine (h1.pow 3).neg.congr' ?_
        filter_upwards [hnorm.eventually (lt_mem_nhds h4)] with i h5
        exact (ite_eq_right fun h => ((P.cubic_near_iff B (Y i) x y).mp h).2.not_gt h5).symm
    · rw [ite_eq_right fun h => ha h.1]
      refine (h1.pow 3).neg.congr fun i => ?_
      exact (ite_eq_right fun h => ha ((P.cubic_near_iff B (Y i) x y).mp h).1).symm
  have hmaj := P.cubic_cubeMajor_integrable (a := a) B A₀ hx
  have hinner : Integrable (P.cubic_innerPart B S a x) (P.coordMeasure F) := by
    refine hmaj.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (P.cubic_innerMesh_measurable B (Y i) x).aestronglyMeasurable) hlim) ?_
    have hbs : ∀ᵐ y ∂P.coordMeasure F, ∀ᶠ i in atTop,
        ‖P.cubic_innerMesh B (Y i) x y‖ ≤ P.cubic_cubeMajor B a A₀ x y := by
      filter_upwards [hne] with y h3
      filter_upwards [hev,hin] with i h1 h2
      exact P.cubic_innerMesh_bound B (Y i) (hY i) h1.1 h2 fun h4 _ => h3 h4
    filter_upwards [hlim,hbs] with y h1 h2
    exact le_of_tendsto h1.norm h2
  obtain ⟨h1,h2⟩ := P.cubic_target_split B S hx hinner
  refine ⟨h1,?_⟩
  rw [h2]
  have h3 := tendsto_integral_filter_of_dominated_convergence (P.cubic_cubeMajor B a A₀ x)
    (Eventually.of_forall fun i => (P.cubic_innerMesh_measurable B (Y i) x).aestronglyMeasurable) hbound hmaj hlim
  refine ((CubicWindow.tail_limit hρ (cubic_spacing_limit hn) fun i => mesh_pos _).add h3).congr' ?_
  filter_upwards [hev,hin] with i h4 h5
  exact (P.cubic_cube_mesh B (Y i) h4.1 h4.2 h5).symm

end many
end Ordered.Charts.Physical
end
