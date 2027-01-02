-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldOdd

/-! The regular value of the fourth row with the common exclusion in chord distance. By dominated convergence it is the absolutely convergent integral, up to the powers of the Yukawa kernel between a Euclidean and a chord ball. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField FiniteParts FiniteParts.Flux

/-- A power of the Yukawa kernel inside the ball of radius r and outside the chord ball. -/
def scalarFold_shell (R r : ℝ) (k : ℕ) (z₀ : E) (η : ℝ) : ℝ :=
  ∫ z in {z | ‖z - z₀‖ < r ∧ η < scalarFold_dist R z₀ z}, yukawaG ‖z - z₀‖^k

theorem scalarFold_dist_meas (R : ℝ) (z₀ : E) : Measurable (scalarFold_dist R z₀) := by
  unfold scalarFold_dist; fun_prop

theorem scalarFold_yukawa_meas : Measurable yukawaG := by unfold yukawaG; fun_prop

theorem scalarFold_shell_set (R r : ℝ) (z₀ : E) (η : ℝ) :
    MeasurableSet {z | ‖z - z₀‖ < r ∧ η < scalarFold_dist R z₀ z} :=
  (measurableSet_lt (measurable_id.sub_const z₀).norm measurable_const).inter
    (measurableSet_lt measurable_const (scalarFold_dist_meas R z₀))

/-- Outside a ball the powers are integrable. -/
theorem scalarFold_outer_int {k : ℕ} (hk : k = 3 ∨ k = 4) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : E => yukawaG ‖x‖^k) {x | r ≤ ‖x‖} := by
  have h3 : IntegrableOn (fun x : E => yukawaG ‖x‖^3) {x | r ≤ ‖x‖} := by
    have h := Charts.Physical.cubic_outer_integrable hr
    have hm : MeasurableSet {x : E | r ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
    rw [← integrable_indicator_iff hm]
    refine h.congr (ae_of_all _ fun x => ?_)
    by_cases hx : ‖x‖ < r
    · simp [hx]
    · simp [hx,not_lt.mp hx]
  rcases hk with rfl | rfl
  · exact h3
  · have hm : MeasurableSet {x : E | r ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
    refine (h3.const_mul (1/(4*π*r))).mono' ((scalarFold_yukawa_meas.comp measurable_norm).pow_const 4).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have h0 := CubicWindow.yukawa_nn (norm_nonneg x)
    have h1 : yukawaG ‖x‖ ≤ 1/(4*π*r) := by
      unfold yukawaG
      exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith [norm_nonneg x])) (by positivity)
        (mul_le_mul_of_nonneg_left hx (by positivity))
    rw [Real.norm_of_nonneg (pow_nonneg h0 4),pow_succ']
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 3)

/-- The integral between two radii. -/
theorem scalarFold_annulus {k : ℕ} (hk : k = 3 ∨ k = 4) {r s : ℝ} (hs : 0 < s) (hsr : s < r) (z₀ : E) :
    IntegrableOn (fun z : E => yukawaG ‖z - z₀‖^k) {z | s < ‖z - z₀‖ ∧ ‖z - z₀‖ < r} ∧
    (∫ z in {z : E | s < ‖z - z₀‖ ∧ ‖z - z₀‖ < r}, yukawaG ‖z - z₀‖^k) =
      (∫ x in {x : E | s < ‖x‖}, yukawaG ‖x‖^k) - ∫ x : E, if ‖x‖ < r then 0 else yukawaG ‖x‖^k := by
  have hm (t : ℝ) : MeasurableSet {x : E | t ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hm' : MeasurableSet {x : E | s < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hA : MeasurableSet {x : E | s < ‖x‖ ∧ ‖x‖ < r} :=
    hm'.inter (measurableSet_lt measurable_norm measurable_const)
  have h1 := scalarFold_outer_int hk hs
  have hio : IntegrableOn (fun x : E => yukawaG ‖x‖^k) {x | s < ‖x‖} := h1.mono_set fun x (hx : s < ‖x‖) => (hx.le : s ≤ ‖x‖)
  have hi : IntegrableOn (fun x : E => yukawaG ‖x‖^k) {x | s < ‖x‖ ∧ ‖x‖ < r} := hio.mono_set fun x hx => hx.1
  have ho := scalarFold_outer_int hk (hs.trans hsr)
  have hpre : {z : E | s < ‖z - z₀‖ ∧ ‖z - z₀‖ < r} = (fun z => z - z₀) ⁻¹' {x : E | s < ‖x‖ ∧ ‖x‖ < r} := rfl
  have hmp : MeasurePreserving (fun z : E => z - z₀) volume volume := measurePreserving_sub_right volume z₀
  have hemb : MeasurableEmbedding (fun z : E => z - z₀) := (MeasurableEquiv.subRight z₀).measurableEmbedding
  constructor
  · rw [hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hi
  · rw [hpre,hmp.setIntegral_preimage_emb hemb (fun x => yukawaG ‖x‖^k)]
    have hu : {x : E | s < ‖x‖} = {x | s < ‖x‖ ∧ ‖x‖ < r} ∪ {x | r ≤ ‖x‖} := by
      ext x
      constructor
      · intro hx
        rcases lt_or_ge ‖x‖ r with h | h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr h
      · rintro (hx | hx)
        · exact hx.1
        · exact hsr.trans_le hx
    have hd : Disjoint {x : E | s < ‖x‖ ∧ ‖x‖ < r} {x | r ≤ ‖x‖} :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_lt.mpr hx')
    rw [hu,setIntegral_union hd (hm r) hi ho,← integral_indicator (hm r)]
    have he : (fun x : E => ({x : E | r ≤ ‖x‖}).indicator (fun x => yukawaG ‖x‖^k) x) =
        fun x => if ‖x‖ < r then 0 else yukawaG ‖x‖^k := by
      funext x
      by_cases hx : ‖x‖ < r
      · simp [hx]
      · simp [hx,not_lt.mp hx]
    rw [show ({x : E | r ≤ ‖x‖}).indicator (fun x => yukawaG ‖x‖^k) =
      fun x => if ‖x‖ < r then 0 else yukawaG ‖x‖^k from he]
    ring

/-- For the cube the difference of the two exclusions is of relative order η. -/
theorem scalarFold_shell3 {R p r : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) {z₀ : E} (hz : ‖z₀‖ = R*p) (hr : 0 < r)
    (hr1 : r ≤ 1) : Tendsto (fun η => scalarFold_shell R r 3 z₀ η - yuk3 (p*η)) (𝓝[>] 0)
      (𝓝 (-CubicWindow.outerCube r)) := by
  have hp0 : 0 < p := by linarith
  have hu : Tendsto (fun η : ℝ => p*η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => p*η) (𝓝 0) (𝓝 (p*0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  let c := 1/(16*π^2)
  have hc : 0 < c := by positivity
  have hlo : Tendsto (fun η : ℝ => -CubicWindow.outerCube r - c*(p*η)) (𝓝[>] 0) (𝓝 (-CubicWindow.outerCube r)) := by
    simpa using tendsto_const_nhds.sub (hu.const_mul c)
  have hhi : Tendsto (fun η : ℝ => -CubicWindow.outerCube r + c*(2*(p*η))) (𝓝[>] 0) (𝓝 (-CubicWindow.outerCube r)) := by
    simpa using (tendsto_const_nhds (x := -CubicWindow.outerCube r)).add ((hu.const_mul 2).const_mul c)
  have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ p*η ≤ 1/2 ∧ p*η < r/2 := by
    filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hu.eventually (gt_mem_nhds (half_pos hr))] with η h1 h2 h3
    exact ⟨h1,h2.le,h3⟩
  have hkey : ∀ᶠ η in 𝓝[>] (0:ℝ), -CubicWindow.outerCube r - c*(p*η) ≤ scalarFold_shell R r 3 z₀ η - yuk3 (p*η) ∧
      scalarFold_shell R r 3 z₀ η - yuk3 (p*η) ≤ -CubicWindow.outerCube r + c*(2*(p*η)) := by
    filter_upwards [hev] with η ⟨h1,h2,h3⟩
    let u := p*η
    have hu0 : 0 < u := by positivity
    have hlt : u*(1+u) < r := by nlinarith
    have hlt' : 0 < u*(1-u) := by apply mul_pos hu0; linarith
    have hlt2 : u*(1-u) < r := by nlinarith
    obtain ⟨i1,e1⟩ := scalarFold_annulus (k := 3) (Or.inl rfl) (by positivity : 0 < u*(1+u)) hlt z₀
    obtain ⟨i2,e2⟩ := scalarFold_annulus (k := 3) (Or.inl rfl) hlt' hlt2 z₀
    have hsub1 : {z : E | u*(1+u) < ‖z - z₀‖ ∧ ‖z - z₀‖ < r} ⊆ {z | ‖z - z₀‖ < r ∧ η < scalarFold_dist R z₀ z} :=
      fun z hz' => ⟨hz'.2,(scalarFold_between hR hp hz h1 h2 (hz'.2.trans_le hr1)).1 hz'.1⟩
    have hsub2 : {z | ‖z - z₀‖ < r ∧ η < scalarFold_dist R z₀ z} ⊆ {z : E | u*(1-u) < ‖z - z₀‖ ∧ ‖z - z₀‖ < r} :=
      fun z hz' => ⟨(scalarFold_between hR hp hz h1 h2 (hz'.1.trans_le hr1)).2 hz'.2,hz'.1⟩
    have hnn (z : E) : 0 ≤ yukawaG ‖z - z₀‖^3 := pow_nonneg (CubicWindow.yukawa_nn (norm_nonneg _)) 3
    have m1 : (∫ z in {z : E | u*(1+u) < ‖z - z₀‖ ∧ ‖z - z₀‖ < r}, yukawaG ‖z - z₀‖^3) ≤ scalarFold_shell R r 3 z₀ η :=
      setIntegral_mono_set (i2.mono_set hsub2) (ae_of_all _ hnn) (Eventually.of_forall fun z hz => hsub1 hz)
    have m2 : scalarFold_shell R r 3 z₀ η ≤ ∫ z in {z : E | u*(1-u) < ‖z - z₀‖ ∧ ‖z - z₀‖ < r}, yukawaG ‖z - z₀‖^3 :=
      setIntegral_mono_set i2 (ae_of_all _ hnn) (Eventually.of_forall fun z hz => hsub2 hz)
    rw [e1] at m1
    rw [e2] at m2
    have d1 := (yuk3_diff hu0 (by nlinarith : u ≤ u*(1+u))).2
    have d2 := (yuk3_diff hlt' (by nlinarith : u*(1-u) ≤ u)).2
    have f1 : (u*(1+u)-u)/u = u := by field_simp; ring
    have f2 : (u-u*(1-u))/(u*(1-u)) ≤ 2*u := by
      rw [div_le_iff₀ hlt']; nlinarith [sq_nonneg u, mul_pos hu0 hu0]
    rw [f1] at d1
    have d2' := d2.trans (mul_le_mul_of_nonneg_left f2 hc.le)
    change yuk3 (u*(1+u)) - CubicWindow.outerCube r ≤ _ at m1
    change _ ≤ yuk3 (u*(1-u)) - CubicWindow.outerCube r at m2
    change _ ≤ c*u at d1
    constructor
    · change _ - c*u ≤ _ - yuk3 u; linarith
    · change _ - yuk3 u ≤ _ + c*(2*u); linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hkey.mono fun _ h => h.1) (hkey.mono fun _ h => h.2)

theorem scalarFold_dist_ray {R p : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) {z₀ : E} (hz : ‖z₀‖ = R*p) {w : E}
    (hw : 0 < ‖z₀ + w‖) (η : ℝ) : η < scalarFold_dist R z₀ (z₀ + w) ↔ p*η < scalarFold_ray z₀ w := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  have h0 : 0 < ‖z₀‖ := by rw [hz]; positivity
  have h1 : √(‖z₀‖*‖z₀ + w‖) = ‖z₀‖*√(‖z₀ + w‖/‖z₀‖) := by
    rw [← sqrt_sq (by positivity : 0 ≤ ‖z₀‖*√(‖z₀ + w‖/‖z₀‖)),mul_pow,sq_sqrt (by positivity)]
    congr 1
    field_simp
  have h2 : scalarFold_ray z₀ w = p*scalarFold_dist R z₀ (z₀ + w) := by
    unfold scalarFold_ray scalarFold_dist
    rw [h1,add_sub_cancel_left,hz]
    have : 0 < √(‖z₀ + w‖/(R*p)) := sqrt_pos.mpr (by positivity)
    field_simp
  rw [h2]
  exact (mul_lt_mul_iff_right₀ hp0).symm

/-- The two exclusions differ to first order by an odd function of the direction. -/
theorem scalarFold_shell4 {R p r : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) {z₀ : E} (hz : ‖z₀‖ = R*p) (hr : 0 < r)
    (hr1 : r ≤ 1/2) : Tendsto (fun η => scalarFold_shell R r 4 z₀ η - yuk4 (p*η)) (𝓝[>] 0)
      (𝓝 (-CubicWindow.sf_outer4 r)) := by
  have hp0 : 0 < p := by linarith
  have hz1 : 1 ≤ ‖z₀‖ := by rw [hz]; nlinarith
  have hu : Tendsto (fun η : ℝ => p*η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => p*η) (𝓝 0) (𝓝 (p*0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  let c := 1328*π*(4*π)⁻¹^4
  have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ 2*(p*η) < r := by
    filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds (half_pos hr))] with η h1 h2
    exact ⟨h1,by linarith⟩
  have hYm : Measurable fun w : E => yukawaG ‖w‖^4 := (scalarFold_yukawa_meas.comp measurable_norm).pow_const 4
  have hkey : ∀ᶠ η in 𝓝[>] (0:ℝ), ‖(scalarFold_shell R r 4 z₀ η - yuk4 (p*η)) - -CubicWindow.sf_outer4 r‖ ≤ c*(p*η) := by
    filter_upwards [hev] with η ⟨h1,h2⟩
    let u := p*η
    have hu0 : 0 < u := by positivity
    have hu4 : u ≤ 1/2 := by change 2*u < r at h2; linarith
    have hzw (w : E) (hw : ‖w‖ < r) : 0 < ‖z₀ + w‖ := by
      have := norm_sub_norm_le z₀ (-w)
      rw [sub_neg_eq_add,norm_neg] at this
      linarith
    have hbet (w : E) (hw : ‖w‖ < 1) := scalarFold_between (z := z₀ + w) hR hp hz h1 hu4
      (by rwa [add_sub_cancel_left])
    simp only [add_sub_cancel_left] at hbet
    have hzw1 (w : E) (hw : ‖w‖ < 1) : 0 < ‖z₀ + w‖ := by
      have := norm_sub_norm_le z₀ (-w)
      rw [sub_neg_eq_add,norm_neg] at this
      linarith
    let A₁ : Set E := {w | ‖w‖ < r ∧ u < scalarFold_ray z₀ w}
    let A₂ : Set E := {w | u < ‖w‖ ∧ ‖w‖ < r}
    have hraym : Measurable (scalarFold_ray z₀) := by unfold scalarFold_ray; fun_prop
    have hA₁ : MeasurableSet A₁ := (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_const hraym)
    have hA₂ : MeasurableSet A₂ := (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
    have e1 : scalarFold_shell R r 4 z₀ η = ∫ w in A₁, yukawaG ‖w‖^4 := by
      unfold scalarFold_shell
      rw [← integral_indicator (scalarFold_shell_set R r z₀ η),← integral_indicator hA₁,
        ← integral_add_left_eq_self _ z₀]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      have hiff : z₀ + w ∈ {z | ‖z - z₀‖ < r ∧ η < scalarFold_dist R z₀ z} ↔ w ∈ A₁ := by
        change (‖z₀ + w - z₀‖ < r ∧ _) ↔ (‖w‖ < r ∧ _)
        rw [add_sub_cancel_left]
        exact and_congr_right fun h => scalarFold_dist_ray hR hp hz (hzw w h) η
      by_cases h : w ∈ A₁
      · rw [indicator_of_mem h]
        exact (indicator_of_mem (hiff.mpr h) _).trans (by rw [add_sub_cancel_left])
      · rw [indicator_of_notMem h]
        exact indicator_of_notMem (fun h' => h (hiff.mp h')) _
    obtain ⟨i2,e2⟩ := scalarFold_annulus (k := 4) (Or.inr rfl) hu0 (by linarith : u < r) (0:E)
    simp only [sub_zero] at i2 e2
    have hlow : A₁ ⊆ {w : E | u*(1-u) < ‖w‖ ∧ ‖w‖ < r} := fun w hw =>
      ⟨(hbet w (by linarith [hw.1])).2 ((scalarFold_dist_ray hR hp hz (hzw w hw.1) η).mpr hw.2),hw.1⟩
    have hlt' : 0 < u*(1-u) := mul_pos hu0 (by linarith)
    obtain ⟨i3,-⟩ := scalarFold_annulus (k := 4) (Or.inr rfl) hlt' (by nlinarith : u*(1-u) < r) (0:E)
    simp only [sub_zero] at i3
    have i1 : IntegrableOn (fun w : E => yukawaG ‖w‖^4) A₁ := i3.mono_set hlow
    have hgap : scalarFold_gap z₀ r u = fun w => A₁.indicator (fun w => yukawaG ‖w‖^4) w -
        A₂.indicator (fun w => yukawaG ‖w‖^4) w := by
      funext w
      unfold scalarFold_gap
      by_cases c0 : ‖w‖ < r <;> by_cases c1 : u < scalarFold_ray z₀ w <;> by_cases c2 : u < ‖w‖ <;>
        simp [A₁,A₂,indicator,c0,c1,c2]
    have hgi : Integrable (scalarFold_gap z₀ r u) := by
      rw [hgap]
      exact (i1.integrable_indicator hA₁).sub (i2.integrable_indicator hA₂)
    have hgv : (∫ w, scalarFold_gap z₀ r u w) = (∫ w in A₁, yukawaG ‖w‖^4) - ∫ w in A₂, yukawaG ‖w‖^4 := by
      rw [hgap,integral_sub (i1.integrable_indicator hA₁) (i2.integrable_indicator hA₂),
        integral_indicator hA₁,integral_indicator hA₂]
    have hodd := scalarFold_odd hz1 hr1 hu0 h2
      (fun w hw h => (hbet w hw).2 ((scalarFold_dist_ray hR hp hz (hzw1 w hw) η).mpr h))
      (fun w hw h => (scalarFold_dist_ray hR hp hz (hzw1 w hw) η).mp ((hbet w hw).1 h)) hgi
    rw [hgv,← e1] at hodd
    change |_ - ∫ w in {w : E | u < ‖w‖ ∧ ‖w‖ < r}, yukawaG ‖w‖^4| ≤ _ at hodd
    rw [e2] at hodd
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) hodd
    congr 1
    change _ - yuk4 u - -CubicWindow.sf_outer4 r = _ - (yuk4 u - CubicWindow.sf_outer4 r)
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hkey ?_
  simpa using hu.const_mul c

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) (S : P.HeatFamily (factor P)) (s : Bool)

theorem scalarFold_apart_meas (η : ℝ) (x : Coordinates) : MeasurableSet (apart P a η x) :=
  measurableSet_lt measurable_const ((chord_at _).comp (P.lift_meas a))

/-- The regular value of the fourth row. -/
theorem scalarFold_four_value {x : Coordinates} {D B r : ℝ} (hr : 0 < r) (hr' : 1/5 + 2*r ≤ 1/4)
    (hx : x ∈ P.zoneOf (1/4) s)
    (hm : AEStronglyMeasurable (P.sf_fourLimit width_pos (width_small P) s S a r D x) (P.coordMeasure (factor P)))
    (hb : ∀ᵐ y ∂P.coordMeasure (factor P),
      ‖P.sf_fourLimit width_pos (width_small P) s S a r D x y‖ ≤ B*(1 + P.sf_inv s a x y^2)) :
    Tendsto (fun η => common4 P a S η x - yuk4 (P.profile (P.clock x)*η) -
      4*D*yuk3 (P.profile (P.clock x)*η)) (𝓝[>] 0)
      (𝓝 ((∫ y, P.sf_fourLimit width_pos (width_small P) s S a r D x y ∂P.coordMeasure (factor P)) -
        CubicWindow.sf_outer4 r - 4*D*CubicWindow.outerCube r)) := by
  let ν := P.coordMeasure (factor P)
  let L := P.sf_fourLimit width_pos (width_small P) s S a r D x
  let z₀ := P.place a x
  let p := P.profile (P.clock x)
  have hR := P.radius_pos
  have hr1 : r ≤ 1/40 := by linarith
  have hz₀ : ‖z₀‖ = P.R*p := P.place_norm a x
  have hz₀R : P.R+1/4 < ‖z₀‖ ∧ ‖z₀‖ < 5*P.R-1/4 := by rw [hz₀]; exact hx.1
  have hp : 1 ≤ p := by
    by_contra! h
    have := hz₀R.1; rw [hz₀] at this
    nlinarith
  obtain ⟨κ,hκ,hother⟩ := scalarFold_other P a hx
  have harc : P.arc x = s := hx.2
  have hmaj : Integrable (fun y => B*(1 + P.sf_inv s a x y^2)) ν :=
    ((integrable_const 1).add (P.sf_major_integrable s a _ x).2).const_mul _
  have hLi : Integrable L ν := hmaj.mono' hm hb
  have hpos : ∀ᵐ y ∂ν, 0 < chord (P.lift a x) (P.lift a y) := by
    filter_upwards [P.sf_distinct s a (factor P) x] with y hy
    by_cases h : P.arc y = s
    · rw [scalarFold_chord P a (h.trans harc.symm)]
      have h1 : 0 < ‖P.place a y - P.place a x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy h))
      have h2 : 0 < ‖P.place a y‖ := hR.trans_le (P.sf_place_shell a y).1
      have h3 : 0 < ‖P.place a x‖ := hR.trans_le (P.sf_place_shell a x).1
      unfold scalarFold_dist; positivity
    · exact hκ.trans_le (hother y h)
  -- the regular part, by dominated convergence
  have hI : Tendsto (fun η => ∫ y in apart P a η x, L y ∂ν) (𝓝[>] 0) (𝓝 (∫ y, L y ∂ν)) := by
    have h1 : Tendsto (fun η => ∫ y, (apart P a η x).indicator L y ∂ν) (𝓝[>] 0) (𝓝 (∫ y, L y ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun η => hm.indicator (scalarFold_apart_meas P a η x))
        (Eventually.of_forall fun η => ?_) hmaj ?_
      · filter_upwards [hb] with y hy
        exact (norm_indicator_le_norm_self _ _).trans hy
      · filter_upwards [hpos] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hy)] with η hη
        exact (indicator_of_mem (show y ∈ apart P a η x from hη) _).symm
    exact h1.congr fun η => integral_indicator (scalarFold_apart_meas P a η x)
  -- the flat part
  let φ (z : E) := yukawaG ‖z - z₀‖^4 + 4*D*yukawaG ‖z - z₀‖^3
  have hφm : Measurable φ := by
    have h1 : Measurable fun z : E => yukawaG ‖z - z₀‖ :=
      scalarFold_yukawa_meas.comp (measurable_id.sub_const z₀).norm
    exact (h1.pow_const 4).add ((h1.pow_const 3).const_mul _)
  have hball : ∀ z, ‖z - z₀‖ < r → P.flatOf (1/5) z := by
    intro z hz
    have h1 := abs_le.mp ((abs_norm_sub_norm_le z z₀).trans hz.le)
    exact ⟨by linarith [hz₀R.1],by linarith [hz₀R.2]⟩
  have hsplit : ∀ η : ℝ, 0 < η → η < κ → common4 P a S η x = (∫ y in apart P a η x, L y ∂ν) +
      (scalarFold_shell P.R r 4 z₀ η + 4*D*scalarFold_shell P.R r 3 z₀ η) := by
    intro η hη hηκ
    let A := {z : E | ‖z - z₀‖ < r ∧ η < scalarFold_dist P.R z₀ z}
    have hA : MeasurableSet A := scalarFold_shell_set P.R r z₀ η
    have hAη := scalarFold_apart_meas P a η x
    let f (y : Coordinates) := if P.arc y = s ∧ P.place a y ∈ A then φ (P.place a y) else 0
    have hlow (z : E) (hz : z ∈ A) : η/2 ≤ ‖z - z₀‖ := by
      have h1 : 0 < ‖z‖ := by linarith [(hball z hz.1).1]
      have h2 : P.R ≤ √(‖z₀‖*‖z‖) := by
        apply le_sqrt_of_sq_le
        rw [sq]
        exact mul_le_mul (by linarith [hz₀R.1]) (by linarith [(hball z hz.1).1]) hR.le (norm_nonneg _)
      have h3 := hz.2
      unfold scalarFold_dist at h3
      rw [lt_div_iff₀ (hR.trans_le h2)] at h3
      have h4 : η*P.R ≤ P.R*‖z - z₀‖ := (mul_le_mul_of_nonneg_left h2 hη.le).trans h3.le
      have h5 : η ≤ ‖z - z₀‖ := by nlinarith
      linarith
    have hYb (z : E) (hz : z ∈ A) : yukawaG ‖z - z₀‖ ≤ 1/(4*π*(η/2)) := by
      unfold yukawaG
      exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith [norm_nonneg (z - z₀)])) (by positivity)
        (mul_le_mul_of_nonneg_left (hlow z hz) (by positivity))
    let W := 1/(4*π*(η/2))
    have hW : 0 ≤ W := by positivity
    have hfm : Measurable f := by
      refine Measurable.ite ((P.sf_copy_measurable s).inter ((P.place_measurable a) hA))
        (hφm.comp (P.place_measurable a)) measurable_const
    have hfi : Integrable f ν := by
      refine Integrable.of_bound hfm.aestronglyMeasurable (W^4 + 4*|D| * W^3) (ae_of_all _ fun y => ?_)
      simp only [f]
      split_ifs with h
      · have h1 := hYb _ h.2
        have h0 := CubicWindow.yukawa_nn (norm_nonneg (P.place a y - z₀))
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Real.norm_of_nonneg (pow_nonneg h0 4)]; exact pow_le_pow_left₀ h0 h1 4
        · rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg h0 3),Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0:ℝ) < 4)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 3) (by positivity)
      · rw [norm_zero]; positivity
    have hG : ∀ y ∈ apart P a η x, P.resolvent S (x,y)^4 = L y + f y := by
      intro y hy
      have hiff : (P.arc y = s ∧ ‖P.place a y - P.place a x‖ < r) ↔ (P.arc y = s ∧ P.place a y ∈ A) := by
        refine and_congr_right fun h => ⟨fun h' => ⟨h',?_⟩,fun h' => h'.1⟩
        have h1 : η < chord (P.lift a x) (P.lift a y) := hy
        rwa [scalarFold_chord P a (h.trans harc.symm)] at h1
      simp only [L,f,Charts.Physical.sf_fourLimit]
      by_cases h : P.arc y = s ∧ ‖P.place a y - P.place a x‖ < r
      · rw [ite_eq_left h,ite_eq_left (hiff.mp h)]
        have h1 : P.flatPair a x y = yukawaG ‖P.place a y - z₀‖ := by
          rw [Charts.Physical.flatPair,norm_sub_rev]
        rw [h1]
        simp only [φ]
        have h2 (g t : ℝ) : g = g - t^4 - 4*D*t^3 + (t^4 + 4*D*t^3) := by ring
        exact h2 _ _
      · rw [ite_eq_right h,ite_eq_right fun h' => h (hiff.mpr h'),add_zero]
        rfl
    have hfsub : (∫ y in apart P a η x, f y ∂ν) = ∫ y, f y ∂ν := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      simp only [f]
      refine ite_eq_right fun h => hy ?_
      change η < chord (P.lift a x) (P.lift a y)
      rw [scalarFold_chord P a (h.1.trans harc.symm)]
      exact h.2.2
    have hpush : (∫ y, f y ∂ν) = ∫ z in A, φ z := by
      refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
        (scalarFold_push P a s hA (fun z hz => hball z hz.1) hφm)
      by_cases h : P.arc y = s ∧ P.place a y ∈ A
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    have hint (k : ℕ) : IntegrableOn (fun z : E => yukawaG ‖z - z₀‖^k) A := by
      have hfin : volume A ≠ ⊤ := by
        refine ((measure_mono fun z hz => ?_).trans_lt (measure_ball_lt_top (x := z₀) (r := r))).ne
        rw [Metric.mem_ball,dist_eq_norm]; exact hz.1
      refine Measure.integrableOn_of_bounded hfin ((scalarFold_yukawa_meas.comp
        (measurable_id.sub_const z₀).norm).pow_const k).aestronglyMeasurable (M := W^k) ?_
      filter_upwards [ae_restrict_mem hA] with z hz
      have h0 := CubicWindow.yukawa_nn (norm_nonneg (z - z₀))
      rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
      exact pow_le_pow_left₀ h0 (hYb z hz) k
    unfold common4
    rw [setIntegral_congr_fun hAη hG,integral_add hLi.integrableOn hfi.integrableOn,hfsub,hpush]
    congr 1
    simp only [φ]
    rw [integral_add (hint 4) ((hint 3).const_mul _),integral_const_mul]
    rfl
  have h3 := scalarFold_shell3 P.hR hp hz₀ hr (by linarith)
  have h4 := scalarFold_shell4 P.hR hp hz₀ hr (by linarith)
  have hfin := (hI.add h4).add (h3.const_mul (4*D))
  have hval : (∫ y, L y ∂ν) + -CubicWindow.sf_outer4 r + 4*D*(-CubicWindow.outerCube r) =
      (∫ y, L y ∂ν) - CubicWindow.sf_outer4 r - 4*D*CubicWindow.outerCube r := by ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hκ)] with η hη hηκ
  rw [hsplit η hη hηκ]
  ring

end Ordered.Profile.Built
end
