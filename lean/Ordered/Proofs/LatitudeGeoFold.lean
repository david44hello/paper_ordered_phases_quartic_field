-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoFoldWindow
public import Ordered.Proofs.LatitudeGeoFoldFrame
public import Ordered.Proofs.LatitudeGeoFoldAverage

/-! The folded cubic mesh and the sampling facts used at the window. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem exists_folded : ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ n in atTop, Nonempty (P.Folded a (P.smoothFactor ℓ hℓ hT) n C) :=
  ⟨10^6,by norm_num,Eventually.of_forall fun n => ⟨P.foldedGraph a hℓ hT n⟩⟩

/-- The window lies in the region where the metric is flat. -/
theorem exists_grid : ∀ᶠ n in atTop, ∃ D : Finset Site, Bulk.Window n P.R D ∧
    ∀ (C : ℝ) (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C),
      (∀ i, Y.Inner i → Y.G.w i = mesh n ^ 3 ∧ Y.quartic i = P.lam) ∧
      ∃ t : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix),
        ∀ z ∈ D, Y.site (t.node z) = z ∧ Y.copy (t.node z) = false := by
  filter_upwards [Bulk.mesh_small] with n hn
  obtain ⟨D,hD⟩ := Bulk.exists_window n P.R
  exact ⟨D,hD,fun C Y => ⟨fun i hi => ⟨Y.inner_weight hn hi,Y.inner_quartic hn hi⟩,
    Y.grid hn hD,fun z hz =>
      Y.node_spec (Folded.window_shell hn hD (Finset.mem_union_left _ hz))⟩⟩

theorem fold_mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)

variable {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
  (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
include hn

/-- The labels converge to the Euclidean point. -/
theorem radius_limit (x : Coordinates) :
    Tendsto (fun i => ‖lattice (n i) ((Y i).site ((Y i).vertex x))‖) atTop (𝓝 ‖P.place a x‖) := by
  have hz := ((fold_mesh_zero.comp hn).const_mul 2)
  rw [mul_zero] at hz
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hz)
  rw [norm_sub_rev]
  exact (abs_norm_sub_norm_le _ _).trans ((Y i).near x)

theorem quartic_limit (x : Coordinates) :
    Tendsto (fun i => (Y i).quartic ((Y i).vertex x)) atTop
      (𝓝 (P.k (P.profile (P.clock x)) ((P.smoothFactor ℓ hℓ hT).f (P.clock x)))) := by
  let F := P.smoothFactor ℓ hℓ hT
  have hr := P.radius_pos
  have hp : 0 < P.R*P.profile (P.clock x) := mul_pos hr (exp_pos _)
  have ht : Tendsto (fun i => (Y i).time ((Y i).vertex x)) atTop (𝓝 (P.clock x)) := by
    have hc : ContinuousAt (P.heightTime (P.arc x)) (P.R*P.profile (P.clock x)) := by
      have hl : ContinuousAt (fun r => P.R*log (r/P.R)) (P.R*P.profile (P.clock x)) :=
        continuousAt_const.mul ((continuousAt_id.div_const _).log (div_pos hp hr).ne')
      unfold heightTime
      cases P.arc x
      · simpa using hl
      · have h' : ContinuousAt (fun r => P.period - P.R*log (r/P.R)) (P.R*P.profile (P.clock x)) :=
          continuousAt_const.sub hl
        simpa using h'
    have h := hc.tendsto.comp ((P.place_norm a x) ▸ P.radius_limit a hℓ hT hn Y x)
    rw [P.fold_height_clock] at h
    refine h.congr fun i => ?_
    rw [Folded.time,Folded.vertex,(Y i).side]
    rfl
  have hf : Continuous F.f := F.continuous.pow 2
  have hq : Continuous P.profile := by unfold profile; fun_prop
  exact ((hq.tendsto _).comp ht |>.const_mul P.lam).div ((hf.tendsto _).comp ht)
    (F.positive _).ne'

theorem window_limit : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
    ∀ᶠ i in atTop, x ∈ (Y i).window ↔ x ∈ P.zoneSet := by
  have hr := P.radius_pos
  have hs (r : ℝ) (h : 0 < r) : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      ‖P.place a x‖ ≠ r := by
    refine P.fold_push_ae a _ (q := fun z => ‖z‖ ≠ r) ?_
    refine measure_mono_null (fun z hz => ?_) (Measure.addHaar_sphere volume (0:E) r)
    exact mem_sphere_zero_iff_norm.mpr (not_not.mp hz)
  filter_upwards [hs (8/5*P.R) (by positivity),hs (4*P.R) (by positivity)] with x h1 h2
  have hl := P.radius_limit a hℓ hT hn Y x
  have hz : x ∈ P.zoneSet ↔ P.arc x = false ∧ ‖P.place a x‖ ∈ Ioo (8/5*P.R) (4*P.R) := by
    have he : P.profile (P.clock x) ∈ Ioo (8/5:ℝ) 4 ↔
        ‖P.place a x‖ ∈ Ioo (8/5*P.R) (4*P.R) := by
      rw [P.place_norm,mem_Ioo,mem_Ioo,mul_comm P.R,mul_lt_mul_iff_left₀ hr,
        mul_lt_mul_iff_left₀ hr]
    have ha : P.arc x = false ↔ P.clock x ≤ P.period/2 := by simp [arc]
    rw [← he,ha]
    constructor
    · exact fun h => ⟨h.2.le,h.1⟩
    · rintro ⟨h,hp⟩
      refine ⟨hp,h.lt_of_ne fun e => ?_⟩
      have h5 : P.profile (P.clock x) = 5 := by
        have hp' : P.period/2 = P.R*log 5 := by unfold period; ring
        rw [profile,e,min_eq_left (by linarith),hp',mul_div_cancel_left₀ _ hr.ne',
          exp_log (by norm_num)]
      linarith [hp.2]
  have hw (i : ℕ) : x ∈ (Y i).window ↔ P.arc x = false ∧
      ‖lattice (n i) ((Y i).site ((Y i).vertex x))‖ ∈ Ioo (8/5*P.R) (4*P.R) := by
    change (Y i).copy ((Y i).cells.site x) = false ∧ _ ↔ _
    rw [(Y i).side]
  by_cases h : ‖P.place a x‖ ∈ Ioo (8/5*P.R) (4*P.R)
  · filter_upwards [hl.eventually (isOpen_Ioo.mem_nhds h)] with i hi
    rw [hw,hz]
    exact and_congr_right fun _ => ⟨fun _ => h,fun _ => hi⟩
  · have h' : ‖P.place a x‖ ∈ (Icc (8/5*P.R) (4*P.R))ᶜ :=
      fun e => h ⟨e.1.lt_of_ne h1.symm,e.2.lt_of_ne h2⟩
    filter_upwards [hl.eventually (isClosed_Icc.isOpen_compl.mem_nhds h')] with i hi
    rw [hw,hz]
    exact and_congr_right fun _ => ⟨fun e => (hi (Ioo_subset_Icc_self e)).elim,fun e => (h e).elim⟩

theorem average_limit {g : Coordinates → ℝ} (hg : Measurable g) (M : ℝ) (hb : ∀ x, |g x| ≤ M) :
    Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT))
      (fun i x => (Y i).cells.avg g ((Y i).vertex x)) g := by
  let F := P.smoothFactor ℓ hℓ hT
  have hi : Integrable g (P.coordMeasure F) :=
    Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hb)
  obtain ⟨φ,hφ,he⟩ := Cells.factor (P.seen_measurable a) P.openBox_measurable (P.seen_inj a)
    (P.openBox_ae F) hg
  refine Cells.avg_along (fun i => (Y i).cells) (fun i => (Y i).valid) (P.seen_measurable a)
    ?_ hi hφ he
  intro r hr
  have hz := ((fold_mesh_zero.comp hn).const_mul 4)
  rw [mul_zero] at hz
  filter_upwards [hz.eventually (gt_mem_nhds hr)] with i hm x y hxy
  have hb : P.arc x = P.arc y := by rw [← (Y i).side x,hxy,(Y i).side y]
  have h1 := (Y i).near x
  have h2 := (Y i).near y
  rw [hxy] at h1
  change 4*mesh (n i) < r at hm
  have hd : dist (P.place a x) (P.place a y) < r := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub (P.place a x)
      (lattice (n i) ((Y i).site ((Y i).cells.site y))) (P.place a y)
    rw [norm_sub_rev (lattice (n i) ((Y i).site ((Y i).cells.site y)))] at h3
    rw [dist_eq_norm]
    linarith
  rw [Prod.dist_eq,seen,seen,hb,dist_self]
  exact max_lt hd hr

end Ordered.Charts.Physical
end
