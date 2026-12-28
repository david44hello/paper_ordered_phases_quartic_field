-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicPoint
public import Ordered.Proofs.LatitudeGeoZoneGrid

/-! The folded graph on the general zone of either copy is the exact cubic lattice. So its Green function differs from the lattice Green function by a bounded Lipschitz function near each point, and is bounded by the inverse distance. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {ρ : ℝ} (hρ : 20*ℓ ≤ ρ) (s : Bool)

/-- Labels of the zone, where the graph is the exact lattice. -/
def sf_labels (n : ℕ) (ρ : ℝ) : Set Site := {z | ‖lattice n z‖ ∈ P.zoneRadii ρ}

section one
variable {a} {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)

include hρ in
theorem sf_flat (hn : 4*mesh n ≤ ρ) :
    CubicWindow.Flat Y.G (mesh n) Y.site (fun i => Y.copy i = s) (P.sf_labels n ρ) := by
  have hh := mesh_pos n
  have hshell (z : Site) (hz : z ∈ P.sf_labels n ρ) (d : Cubic.Direction) :
      lattice n (Grid.step z d) ∈ P.shell := by
    refine P.zone_shell hℓ hρ (P.zone_near hn hz ?_)
    rw [cubic_step_norm]; linarith
  refine ⟨hh,fun z hz => ?_,fun z hz d => ?_,fun i j hi hj hs => ?_,fun i hi hz => ?_,fun i j hi hz => ?_⟩
  · have h1 : lattice n z ∈ P.shell := P.zone_shell hℓ hρ (P.zone_near hn hz (by
      rw [sub_self,norm_zero]; linarith))
    obtain ⟨i,h2,h3⟩ := (Y.member z s).mpr h1
    exact ⟨i,h3,h2⟩
  · obtain ⟨i,h2,h3⟩ := (Y.member _ s).mpr (hshell z hz d)
    exact ⟨i,h3,h2⟩
  · exact Y.inj (Prod.ext hs (hi.trans hj.symm))
  · exact Y.zone_weight hρ hn ⟨hi,hz⟩
  · rw [Y.zone_edge hρ hn ⟨hi,hz⟩]
    simp only [cubic_adj_step]
    congr

/-- A point of the smaller zone has room around it. -/
theorem sf_room {r ρ₁ : ℝ} (hr : ρ₁ + r ≤ ρ) (h0 : 0 ≤ r) {i : Y.I} (hi : Y.InnerOf ρ s i) :
    CubicWindow.Flat.Room (mesh n) Y.site (P.sf_labels n ρ₁) i r := by
  intro z hz
  have h1 : CubicWindow.gap (mesh n) (CubicWindow.Flat.center (mesh n) Y.site i) z =
      ‖lattice n z - lattice n (Y.site i)‖^2 :=
    CubicWindow.gap_norm (mesh n) (lattice n (Y.site i)) z
  rw [h1] at hz
  have h2 := lt_of_pow_lt_pow_left₀ 2 h0 hz
  have h3 := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h2.le)
  exact ⟨by linarith [hi.2.1],by linarith [hi.2.2]⟩

/-- The inverse distance on copy s. -/
def sf_inv (a : Motion.Axes v) (x y : Coordinates) : ℝ :=
  if P.arc y = s then ‖P.place a y - P.place a x‖⁻¹ else 0

theorem sf_inv_nn (x y : Coordinates) : 0 ≤ P.sf_inv s a x y := by
  unfold sf_inv; split_ifs <;> positivity

theorem sf_E_inv (x y : Coordinates) (hy : P.arc y = s) (hne : P.place a y ≠ P.place a x) :
    CubicWindow.E (mesh n) (P.cubic_shift Y x y) ≤ 174960 * P.sf_inv s a x y := by
  have h1 := P.cubic_shift_bound Y x y
  have h2 : 0 < ‖P.place a y - P.place a x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [sf_inv,ite_eq_left hy,← div_eq_mul_inv,le_div_iff₀ h2]
  exact h1

theorem sf_near_iff {r : ℝ} (hr : 0 ≤ r) (x y : Coordinates) :
    CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) r (Y.vertex y) ↔
      P.arc y = s ∧ ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < r := by
  unfold CubicWindow.Flat.Near
  rw [P.cubic_shift_gap]
  refine and_congr (iff_of_eq (congrArg (· = s) (Y.side y))) ?_
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) hr (by norm_num)

variable {A₀ r ρ₁ : ℝ} (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀)
  (hρ₁ : 20*ℓ ≤ ρ₁) (hr : 0 < r) (hroom : ρ₁ + 2*r ≤ ρ) (hn : 4*mesh n ≤ ρ₁) (hh : 4*mesh n ≤ r)
include hY hρ₁ hr hroom hn hh

/-- Difference to the lattice Green function in the comparison ball. -/
theorem sf_compare {x y : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x)) (hy : P.arc y = s)
    (hd : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < r) :
    |Y.valid.C (Y.vertex x) (Y.vertex y) - CubicWindow.E (mesh n) (P.cubic_shift Y x y)| ≤
      CubicWindow.Flat.compareConst A₀ r := by
  have X := P.sf_flat hℓ hT hρ₁ s Y hn
  have hon : Y.copy (Y.vertex y) = s := (Y.side y).trans hy
  have h1 := X.compare hY Y.valid hx.1 hr (by linarith)
    (P.sf_room hℓ hT s Y hroom (by linarith) hx) (Y.site (Y.vertex y)) (by
      rw [P.cubic_shift_gap]
      exact pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num))
  rwa [CubicWindow.Flat.error,X.lift_at _ hon] at h1

theorem sf_outside {x y : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x))
    (hd : ¬(P.arc y = s ∧ ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < r)) :
    Y.valid.C (Y.vertex x) (Y.vertex y) ≤ CubicWindow.Flat.compareConst A₀ r := by
  have X := P.sf_flat hℓ hT hρ₁ s Y hn
  exact X.outside hY Y.valid hx.1 hr (by linarith) (P.sf_room hℓ hT s Y hroom (by linarith) hx) _
    fun h => hd ((P.sf_near_iff hℓ hT s Y hr.le x y).mp h)

/-- The Green function at a point of the zone is bounded by the inverse distance. -/
theorem sf_green {x y : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x))
    (hne : P.arc y = s → P.place a y ≠ P.place a x) :
    Y.valid.C (Y.vertex x) (Y.vertex y) ≤
      (174960 + CubicWindow.Flat.compareConst A₀ r) * (1 + P.sf_inv s a x y) := by
  have hM : 0 ≤ CubicWindow.Flat.compareConst A₀ r := CubicWindow.Flat.compare_nn hY hr
  have hi := P.sf_inv_nn (a := a) s x y
  by_cases hd : P.arc y = s ∧ ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < r
  · have h1 := (abs_le.mp (P.sf_compare hℓ hT s Y hY hρ₁ hr hroom hn hh hx hd.1 hd.2)).2
    have h2 := P.sf_E_inv hℓ hT s Y x y hd.1 (hne hd.1)
    nlinarith [mul_nonneg hM hi]
  · have h1 := P.sf_outside hℓ hT s Y hY hρ₁ hr hroom hn hh hx hd
    nlinarith [mul_nonneg hM hi]

/-- The diagonal difference is bounded, and the difference is Lipschitz near the diagonal. -/
theorem sf_delta {x : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x)) :
    |Y.delta x| ≤ CubicWindow.Flat.compareConst A₀ r := by
  have X := P.sf_flat hℓ hT hρ₁ s Y hn
  have h1 := X.compare hY Y.valid hx.1 hr (by linarith)
    (P.sf_room hℓ hT s Y hroom (by linarith) hx) (Y.site (Y.vertex x)) (by
      rw [CubicWindow.Flat.gap_self]; positivity)
  rwa [X.diagonal_error Y.valid hx.1,← P.cubic_delta_eq Y x] at h1

theorem sf_regular {x y : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x)) (hy : P.arc y = s)
    (hd : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < r/4) :
    |Y.valid.C (Y.vertex x) (Y.vertex y) - CubicWindow.E (mesh n) (P.cubic_shift Y x y) - Y.delta x| ≤
      96*CubicWindow.Flat.compareConst A₀ r/r*(‖P.place a y - P.place a x‖ + 4*mesh n) := by
  have hm := mesh_pos n
  have X := P.sf_flat hℓ hT hρ₁ s Y hn
  have hon : Y.copy (Y.vertex y) = s := (Y.side y).trans hy
  have h1 : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ ≤ ‖P.place a y - P.place a x‖ + 4*mesh n := by
    have := norm_sub_norm_le (CubicWindow.pt (mesh n) (P.cubic_shift Y x y)) (P.place a y - P.place a x)
    linarith [P.cubic_shift_near Y x y]
  have h2 := X.regular hY Y.valid hx.1 hr (by linarith) (P.sf_room hℓ hT s Y hroom (by linarith) hx)
    (Y.site (Y.vertex x)) (Y.site (Y.vertex y)) (by rw [CubicWindow.Flat.gap_self]; positivity) (by
      rw [P.cubic_shift_gap]
      exact pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num))
  rw [X.diagonal_error Y.valid hx.1,CubicWindow.Flat.error,X.lift_at _ hon,← P.cubic_delta_eq Y x] at h2
  refine h2.trans ?_
  have h3 : ∑ j, |mesh n * Y.site (Y.vertex y) j - mesh n * Y.site (Y.vertex x) j| ≤
      3*(‖P.place a y - P.place a x‖ + 4*mesh n) := by
    have hk (j : Fin 3) : |mesh n * Y.site (Y.vertex y) j - mesh n * Y.site (Y.vertex x) j| ≤
        ‖P.place a y - P.place a x‖ + 4*mesh n := by
      refine le_trans (le_of_eq ?_) ((cubic_coord_norm (CubicWindow.pt (mesh n) (P.cubic_shift Y x y)) j).trans h1)
      congr 1
      change _ = mesh n * ((Y.site (Y.vertex y) j - Y.site (Y.vertex x) j : ℤ) : ℝ)
      push_cast
      ring
    refine (Finset.sum_le_sum fun j _ => hk j).trans_eq ?_
    simp
    ring
  have h4 : 0 ≤ 32*CubicWindow.Flat.compareConst A₀ r/r := by
    have := CubicWindow.Flat.compare_nn hY hr
    positivity
  calc
    _ ≤ 32*CubicWindow.Flat.compareConst A₀ r/r*(3*(‖P.place a y - P.place a x‖ + 4*mesh n)) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

end one

section measure

theorem sf_place_shell (x : Coordinates) : P.place a x ∈ P.shell := by
  have hR := P.radius_pos
  have hc : P.clock x ∈ Ico 0 P.period := AxisCells.rep_mem P.period_pos _
  have h0 : 0 ≤ min (P.clock x) (P.period - P.clock x) := le_min hc.1 (by linarith [hc.2])
  have h1 : min (P.clock x) (P.period - P.clock x) ≤ P.R * log 5 := by
    have h2 : P.period = 2*(P.R * log 5) := rfl
    rcases le_total (P.clock x) (P.R * log 5) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h3 : 1 ≤ P.profile (P.clock x) := one_le_exp (div_nonneg h0 hR.le)
  have h4 : P.profile (P.clock x) ≤ 5 := by
    rw [← exp_log (show (0:ℝ) < 5 by norm_num)]
    exact exp_le_exp.mpr ((div_le_iff₀ hR).mpr (by linarith))
  change ‖P.place a x‖ ∈ Icc _ _
  rw [place_norm]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Functions on copy s that are integrable on the shell are integrable in the metric volume. -/
theorem sf_copy_measurable : MeasurableSet {x : Coordinates | P.arc x = s} := P.cubic_arc_measurable s

theorem sf_conformal_bound (F : Factor P) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ P.shell, P.conformal F s z^3 ≤ B := by
  have hR := P.radius_pos
  have h1 : IsCompact (Icc P.R (5*P.R)) := isCompact_Icc
  have hf : Continuous F.f := F.continuous.pow 2
  have h2 : ContinuousOn (fun t : ℝ => F.f (P.heightTime s t) * P.R/t) (Icc P.R (5*P.R)) := by
    have h3 : ContinuousOn (P.heightTime s) (Icc P.R (5*P.R)) := by
      have hl : ContinuousOn (fun t : ℝ => log (t/P.R)) (Icc P.R (5*P.R)) :=
        (continuous_id.div_const _).continuousOn.log fun t ht =>
          (div_pos (hR.trans_le ht.1) hR).ne'
      unfold heightTime
      cases s
      · exact ((continuousOn_const (c := P.R)).mul hl).congr fun t _ => by simp
      · exact ((continuousOn_const (c := P.period)).sub ((continuousOn_const (c := P.R)).mul hl)).congr
          fun t _ => by simp
    exact ((hf.comp_continuousOn h3).mul continuousOn_const).div continuousOn_id
      fun t ht => (hR.trans_le ht.1).ne'
  obtain ⟨B,hB⟩ := h1.exists_bound_of_continuousOn h2
  refine ⟨|B|^3,by positivity,fun z hz => ?_⟩
  have h4 := hB ‖z‖ hz
  have h5 : 0 < P.conformal F s z := P.cubic_conformal_pos F s (hR.trans_le hz.1)
  exact pow_le_pow_left₀ h5.le ((le_abs_self _).trans (h4.trans (le_abs_self B))) 3

/-- The push of copy s, for functions. -/
theorem sf_push_lintegral (F : Factor P) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in {y | P.arc y = s}, g (P.place a y) ∂P.coordMeasure F =
      ∫⁻ z in P.shell, ENNReal.ofReal (P.conformal F s z^3) * g z := by
  rw [← lintegral_map hg (P.place_measurable a),P.push a F s,
    lintegral_withDensity_eq_lintegral_mul _
      ((P.cubic_conformal_measurable F s).pow_const 3).ennreal_ofReal hg]
  rfl

theorem sf_null (F : Factor P) {N : Set E} (h0 : volume N = 0) :
    ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → P.place a y ∉ N := by
  refine (ae_restrict_iff' (P.sf_copy_measurable s)).mp ?_
  have h1 : ∀ᵐ z ∂((P.coordMeasure F).restrict {x | P.arc x = s}).map (P.place a), z ∉ N := by
    rw [P.push a F s]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h0)
  exact ae_of_ae_map (P.place_measurable a).aemeasurable h1

end measure

end Ordered.Charts.Physical
end
