-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicPush

/-! Limits at fixed pairs of points, along sequences on which the graph Green functions converge almost everywhere. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

theorem cubic_limit_of_approx {d : ℕ → ℝ} (h : ∀ ε > 0, ∃ l, ∀ᶠ i in atTop, |d i - l| ≤ ε) :
    ∃ L, Tendsto d atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨l,hl⟩ := h (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  refine ⟨N,fun m hm k hk => ?_⟩
  have h1 := abs_sub_le (d m) l (d k)
  have h2 := hN k hk
  rw [abs_sub_comm] at h2
  rw [Real.dist_eq]
  linarith [hN m hm]

theorem cubic_coord_norm (w : E) (k : Fin 3) : |w k| ≤ ‖w‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg w)
  rw [CubicWindow.norm_sum]
  exact Finset.single_le_sum (f := fun j => w j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

variable (P : Physical) {v : E} (a : Motion.Axes v) {F : Factor P} {s : Bool} {W : Set ℝ} (B : P.CubicBand F s W)

section one
variable {a} {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)

/-- Displacement of the labels of two points. -/
def cubic_shift (x y : Coordinates) : Site := Y.site (Y.vertex y) - Y.site (Y.vertex x)

theorem cubic_shift_near (x y : Coordinates) :
    ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y) - (P.place a y - P.place a x)‖ ≤ 4*mesh n := by
  have h1 := Y.near x
  have h2 := Y.near y
  have h3 : CubicWindow.pt (mesh n) (P.cubic_shift Y x y) - (P.place a y - P.place a x) =
      (P.place a x - lattice n (Y.site (Y.cells.site x))) - (P.place a y - lattice n (Y.site (Y.cells.site y))) := by
    ext k
    change mesh n * ((Y.site (Y.cells.site y) k - Y.site (Y.cells.site x) k : ℤ) : ℝ) - (P.place a y k - P.place a x k) =
      (P.place a x k - mesh n * Y.site (Y.cells.site x) k) - (P.place a y k - mesh n * Y.site (Y.cells.site y) k)
    push_cast
    ring
  rw [h3]
  exact (norm_sub_le _ _).trans (by linarith)

theorem cubic_shift_gap (x y : Coordinates) :
    CubicWindow.gap (mesh n) (CubicWindow.Flat.center (mesh n) Y.site (Y.vertex x)) (Y.site (Y.vertex y)) =
      ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖^2 := by
  rw [← CubicWindow.gap_origin]
  apply Finset.sum_congr rfl
  intro k _
  simp [CubicWindow.Flat.center,cubic_shift]
  ring

theorem cubic_shift_bound (x y : Coordinates) :
    CubicWindow.E (mesh n) (P.cubic_shift Y x y) * ‖P.place a y - P.place a x‖ ≤ 174960 := by
  have := CubicWindow.E_near (mesh_pos n) (by norm_num : (0:ℝ) ≤ 4) (P.cubic_shift Y x y)
    (P.place a y - P.place a x) fun k => (cubic_coord_norm _ k).trans (P.cubic_shift_near Y x y)
  linarith

theorem cubic_delta_eq (x : Coordinates) : Y.delta x =
    Y.valid.C (Y.vertex x) (Y.vertex x) - CubicWindow.E (mesh n) 0 := by
  rw [Folded.delta,CubicWindow.green_eq]

/-- Lipschitz constant of the regular part. -/
def cubic_slope (A₀ : ℝ) : ℝ := 3*(32*P.cubic_windowConst B A₀/B.r)

variable {A₀ : ℝ} (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀)
include hY

omit hY in
theorem cubic_slope_nn (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀) : 0 ≤ P.cubic_slope B A₀ := by
  have h1 : 0 ≤ P.cubic_windowConst B A₀ := CubicWindow.Flat.compare_nn hY B.pos
  have h2 := B.pos
  unfold cubic_slope
  positivity

theorem cubic_regular_near (hs : 32*mesh n ≤ B.r) {x : Coordinates} (hx : Y.CubicInner s W (Y.vertex x))
    {y : Coordinates} (hy : P.arc y = s) (hd : ‖P.place a y - P.place a x‖ < B.r/8) :
    |Y.valid.C (Y.vertex x) (Y.vertex y) - CubicWindow.E (mesh n) (P.cubic_shift Y x y) - Y.delta x| ≤
      P.cubic_slope B A₀*(‖P.place a y - P.place a x‖ + 4*mesh n) := by
  have hr := P.radius_pos
  have hρ := B.pos
  have hm := mesh_pos n
  have X := P.cubic_folded_flat B Y hs
  have hroom := P.cubic_inner_room B Y hx
  have hcopy : Y.copy (Y.vertex y) = s := (Y.side y).trans hy
  have h1 : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ ≤ ‖P.place a y - P.place a x‖ + 4*mesh n := by
    have := norm_sub_norm_le (CubicWindow.pt (mesh n) (P.cubic_shift Y x y)) (P.place a y - P.place a x)
    linarith [P.cubic_shift_near Y x y]
  have h2 := X.regular hY Y.valid hx.1 (ρ := B.r) hρ (by linarith) hroom
    (Y.site (Y.vertex x)) (Y.site (Y.vertex y))
    (by rw [CubicWindow.Flat.gap_self]; positivity)
    (by
      rw [P.cubic_shift_gap]
      apply pow_lt_pow_left₀ _ (norm_nonneg _) (by norm_num)
      linarith)
  rw [X.diagonal_error Y.valid hx.1,CubicWindow.Flat.error,X.lift_at _ hcopy,← P.cubic_delta_eq Y x] at h2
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
  have h4 : 0 ≤ 32*P.cubic_windowConst B A₀/B.r := by
    have : 0 ≤ P.cubic_windowConst B A₀ := CubicWindow.Flat.compare_nn hY hρ
    positivity
  calc
    _ ≤ 32*P.cubic_windowConst B A₀/B.r*(3*(‖P.place a y - P.place a x‖ + 4*mesh n)) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by unfold cubic_slope; ring

end one

section many
variable {a} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {C A₀ : ℝ}
    (Y : ∀ i, P.Folded a F (n i) C)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)

include hn

omit hY in
theorem cubic_spacing_limit : Tendsto (fun i => mesh (n i)) atTop (𝓝 0) := cubic_mesh_limit.comp hn

theorem cubic_spacing_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, mesh (n i) ≤ ε :=
  ((cubic_spacing_limit hn).eventually (gt_mem_nhds hε)).mono fun _ h => h.le

theorem cubic_shift_limit (x y : Coordinates) (hxy : P.place a y ≠ P.place a x) :
    Tendsto (fun i => CubicWindow.E (mesh (n i)) (P.cubic_shift (Y i) x y)) atTop (𝓝 (P.flatPair a x y)) := by
  have h1 : flatPair P a x y = Curvature.yukawaG ‖P.place a y - P.place a x‖ := by
    rw [flatPair,norm_sub_rev]
  rw [h1]
  refine CubicWindow.E_limit (cubic_spacing_limit hn) (fun i => mesh_pos _) (x := fun k => (P.place a y - P.place a x) k)
    (fun k => ?_) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (CubicWindow.norm_sum _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun i => (cubic_coord_norm (CubicWindow.pt (mesh (n i)) (P.cubic_shift (Y i) x y) - (P.place a y - P.place a x)) k).trans
      (P.cubic_shift_near (Y i) x y)) ?_
  simpa using (cubic_spacing_limit hn).const_mul 4

variable (S : P.HeatFamily F)
include hY

/-- The regular value at a point, and the Lipschitz bound that determines it. -/
def CubicRegularAt (a : Motion.Axes v) (A₀ : ℝ) (x : Coordinates) (L : ℝ) : Prop :=
  ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → ‖P.place a y - P.place a x‖ < B.r/8 →
    |P.resolvent S (x,y) - P.flatPair a x y - L| ≤ P.cubic_slope B A₀*‖P.place a y - P.place a x‖

theorem cubic_regular_limit {x : Coordinates} (hx : x ∈ P.cubic_set s W) (hin : ∀ᶠ i in atTop, (Y i).CubicInner s W ((Y i).vertex x))
    (hC : ∀ᵐ y ∂P.coordMeasure F,
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y)) atTop (𝓝 (P.resolvent S (x,y)))) :
    ∃ L, Tendsto (fun i => (Y i).delta x) atTop (𝓝 L) ∧ P.CubicRegularAt B S a A₀ x L := by
  have hr := P.radius_pos
  have hρ := B.pos
  have hK := P.cubic_slope_nn B (Y 0) (hY 0)
  have hball {r : ℝ} (h : r ≤ B.r/8) : Metric.ball (P.place a x) r ⊆ P.cubic_region B := by
    exact P.cubic_zone_ball a B hx (by linarith)
  have hne : ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → P.place a y ∉ ({P.place a x} : Set E) :=
    P.cubic_null_push a B (measurableSet_singleton _)
      (singleton_subset_iff.mpr (hball le_rfl (Metric.mem_ball_self (by positivity)))) (measure_singleton _)
  have hev : ∀ᶠ i in atTop, 32*mesh (n i) ≤ B.r := by
    filter_upwards [cubic_spacing_small hn (by positivity : 0 < B.r/32)] with i h1
    linarith
  have hb (y : Coordinates) (hy : P.arc y = s) (hd : ‖P.place a y - P.place a x‖ < B.r/8) :
      ∀ᶠ i in atTop, |(Y i).valid.C ((Y i).vertex x) ((Y i).vertex y) -
        CubicWindow.E (mesh (n i)) (P.cubic_shift (Y i) x y) - (Y i).delta x| ≤
        P.cubic_slope B A₀*(‖P.place a y - P.place a x‖ + 4*mesh (n i)) := by
    filter_upwards [hev,hin] with i h1 h2
    exact P.cubic_regular_near B (Y i) (hY i) h1 h2 hy hd
  have hw (y : Coordinates) (h1 : Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y)) atTop
      (𝓝 (P.resolvent S (x,y)))) (h2 : P.place a y ≠ P.place a x) :
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y) -
        CubicWindow.E (mesh (n i)) (P.cubic_shift (Y i) x y)) atTop (𝓝 (P.resolvent S (x,y) - P.flatPair a x y)) :=
    h1.sub (P.cubic_shift_limit hn Y x y h2)
  have hex : ∃ L, Tendsto (fun i => (Y i).delta x) atTop (𝓝 L) := by
    apply cubic_limit_of_approx
    intro ε hε
    let r := min (B.r/8) (ε/(4*(P.cubic_slope B A₀+1)))
    have hrp : 0 < r := lt_min (by positivity) (by positivity)
    obtain ⟨y,⟨h1,h2⟩,h3,h4⟩ := P.cubic_exists_push a B Metric.isOpen_ball.measurableSet (hball (min_le_left _ _))
      (Metric.measure_ball_pos volume (P.place a x) hrp).ne' (hC.and hne)
    rw [Metric.mem_ball,dist_eq_norm] at h4
    refine ⟨P.resolvent S (x,y) - P.flatPair a x y,?_⟩
    have h5 := (tendsto_iff_norm_sub_tendsto_zero.mp (hw y h1 (h2 h3))).eventually
      (gt_mem_nhds (by positivity : 0 < ε/4))
    filter_upwards [h5,hb y h3 (h4.trans_le (min_le_left _ _)),
      cubic_spacing_small hn (by positivity : 0 < ε/(16*(P.cubic_slope B A₀+1)))] with i h6 h7 h8
    rw [Real.norm_eq_abs] at h6
    have h9 : P.cubic_slope B A₀*(‖P.place a y - P.place a x‖ + 4*mesh (n i)) ≤ ε/2 := by
      have e1 : ‖P.place a y - P.place a x‖ ≤ ε/(4*(P.cubic_slope B A₀+1)) := h4.le.trans (min_le_right _ _)
      have e2 : ‖P.place a y - P.place a x‖ + 4*mesh (n i) ≤ ε/(2*(P.cubic_slope B A₀+1)) := by
        have : ε/(2*(P.cubic_slope B A₀+1)) = ε/(4*(P.cubic_slope B A₀+1)) + 4*(ε/(16*(P.cubic_slope B A₀+1))) := by
          field_simp
          norm_num
        linarith
      calc
        _ ≤ (P.cubic_slope B A₀+1)*(ε/(2*(P.cubic_slope B A₀+1))) :=
          mul_le_mul (by linarith) e2 (by have := mesh_pos (n i); positivity) (by positivity)
        _ = _ := by field_simp
    have h10 := abs_sub_le ((Y i).delta x) ((Y i).valid.C ((Y i).vertex x) ((Y i).vertex y) -
        CubicWindow.E (mesh (n i)) (P.cubic_shift (Y i) x y)) (P.resolvent S (x,y) - P.flatPair a x y)
    rw [abs_sub_comm] at h7
    linarith
  obtain ⟨L,hL⟩ := hex
  refine ⟨L,hL,?_⟩
  filter_upwards [hC,hne] with y h1 h2 h3 h4
  have h5 := ((hw y h1 (h2 h3)).sub hL).abs
  have h6 : Tendsto (fun i => P.cubic_slope B A₀*(‖P.place a y - P.place a x‖ + 4*mesh (n i))) atTop
      (𝓝 (P.cubic_slope B A₀*(‖P.place a y - P.place a x‖ + 4*0))) :=
    (((cubic_spacing_limit hn).const_mul 4).const_add _).const_mul _
  rw [mul_zero,add_zero] at h6
  exact le_of_tendsto_of_tendsto h5 h6 (hb y h3 h4)

omit hn hY in
theorem cubic_regular_unique (hK : 0 ≤ P.cubic_slope B A₀) {x : Coordinates} (hx : x ∈ P.cubic_set s W) {L M : ℝ}
    (hL : P.CubicRegularAt B S a A₀ x L) (hM : P.CubicRegularAt B S a A₀ x M) : L = M := by
  have hr := P.radius_pos
  have hρ := B.pos
  by_contra hne
  have hd : 0 < |L-M| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let r := min (B.r/8) (|L-M|/(4*(P.cubic_slope B A₀+1)))
  have hrp : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨y,⟨h1,h2⟩,h3,h4⟩ := P.cubic_exists_push a B Metric.isOpen_ball.measurableSet
    (P.cubic_zone_ball a B hx ((min_le_left _ _).trans (by linarith))) (Metric.measure_ball_pos volume (P.place a x) hrp).ne' (hL.and hM)
  rw [Metric.mem_ball,dist_eq_norm] at h4
  have h5 := h1 h3 (h4.trans_le (min_le_left _ _))
  have h6 := h2 h3 (h4.trans_le (min_le_left _ _))
  have h7 : P.cubic_slope B A₀*‖P.place a y - P.place a x‖ ≤ |L-M|/4 := by
    calc
      _ ≤ (P.cubic_slope B A₀+1)*(|L-M|/(4*(P.cubic_slope B A₀+1))) :=
        mul_le_mul (by linarith) (h4.le.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h8 := abs_sub_le L (P.resolvent S (x,y) - P.flatPair a x y) M
  rw [abs_sub_comm] at h5
  linarith

end many
end Ordered.Charts.Physical
end
