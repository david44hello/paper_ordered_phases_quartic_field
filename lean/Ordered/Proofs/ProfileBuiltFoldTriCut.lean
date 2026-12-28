-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldChord
public import Ordered.Proofs.CylinderTriangleChart

/-! The triangle row. The flat triangle integral with all edges longer than pη and the one with all chords longer than η differ, in a small box, by an integral which vanishes with η. The proof is dominated convergence after scaling by pη. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Singular Collars Pressure QuarticField FiniteParts FiniteParts.Flux

/-- The flat triangle outside the box of radius r. -/
def foldTri_outer (r : ℝ) : ℝ :=
  ∫ p in {p : E × E | ¬(‖p.1‖ < r ∧ ‖p.2‖ < r)}, euclideanTriangleIntegrand p

/-- Pairs in the box around z₀ with all three chords longer than η. -/
def foldTri_set (R r : ℝ) (z₀ : E) (η : ℝ) : Set (E × E) :=
  {q | (‖q.1 - z₀‖ < r ∧ ‖q.2 - z₀‖ < r) ∧ η < scalarFold_dist R z₀ q.1 ∧ η < scalarFold_dist R z₀ q.2 ∧
    η < scalarFold_dist R q.1 q.2}

def foldTri_shell (R r : ℝ) (z₀ : E) (η : ℝ) : ℝ :=
  ∫ q in foldTri_set R r z₀ η, euclideanTriangleIntegrand (q.1 - z₀,q.2 - z₀)

theorem foldTri_dist_meas (R : ℝ) : Measurable fun q : E × E => scalarFold_dist R q.1 q.2 := by
  unfold scalarFold_dist; fun_prop

theorem foldTri_set_meas (R r : ℝ) (z₀ : E) (η : ℝ) : MeasurableSet (foldTri_set R r z₀ η) := by
  have h1 : Measurable fun q : E × E => scalarFold_dist R z₀ q.1 := by
    unfold scalarFold_dist; fun_prop
  have h2 : Measurable fun q : E × E => scalarFold_dist R z₀ q.2 := by
    unfold scalarFold_dist; fun_prop
  have a1 : MeasurableSet {q : E × E | ‖q.1 - z₀‖ < r} := measurableSet_lt (by fun_prop) measurable_const
  have a2 : MeasurableSet {q : E × E | ‖q.2 - z₀‖ < r} := measurableSet_lt (by fun_prop) measurable_const
  have a3 : MeasurableSet {q : E × E | η < scalarFold_dist R z₀ q.1} := measurableSet_lt measurable_const h1
  have a4 : MeasurableSet {q : E × E | η < scalarFold_dist R z₀ q.2} := measurableSet_lt measurable_const h2
  have a5 : MeasurableSet {q : E × E | η < scalarFold_dist R q.1 q.2} :=
    measurableSet_lt measurable_const (foldTri_dist_meas R)
  exact (a1.inter a2).inter (a3.inter (a4.inter a5))

theorem foldTri_integrand_meas : Measurable euclideanTriangleIntegrand := by
  have hy : Measurable yukawaG := by unfold yukawaG; fun_prop
  unfold euclideanTriangleIntegrand
  exact (((hy.comp measurable_fst.norm).pow_const 2).mul ((hy.comp measurable_snd.norm).pow_const 2)).mul
    ((hy.comp (measurable_fst.sub measurable_snd).norm).pow_const 2)

/-- The ratio of the chord and the distance in units of the base radius. -/
def foldTri_ratio (z₀ z z' : E) : ℝ := ‖z₀‖/√(‖z‖*‖z'‖)

theorem foldTri_chord {R p η : ℝ} (hR : 0 < R) (hp : 0 < p) (hη : 0 < η) {z₀ : E} (hz : ‖z₀‖ = R*p) (z z' : E) :
    η < scalarFold_dist R z z' ↔ p*η < ‖z'-z‖*foldTri_ratio z₀ z z' := by
  have h : ‖z'-z‖*foldTri_ratio z₀ z z' = p*scalarFold_dist R z z' := by
    unfold foldTri_ratio scalarFold_dist; rw [hz]; ring
  rw [h,mul_lt_mul_iff_right₀ hp]

theorem foldTri_ratio_range {r : ℝ} {z₀ z z' : E} (h0 : 1 ≤ ‖z₀‖) (hr : r ≤ 1/2)
    (h1 : ‖z - z₀‖ < r) (h2 : ‖z' - z₀‖ < r) :
    1/2 ≤ foldTri_ratio z₀ z z' ∧ foldTri_ratio z₀ z z' ≤ 2 := by
  have a1 := abs_le.mp ((abs_norm_sub_norm_le z z₀).trans h1.le)
  have a2 := abs_le.mp ((abs_norm_sub_norm_le z' z₀).trans h2.le)
  have b1 : ‖z₀‖/2 ≤ ‖z‖ := by linarith [a1.1]
  have b2 : ‖z₀‖/2 ≤ ‖z'‖ := by linarith [a2.1]
  have c1 : ‖z‖ ≤ 2*‖z₀‖ := by linarith [a1.2]
  have c2 : ‖z'‖ ≤ 2*‖z₀‖ := by linarith [a2.2]
  have hp : 0 < ‖z₀‖ := by linarith
  have d1 : ‖z₀‖/2 ≤ √(‖z‖*‖z'‖) := le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul b1 b2 (by positivity) (norm_nonneg _))
  have d2 : √(‖z‖*‖z'‖) ≤ 2*‖z₀‖ := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [sq]; exact mul_le_mul c1 c2 (norm_nonneg _) (by positivity)
  have hs : 0 < √(‖z‖*‖z'‖) := lt_of_lt_of_le (by positivity) d1
  unfold foldTri_ratio
  constructor
  · rw [le_div_iff₀ hs]; linarith
  · rw [div_le_iff₀ hs]; linarith

/-! The majorant after scaling. -/

def foldTri_far (x : E) : ℝ := (1+‖x‖)^(-(4:ℝ))
def foldTri_ball (x : E) : ℝ := (Metric.closedBall (0:E) 2).indicator (fun _ => 1) x
def foldTri_major (a : E × E) : ℝ := 1764*(foldTri_ball a.1*foldTri_far a.2 + foldTri_far a.1*foldTri_ball a.2 +
  foldTri_far a.1*foldTri_ball (a.2-a.1))

theorem foldTri_major_nn (a : E × E) : 0 ≤ foldTri_major a := by
  have h1 (x : E) : 0 ≤ foldTri_far x := rpow_nonneg (by positivity) _
  have h2 (x : E) : 0 ≤ foldTri_ball x := indicator_nonneg (fun _ _ => zero_le_one) x
  have := h1 a.1; have := h1 a.2; have := h2 a.1; have := h2 a.2; have := h2 (a.2-a.1)
  unfold foldTri_major; positivity

theorem foldTri_major_int : Integrable foldTri_major := by
  have h1 : Integrable foldTri_far := by
    refine integrable_one_add_norm ?_
    have h : Module.finrank ℝ E = 3 := by simp [E]
    rw [h]; norm_num
  have h2 : Integrable foldTri_ball :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (measure_closedBall_lt_top).ne)
  have e1 : Integrable (fun a : E × E => foldTri_ball a.1*foldTri_far a.2) (volume.prod volume) := h2.mul_prod h1
  have e2 : Integrable (fun a : E × E => foldTri_far a.1*foldTri_ball a.2) (volume.prod volume) := h1.mul_prod h2
  have e3 : Integrable (fun a : E × E => foldTri_far a.2*foldTri_ball (a.1-a.2)) (volume.prod volume) := by
    simpa using h1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h2
  exact ((e1.add e2).add e3.swap).const_mul 1764

theorem foldTri_powers {x y d : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hd : 1/2 ≤ d) (h : x ≤ 2) (ht : y ≤ x + d) :
    (x⁻¹)^2*(y⁻¹)^2*(d⁻¹)^2 ≤ 1764*(1+y)^(-(4:ℝ)) := by
  have hy' : 0 < 1+y := by linarith
  have e : (1+y)^(-(4:ℝ)) = ((1+y)⁻¹)^4 := by rw [rpow_neg hy'.le,inv_pow]; norm_cast
  have h1 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : y⁻¹ ≤ 3*(1+y)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hy',inv_mul_le_iff₀ (by linarith)]; linarith
  have h3 : d⁻¹ ≤ 7*(1+y)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hy',inv_mul_le_iff₀ (by linarith)]; linarith
  rw [e]
  calc
    _ ≤ 2^2*(3*(1+y)⁻¹)^2*(7*(1+y)⁻¹)^2 := by gcongr
    _ = _ := by ring

theorem foldTri_major_le {a : E × E} (h1 : 1/2 ≤ ‖a.1‖) (h2 : 1/2 ≤ ‖a.2‖) (h3 : 1/2 ≤ ‖a.2-a.1‖)
    (h : ‖a.1‖ ≤ 2 ∨ ‖a.2‖ ≤ 2 ∨ ‖a.2-a.1‖ ≤ 2) :
    (‖a.1‖⁻¹)^2*(‖a.2‖⁻¹)^2*(‖a.2-a.1‖⁻¹)^2 ≤ foldTri_major a := by
  have p1 (x : E) : 0 ≤ foldTri_far x := rpow_nonneg (by positivity) _
  have p2 (x : E) : 0 ≤ foldTri_ball x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hb {x : E} (hx : ‖x‖ ≤ 2) : foldTri_ball x = 1 := indicator_of_mem (by simpa using hx) _
  have q1 := mul_nonneg (p2 a.1) (p1 a.2)
  have q2 := mul_nonneg (p1 a.1) (p2 a.2)
  have q3 := mul_nonneg (p1 a.1) (p2 (a.2-a.1))
  have t1 : ‖a.2‖ ≤ ‖a.1‖ + ‖a.2-a.1‖ := by
    have := norm_add_le a.1 (a.2-a.1); rwa [add_sub_cancel] at this
  have t2 : ‖a.1‖ ≤ ‖a.2‖ + ‖a.2-a.1‖ := by
    have := norm_sub_le a.2 (a.2-a.1); rwa [sub_sub_cancel] at this
  unfold foldTri_major
  rcases h with h | h | h
  · have := foldTri_powers h1 h2 h3 h t1
    rw [hb h] at q1 ⊢
    change _ ≤ 1764*foldTri_far a.2 at this
    linarith
  · have := foldTri_powers h2 h1 h3 h t2
    rw [hb h] at q2 ⊢
    change _ ≤ 1764*foldTri_far a.1 at this
    linarith
  · have := foldTri_powers h3 h1 h2 h (by linarith)
    rw [hb h] at q3 ⊢
    change _ ≤ 1764*foldTri_far a.1 at this
    linarith

theorem foldTri_yukawa {x : ℝ} (hx : 0 ≤ x) : 0 ≤ yukawaG x ∧ yukawaG x ≤ x⁻¹ := by
  refine ⟨CubicWindow.yukawa_nn hx,?_⟩
  rcases hx.eq_or_lt with rfl | h
  · simp [yukawaG]
  unfold yukawaG
  have h1 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 : x ≤ 4*π*x := by nlinarith [pi_gt_three]
  calc
    _ ≤ 1/x := div_le_div₀ zero_le_one h1 h h2
    _ = _ := one_div x

theorem foldTri_scaled {u : ℝ} (hu : 0 < u) (a : E × E) : 0 ≤ u^6*euclideanTriangleIntegrand (u•a) ∧
    u^6*euclideanTriangleIntegrand (u•a) ≤ (‖a.1‖⁻¹)^2*(‖a.2‖⁻¹)^2*(‖a.2-a.1‖⁻¹)^2 := by
  have hn (x : E) : ‖u•x‖ = u*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hu.le]
  have e : euclideanTriangleIntegrand (u•a) = yukawaG (u*‖a.1‖)^2*yukawaG (u*‖a.2‖)^2*yukawaG (u*‖a.2-a.1‖)^2 := by
    unfold euclideanTriangleIntegrand
    rw [Prod.smul_fst,Prod.smul_snd,← smul_sub,hn,hn,hn,norm_sub_rev a.1]
  have hk (x : E) : 0 ≤ yukawaG (u*‖x‖) ∧ yukawaG (u*‖x‖) ≤ u⁻¹*‖x‖⁻¹ := by
    have h := foldTri_yukawa (by positivity : 0 ≤ u*‖x‖)
    rwa [mul_inv] at h
  rw [e]
  have h1 := hk a.1; have h2 := hk a.2; have h3 := hk (a.2-a.1)
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ u^6*((u⁻¹*‖a.1‖⁻¹)^2*(u⁻¹*‖a.2‖⁻¹)^2*(u⁻¹*‖a.2-a.1‖⁻¹)^2) := by
      have := h1.1; have := h2.1; have := h3.1
      gcongr
      · exact h1.2
      · exact h2.2
      · exact h3.2
    _ = _ := by field_simp

/-- The pairs seen from z₀, in units of the base radius. -/
def foldTri_chords (r : ℝ) (z₀ : E) (u : ℝ) : Set (E × E) :=
  {a | (‖a.1‖ < r ∧ ‖a.2‖ < r) ∧ u < ‖a.1‖*foldTri_ratio z₀ z₀ (z₀+a.1) ∧
    u < ‖a.2‖*foldTri_ratio z₀ z₀ (z₀+a.2) ∧ u < ‖a.2-a.1‖*foldTri_ratio z₀ (z₀+a.1) (z₀+a.2)}

theorem foldTri_ratio_meas (z₀ : E) : Measurable fun q : E × E => foldTri_ratio z₀ q.1 q.2 := by
  unfold foldTri_ratio; fun_prop

theorem foldTri_chords_meas (r : ℝ) (z₀ : E) (u : ℝ) : MeasurableSet (foldTri_chords r z₀ u) := by
  have h1 : Measurable fun q : E × E => foldTri_ratio z₀ z₀ (z₀+q.1) := by
    unfold foldTri_ratio; fun_prop
  have h2 : Measurable fun q : E × E => foldTri_ratio z₀ z₀ (z₀+q.2) := by
    unfold foldTri_ratio; fun_prop
  have h3 : Measurable fun q : E × E => foldTri_ratio z₀ (z₀+q.1) (z₀+q.2) := by
    unfold foldTri_ratio; fun_prop
  have m1 : Measurable fun q : E × E => ‖q.1‖ := measurable_fst.norm
  have m2 : Measurable fun q : E × E => ‖q.2‖ := measurable_snd.norm
  have m3 : Measurable fun q : E × E => ‖q.2-q.1‖ := (measurable_snd.sub measurable_fst).norm
  have a1 : MeasurableSet {q : E × E | ‖q.1‖ < r} := measurableSet_lt m1 measurable_const
  have a2 : MeasurableSet {q : E × E | ‖q.2‖ < r} := measurableSet_lt m2 measurable_const
  have a3 : MeasurableSet {q : E × E | u < ‖q.1‖*foldTri_ratio z₀ z₀ (z₀+q.1)} :=
    measurableSet_lt measurable_const (m1.mul h1)
  have a4 : MeasurableSet {q : E × E | u < ‖q.2‖*foldTri_ratio z₀ z₀ (z₀+q.2)} :=
    measurableSet_lt measurable_const (m2.mul h2)
  have a5 : MeasurableSet {q : E × E | u < ‖q.2-q.1‖*foldTri_ratio z₀ (z₀+q.1) (z₀+q.2)} :=
    measurableSet_lt measurable_const (m3.mul h3)
  exact (a1.inter a2).inter (a3.inter (a4.inter a5))

theorem foldTri_shell_eq {R p r η : ℝ} (hR : 0 < R) (hp : 0 < p) (hη : 0 < η) {z₀ : E} (hz : ‖z₀‖ = R*p) :
    foldTri_shell R r z₀ η = ∫ a in foldTri_chords r z₀ (p*η), euclideanTriangleIntegrand a := by
  unfold foldTri_shell
  rw [← integral_indicator (foldTri_set_meas R r z₀ η),← integral_indicator (foldTri_chords_meas r z₀ (p*η)),
    ← integral_sub_right_eq_self (μ := (volume : Measure (E × E)))
      (fun a => (foldTri_chords r z₀ (p*η)).indicator euclideanTriangleIntegrand a) (z₀,z₀)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hm : q ∈ foldTri_set R r z₀ η ↔ q - (z₀,z₀) ∈ foldTri_chords r z₀ (p*η) := by
    simp only [foldTri_set,foldTri_chords,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,add_sub_cancel,
      sub_sub_sub_cancel_right,foldTri_chord hR hp hη hz]
  by_cases h : q ∈ foldTri_set R r z₀ η
  · dsimp only
    rw [indicator_of_mem h,indicator_of_mem (hm.mp h)]
    rfl
  · dsimp only
    rw [indicator_of_notMem h,indicator_of_notMem fun h' => h (hm.mpr h')]

theorem foldTri_edges {r u : ℝ} {z₀ : E} (h0 : 1 ≤ ‖z₀‖) (hr0 : 0 < r) (hr : r ≤ 1/2) (hu : 0 < u) {a : E × E}
    (hb : ‖a.1‖ < r ∧ ‖a.2‖ < r) :
    (a ∈ foldTri_chords r z₀ u → u/2 < ‖a.1‖ ∧ u/2 < ‖a.2‖ ∧ u/2 < ‖a.2-a.1‖) ∧
    (a ∉ foldTri_chords r z₀ u → ‖a.1‖ ≤ 2*u ∨ ‖a.2‖ ≤ 2*u ∨ ‖a.2-a.1‖ ≤ 2*u) := by
  have b0 : ‖z₀ - z₀‖ < r := by simpa using hr0
  have b1 : ‖z₀ + a.1 - z₀‖ < r := by simpa using hb.1
  have b2 : ‖z₀ + a.2 - z₀‖ < r := by simpa using hb.2
  have r1 := foldTri_ratio_range h0 hr b0 b1
  have r2 := foldTri_ratio_range h0 hr b0 b2
  have r3 := foldTri_ratio_range h0 hr b1 b2
  have hlo {x q : ℝ} (hx : 0 ≤ x) (hq : q ≤ 2) (h : u < x*q) : u/2 < x := by nlinarith
  have hhi {x q : ℝ} (hx : 0 ≤ x) (hq : 1/2 ≤ q) (h : ¬ u < x*q) : x ≤ 2*u := by nlinarith
  constructor
  · rintro ⟨-,h1,h2,h3⟩
    exact ⟨hlo (norm_nonneg _) r1.2 h1,hlo (norm_nonneg _) r2.2 h2,hlo (norm_nonneg _) r3.2 h3⟩
  · intro h
    by_cases h1 : u < ‖a.1‖*foldTri_ratio z₀ z₀ (z₀+a.1)
    · by_cases h2 : u < ‖a.2‖*foldTri_ratio z₀ z₀ (z₀+a.2)
      · by_cases h3 : u < ‖a.2-a.1‖*foldTri_ratio z₀ (z₀+a.1) (z₀+a.2)
        · exact absurd ⟨hb,h1,h2,h3⟩ h
        · exact .inr (.inr (hhi (norm_nonneg _) r3.1 h3))
      · exact .inr (.inl (hhi (norm_nonneg _) r2.1 h2))
    · exact .inl (hhi (norm_nonneg _) r1.1 h1)

/-- The difference of the two exclusions in the box. -/
def foldTri_diff (r : ℝ) (z₀ : E) (u : ℝ) (a : E × E) : ℝ :=
  (eucTriCutoff u ∩ {a | ‖a.1‖ < r ∧ ‖a.2‖ < r}).indicator euclideanTriangleIntegrand a -
    (foldTri_chords r z₀ u).indicator euclideanTriangleIntegrand a

theorem foldTri_cut_mem {u : ℝ} {a : E × E} : a ∈ eucTriCutoff u ↔ u < ‖a.1‖ ∧ u < ‖a.2‖ ∧ u < ‖a.2-a.1‖ := by
  rw [norm_sub_rev a.2 a.1]; rfl

theorem foldTri_cut_meas (u : ℝ) : MeasurableSet (eucTriCutoff u) :=
  (measurableSet_lt measurable_const measurable_fst.norm).inter
    ((measurableSet_lt measurable_const measurable_snd.norm).inter
      (measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm))

theorem foldTri_box_meas (r : ℝ) : MeasurableSet {a : E × E | ‖a.1‖ < r ∧ ‖a.2‖ < r} :=
  (measurableSet_lt measurable_fst.norm measurable_const).inter
    (measurableSet_lt measurable_snd.norm measurable_const)

theorem foldTri_diff_meas (r : ℝ) (z₀ : E) (u : ℝ) : Measurable (foldTri_diff r z₀ u) :=
  (foldTri_integrand_meas.indicator ((foldTri_cut_meas u).inter (foldTri_box_meas r))).sub
    (foldTri_integrand_meas.indicator (foldTri_chords_meas r z₀ u))

theorem foldTri_diff_bound {r u : ℝ} {z₀ : E} (h0 : 1 ≤ ‖z₀‖) (hr0 : 0 < r) (hr : r ≤ 1/2) (hu : 0 < u) (a : E × E) :
    ‖u^6*foldTri_diff r z₀ u (u•a)‖ ≤ foldTri_major a := by
  have hn (x : E) : ‖u•x‖ = u*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hu.le]
  have n1 : ‖(u•a).1‖ = u*‖a.1‖ := hn _
  have n2 : ‖(u•a).2‖ = u*‖a.2‖ := hn _
  have n3 : ‖(u•a).2-(u•a).1‖ = u*‖a.2-a.1‖ := by
    rw [Prod.smul_fst,Prod.smul_snd,← smul_sub,hn]
  have hs := foldTri_scaled hu a
  let I := eucTriCutoff u ∩ {a : E × E | ‖a.1‖ < r ∧ ‖a.2‖ < r}
  have fin (h1 : 1/2 ≤ ‖a.1‖) (h2 : 1/2 ≤ ‖a.2‖) (h3 : 1/2 ≤ ‖a.2-a.1‖)
      (h : ‖a.1‖ ≤ 2 ∨ ‖a.2‖ ≤ 2 ∨ ‖a.2-a.1‖ ≤ 2) : u^6*euclideanTriangleIntegrand (u•a) ≤ foldTri_major a :=
    hs.2.trans (foldTri_major_le h1 h2 h3 h)
  unfold foldTri_diff
  by_cases hI : u•a ∈ I <;> by_cases hC : u•a ∈ foldTri_chords r z₀ u
  · rw [indicator_of_mem hI,indicator_of_mem hC,sub_self,mul_zero,norm_zero]
    exact foldTri_major_nn a
  · rw [indicator_of_mem hI,indicator_of_notMem hC,sub_zero,Real.norm_of_nonneg hs.1]
    obtain ⟨a1,a2,a3⟩ := foldTri_cut_mem.mp hI.1
    have he := (foldTri_edges h0 hr0 hr hu hI.2).2 hC
    rw [n1] at a1; rw [n2] at a2; rw [n3] at a3
    rw [n1,n2,n3] at he
    refine fin (by nlinarith) (by nlinarith) (by nlinarith) ?_
    rcases he with h | h | h
    · exact .inl (by nlinarith)
    · exact .inr (.inl (by nlinarith))
    · exact .inr (.inr (by nlinarith))
  · rw [indicator_of_notMem hI,indicator_of_mem hC,zero_sub,mul_neg,norm_neg,Real.norm_of_nonneg hs.1]
    obtain ⟨a1,a2,a3⟩ := (foldTri_edges h0 hr0 hr hu hC.1).1 hC
    have hc : ¬(u < ‖(u•a).1‖ ∧ u < ‖(u•a).2‖ ∧ u < ‖(u•a).2-(u•a).1‖) :=
      fun h => hI ⟨foldTri_cut_mem.mpr h,hC.1⟩
    rw [n1] at a1; rw [n2] at a2; rw [n3] at a3
    rw [n1,n2,n3] at hc
    refine fin (by nlinarith) (by nlinarith) (by nlinarith) ?_
    by_contra! h
    exact hc ⟨by nlinarith [h.1],by nlinarith [h.2.1],by nlinarith [h.2.2]⟩
  · rw [indicator_of_notMem hI,indicator_of_notMem hC,sub_self,mul_zero,norm_zero]
    exact foldTri_major_nn a

theorem foldTri_ratio_limit {l : Filter ℝ} {z₀ : E} (h0 : 0 < ‖z₀‖) {z z' : ℝ → E} (h : Tendsto z l (𝓝 z₀))
    (h' : Tendsto z' l (𝓝 z₀)) : Tendsto (fun η => foldTri_ratio z₀ (z η) (z' η)) l (𝓝 1) := by
  have h1 := ((h.norm.mul h'.norm).sqrt)
  rw [Real.sqrt_mul_self h0.le] at h1
  have h2 := (tendsto_const_nhds (x := ‖z₀‖)).div h1 h0.ne'
  rwa [div_self h0.ne'] at h2

theorem foldTri_diff_limit {r : ℝ} {z₀ : E} (h0 : 0 < ‖z₀‖) (hr0 : 0 < r) {a : E × E}
    (h1 : ‖a.1‖ ≠ 1) (h2 : ‖a.2‖ ≠ 1) (h3 : ‖a.2-a.1‖ ≠ 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), foldTri_diff r z₀ u (u•a) = 0 := by
  have hid : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs (x : E) : Tendsto (fun u : ℝ => u•x) (𝓝[>] 0) (𝓝 0) := by simpa using hid.smul_const x
  have hz (x : E) : Tendsto (fun u : ℝ => z₀+u•x) (𝓝[>] 0) (𝓝 z₀) := by
    simpa using (hs x).const_add z₀
  have hc : Tendsto (fun _ : ℝ => z₀) (𝓝[>] (0:ℝ)) (𝓝 z₀) := tendsto_const_nhds
  have hball (x : E) : ∀ᶠ u in 𝓝[>] (0:ℝ), ‖u•x‖ < r := by
    have := (hs x).norm; rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hr0)
  have hiff {x : ℝ} (hx : x ≠ 1) {q : ℝ → ℝ} (hq : Tendsto q (𝓝[>] 0) (𝓝 1)) :
      ∀ᶠ u in 𝓝[>] (0:ℝ), (u < u*x*q u ↔ u < u*x) := by
    have ht : Tendsto (fun u => x*q u) (𝓝[>] 0) (𝓝 x) := by simpa using hq.const_mul x
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [ht.eventually (gt_mem_nhds h),self_mem_nhdsWithin] with u a b
      have b' : 0 < u := b
      constructor <;> intro hh <;> exfalso <;> nlinarith
    · filter_upwards [ht.eventually (lt_mem_nhds h),self_mem_nhdsWithin] with u a b
      have b' : 0 < u := b
      constructor <;> intro _ <;> nlinarith
  filter_upwards [hball a.1,hball a.2,hiff h1 (foldTri_ratio_limit h0 hc (hz a.1)),
    hiff h2 (foldTri_ratio_limit h0 hc (hz a.2)),hiff h3 (foldTri_ratio_limit h0 (hz a.1) (hz a.2)),
    self_mem_nhdsWithin] with u b1 b2 c1 c2 c3 hu
  have hu' : 0 < u := hu
  have hn (x : E) : ‖u•x‖ = u*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hu'.le]
  have hm : u•a ∈ eucTriCutoff u ∩ {a : E × E | ‖a.1‖ < r ∧ ‖a.2‖ < r} ↔ u•a ∈ foldTri_chords r z₀ u := by
    rw [mem_inter_iff,foldTri_cut_mem]
    simp only [foldTri_chords,mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,← smul_sub,hn,c1,c2,c3]
    exact and_comm
  unfold foldTri_diff
  by_cases h : u•a ∈ foldTri_chords r z₀ u
  · rw [indicator_of_mem h,indicator_of_mem (hm.mpr h),sub_self]
  · rw [indicator_of_notMem h,indicator_of_notMem fun h' => h (hm.mp h'),sub_self]

theorem foldTri_edge_ae (t : ℝ) : ∀ᵐ a : E × E, ‖a.1‖ ≠ t ∧ ‖a.2‖ ≠ t ∧ ‖a.2-a.1‖ ≠ t := by
  have h : ∀ᵐ x : E, ‖x‖ ≠ t := by
    have h1 : volume (Metric.sphere (0:E) t) = 0 := Measure.addHaar_sphere volume _ _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with x hx
    simpa using hx
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae h
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae h
  have h3 := ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E))).comp
    (measurePreserving_prod_neg_add (volume : Measure E) (volume : Measure E)).quasiMeasurePreserving).ae h
  filter_upwards [h1,h2,h3] with p a b c
  refine ⟨a,b,?_⟩
  simpa only [Function.comp_apply,neg_add_eq_sub] using c

theorem foldTri_outer_int {r : ℝ} (hr : 0 < r) :
    IntegrableOn euclideanTriangleIntegrand {p : E × E | ¬(‖p.1‖ < r ∧ ‖p.2‖ < r)} := by
  refine (integrableOn_and_euclidean_triangle_exponential_tail_R3 (half_pos hr)).1.mono_set fun p hp => ?_
  change r/2 < max ‖p.1‖ ‖p.2‖
  by_contra! h
  have := max_le_iff.mp h
  exact hp ⟨by linarith [this.1],by linarith [this.2]⟩

/-- The flat triangle outside small distances against the one outside small chords. -/
theorem foldTri_cut {R p r : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) {z₀ : E} (hz : ‖z₀‖ = R*p) (hr : 0 < r)
    (hr1 : r ≤ 1/2) : Tendsto (fun η => yukTri (p*η) - foldTri_shell R r z₀ η) (𝓝[>] 0) (𝓝 (foldTri_outer r)) := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  have h0 : 1 ≤ ‖z₀‖ := by rw [hz]; nlinarith
  let g := euclideanTriangleIntegrand
  let B := {a : E × E | ‖a.1‖ < r ∧ ‖a.2‖ < r}
  have hB : MeasurableSet B := foldTri_box_meas r
  have hu : Tendsto (fun η : ℝ => p*η) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have : Tendsto (fun η : ℝ => p*η) (𝓝 0) (𝓝 (p*0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η h
      exact mul_pos hp0 h
  -- outside the box
  have ho : Tendsto (fun u => ∫ a, (eucTriCutoff u ∩ Bᶜ).indicator g a) (𝓝[>] 0) (𝓝 (foldTri_outer r)) := by
    have hi : Integrable (Bᶜ.indicator g) := (integrable_indicator_iff hB.compl).mpr (foldTri_outer_int hr)
    have he : foldTri_outer r = ∫ a, Bᶜ.indicator g a := (integral_indicator hB.compl).symm
    rw [he]
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖Bᶜ.indicator g a‖)
      (Eventually.of_forall fun u => (foldTri_integrand_meas.indicator
        ((foldTri_cut_meas u).inter hB.compl)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ae_of_all _ fun a => ?_) hi.norm ?_
    · exact norm_indicator_le_of_subset inter_subset_right _ _
    · filter_upwards [foldTri_edge_ae 0] with a ha
      have pos {x : ℝ} (hx : 0 ≤ x) (h : x ≠ 0) : ∀ᶠ u in 𝓝[>] (0:ℝ), u < x :=
        nhdsWithin_le_nhds (gt_mem_nhds (lt_of_le_of_ne hx h.symm))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [pos (norm_nonneg _) ha.1,pos (norm_nonneg _) ha.2.1,pos (norm_nonneg _) ha.2.2] with u a1 a2 a3
      have hm : a ∈ eucTriCutoff u := foldTri_cut_mem.mpr ⟨a1,a2,a3⟩
      by_cases h : a ∈ B
      · have k1 : a ∉ Bᶜ := fun h' => h' h
        have k2 : a ∉ eucTriCutoff u ∩ Bᶜ := fun h' => h'.2 h
        rw [indicator_of_notMem k1,indicator_of_notMem k2]
      · have k1 : a ∈ Bᶜ := h
        have k2 : a ∈ eucTriCutoff u ∩ Bᶜ := ⟨hm,h⟩
        rw [indicator_of_mem k1,indicator_of_mem k2]
  -- inside the box
  have hd : Tendsto (fun u => ∫ a, foldTri_diff r z₀ u a) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u => ∫ a, u^6*foldTri_diff r z₀ u (u•a)) (𝓝[>] 0) (𝓝 (∫ _a : E × E, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence foldTri_major
        (Eventually.of_forall fun u => ((((foldTri_diff_meas r z₀ u).comp
          (measurable_const_smul u)).const_mul _)).aestronglyMeasurable) ?_ foldTri_major_int ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact ae_of_all _ (foldTri_diff_bound h0 hr hr1 hu)
      · filter_upwards [foldTri_edge_ae 1] with a ha
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [foldTri_diff_limit (by linarith : 0 < ‖z₀‖) hr ha.1 ha.2.1 ha.2.2] with u h
        rw [h,mul_zero]
    rw [integral_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    have hf : Module.finrank ℝ (E × E) = 6 := by simp [E]
    rw [integral_const_mul,Measure.integral_comp_smul (volume : Measure (E × E)) (foldTri_diff r z₀ u) u,hf,
      abs_of_pos (by positivity),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have hs := (ho.add hd).comp hu
  rw [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < η := hη
  let u := p*η
  have hu0 : 0 < u := mul_pos hp0 hη'
  have i1 : IntegrableOn g (eucTriCutoff u) := Ordered.FiniteParts.Flux.Chart.flat_int hu0
  have i2 : IntegrableOn g (foldTri_chords r z₀ u) := (Ordered.FiniteParts.Flux.Chart.flat_int (half_pos hu0)).mono_set fun a ha =>
    foldTri_cut_mem.mpr ((foldTri_edges h0 hr hr1 hu0 ha.1).1 ha)
  have hE := foldTri_cut_meas u
  have hC := foldTri_chords_meas r z₀ u
  have j1 := (integrable_indicator_iff (hE.inter hB.compl)).mpr (i1.mono_set inter_subset_left)
  have j2 := (integrable_indicator_iff (hE.inter hB)).mpr (i1.mono_set inter_subset_left)
  have j3 := (integrable_indicator_iff hC).mpr i2
  change (∫ a, (eucTriCutoff u ∩ Bᶜ).indicator g a) + (∫ a, foldTri_diff r z₀ u a) = yukTri u - foldTri_shell R r z₀ η
  rw [foldTri_shell_eq hR0 hp0 hη' hz]
  unfold foldTri_diff yukTri
  rw [integral_sub j2 j3,← integral_indicator hC,← integral_indicator hE,← add_sub_assoc,← integral_add j1 j2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  change (eucTriCutoff u ∩ Bᶜ).indicator g a + (eucTriCutoff u ∩ B).indicator g a = (eucTriCutoff u).indicator g a
  by_cases h1 : a ∈ eucTriCutoff u
  · by_cases h2 : a ∈ B
    · have k2 : a ∉ eucTriCutoff u ∩ Bᶜ := fun h' => h'.2 h2
      rw [indicator_of_notMem k2,indicator_of_mem (⟨h1,h2⟩ : a ∈ eucTriCutoff u ∩ B),indicator_of_mem h1,zero_add]
    · have k2 : a ∉ eucTriCutoff u ∩ B := fun h' => h2 h'.2
      rw [indicator_of_notMem k2,indicator_of_mem (⟨h1,h2⟩ : a ∈ eucTriCutoff u ∩ Bᶜ),indicator_of_mem h1,add_zero]
  · have k1 : a ∉ eucTriCutoff u ∩ Bᶜ := fun h' => h1 h'.1
    have k2 : a ∉ eucTriCutoff u ∩ B := fun h' => h1 h'.1
    rw [indicator_of_notMem k1,indicator_of_notMem k2,indicator_of_notMem h1,add_zero]

end Ordered.Profile.Built
end
