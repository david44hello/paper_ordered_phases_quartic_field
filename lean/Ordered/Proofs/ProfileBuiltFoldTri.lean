-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFoldTriGraph

/-! The limit of the triangle row of the folded graph and its value by exclusion of small chords. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Singular Collars Pressure QuarticField FiniteParts FiniteParts.Flux

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v) (S : P.HeatFamily (factor P)) (s : Bool)

/-- The ball around the place of x on copy s. -/
def foldTri_in (x y : Coordinates) : Prop := P.arc y = s ∧ ‖P.place a y - P.place a x‖ < 1/160

/-- The flat triangle summand in the ball. -/
def foldTri_flat (x : Coordinates) (p : Coordinates × Coordinates) : ℝ :=
  if foldTri_in P a s x p.1 ∧ foldTri_in P a s x p.2 then
    P.flatPair a x p.1^2*P.flatPair a p.1 p.2^2*P.flatPair a x p.2^2 else 0

/-- The limiting summand. -/
def foldTri_value (x : Coordinates) (p : Coordinates × Coordinates) : ℝ :=
  P.resolvent S (x,p.1)^2*P.resolvent S p^2*P.resolvent S (x,p.2)^2 - foldTri_flat P a s x p

def foldTri_rest (x : Coordinates) (p : Coordinates × Coordinates) : ℝ :=
  if ¬foldTri_in P a s x p.1 ∧ ¬foldTri_in P a s x p.2 then
    P.resolvent S (x,p.1)^2*P.resolvent S (x,p.2)^2 else 0

section many
variable {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {c A₀ : ℝ}
    (Y : ∀ i, P.Folded a (factor P) (n i) c)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)

/-- For almost every base point the resolvent is symmetric at almost every second point. -/
theorem foldTri_symm (hC2 : ∀ᵐ p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)),
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex p.1) ((Y i).vertex p.2)) atTop (𝓝 (P.resolvent S p))) :
    ∀ᵐ x ∂P.coordMeasure (factor P), ∀ᵐ y ∂P.coordMeasure (factor P),
      P.resolvent S (y,x) = P.resolvent S (x,y) := by
  refine Measure.ae_ae_of_ae_prod (p := fun q : Coordinates × Coordinates => P.resolvent S (q.2,q.1) = P.resolvent S (q.1,q.2)) ?_
  have h := (Measure.measurePreserving_swap (μ := P.coordMeasure (factor P))
    (ν := P.coordMeasure (factor P))).quasiMeasurePreserving.ae hC2
  filter_upwards [hC2,h] with p h1 h2
  refine tendsto_nhds_unique h2 (h1.congr fun i => ?_)
  exact (Y i).valid.C_symm ((Y i).vertex p.2) ((Y i).vertex p.1)

include hn in
theorem foldTri_in_limit (x : Coordinates) : ∀ᵐ y ∂P.coordMeasure (factor P), ∀ᶠ i in atTop,
    (P.tri_inside width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x) ((Y i).vertex y) ↔ foldTri_in P a s x y) := by
  filter_upwards [P.sf_null a s (factor P) (N := Metric.sphere (P.place a x) (1/160))
    (Measure.addHaar_sphere volume (P.place a x) (1/160))] with y hy
  have hiff (i) := P.sf_near_iff width_pos (width_small P) s (Y i) (by norm_num : (0:ℝ) ≤ 1/160) x y
  by_cases ha : P.arc y = s
  · have hd : ‖P.place a y - P.place a x‖ ≠ 1/160 := by
      intro h; exact hy ha (by rwa [Metric.mem_sphere,dist_eq_norm])
    have hnorm : Tendsto (fun i => ‖CubicWindow.pt (QuarticField.mesh (n i)) (P.cubic_shift (Y i) x y)‖) atTop
        (𝓝 ‖P.place a y - P.place a x‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => (abs_norm_sub_norm_le _ _).trans
        (P.cubic_shift_near (Y i) x y)) ?_
      simpa using (Charts.Physical.cubic_spacing_limit hn).const_mul 4
    rcases lt_or_gt_of_ne hd with h | h
    · filter_upwards [hnorm.eventually (gt_mem_nhds h)] with i hi
      exact iff_of_true ((hiff i).mpr ⟨ha,hi⟩) ⟨ha,h⟩
    · filter_upwards [hnorm.eventually (lt_mem_nhds h)] with i hi
      exact iff_of_false (fun h' => ((hiff i).mp h').2.not_gt hi) fun h' => h'.2.not_gt h
  · exact Eventually.of_forall fun i => iff_of_false (fun h' => ha ((hiff i).mp h').1) fun h' => ha h'.1

include hn hY in
/-- The triangle row converges, with an integrable limiting summand. -/
theorem foldTri_graph {x : Coordinates}
    (hin : ∀ᶠ i in atTop, (Y i).InnerOf (1/4) s ((Y i).vertex x))
    (hC : ∀ᵐ y ∂P.coordMeasure (factor P),
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y)) atTop (𝓝 (P.resolvent S (x,y))))
    (hC2 : ∀ᵐ p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)),
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex p.1) ((Y i).vertex p.2)) atTop (𝓝 (P.resolvent S p)))
    (hS : Strong ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) 2
      (Cells.kernel (fun i => (Y i).cells) fun i => (Y i).valid.C) (P.resolvent S)) :
    Integrable (foldTri_value P a S s x) ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) ∧
    Tendsto (fun i => (Y i).sf_row3 ((Y i).vertex x)) atTop (𝓝 (foldTri_outer (1/160) -
      ∫ p, foldTri_value P a S s x p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)))) := by
  let ν := P.coordMeasure (factor P)
  let K := Charts.Physical.triConst A₀
  have hmesh := Charts.Physical.cubic_spacing_limit hn
  have hev : ∀ᶠ i in atTop, (Y i).InnerOf (1/4) s ((Y i).vertex x) ∧ 4*QuarticField.mesh (n i) ≤ 1/1000 := by
    filter_upwards [hin,hmesh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4000))] with i h1 h2
    exact ⟨h1,by linarith⟩
  let o (i : ℕ) (p : Coordinates × Coordinates) : ℝ :=
    P.tri_outside width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x) ((Y i).vertex p.1) ((Y i).vertex p.2)
  let f (i : ℕ) (p : Coordinates × Coordinates) : ℝ :=
    P.tri_cell width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x) ((Y i).vertex p.1) ((Y i).vertex p.2)
  let C (i : ℕ) (p : Coordinates × Coordinates) : ℝ := (Y i).valid.C ((Y i).vertex p.1) ((Y i).vertex p.2)
  have hom (i) : Measurable (o i) := (Y i).cells.measurable_pair fun j l =>
    P.tri_outside width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x) j l
  have hfm (i) : Measurable (f i) := (Y i).cells.measurable_pair fun j l =>
    P.tri_cell width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x) j l
  have hCm (i) : Measurable (C i) := (Y i).cells.measurable_pair (Y i).valid.C
  have q1 {φ : Coordinates → Prop} (h : ∀ᵐ y ∂ν, φ y) : ∀ᵐ p ∂ν.prod ν, φ p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae h
  have q2 {φ : Coordinates → Prop} (h : ∀ᵐ y ∂ν, φ y) : ∀ᵐ p ∂ν.prod ν, φ p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae h
  have hI := foldTri_in_limit P a s hn Y x
  -- pointwise limits
  have lo : ∀ᵐ p ∂ν.prod ν, Tendsto (fun i => o i p) atTop (𝓝 (foldTri_rest P a S s x p)) := by
    filter_upwards [q1 hC,q2 hC,q1 hI,q2 hI] with p c1 c2 i1 i2
    unfold foldTri_rest
    by_cases h : ¬foldTri_in P a s x p.1 ∧ ¬foldTri_in P a s x p.2
    · rw [ite_eq_left h]
      refine ((c1.pow 2).mul (c2.pow 2)).congr' ?_
      filter_upwards [i1,i2] with i h1 h2
      simp only [o,Charts.Physical.tri_outside]
      rw [ite_eq_left ⟨fun h' => h.1 (h1.mp h'),fun h' => h.2 (h2.mp h')⟩,(Y i).valid.C_symm ((Y i).vertex x) ((Y i).vertex p.2)]
    · rw [ite_eq_right h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [i1,i2] with i h1 h2
      exact (ite_eq_right fun h' => h ⟨fun h'' => h'.1 (h1.mpr h''),fun h'' => h'.2 (h2.mpr h'')⟩).symm
  have lf : ∀ᵐ p ∂ν.prod ν, Tendsto (fun i => f i p) atTop (𝓝 (foldTri_value P a S s x p)) := by
    filter_upwards [q1 hC,q2 hC,q1 hI,q2 hI,hC2,foldTri_distinct (a := a) x] with p c1 c2 i1 i2 c3 hp
    have e1 := P.cubic_shift_limit hn Y x p.1 hp.1
    have e2 := P.cubic_shift_limit hn Y p.1 p.2 hp.2.2
    have e3 := P.cubic_shift_limit hn Y x p.2 hp.2.1
    have hc := ((c1.pow 2).mul (c3.pow 2)).mul (c2.pow 2)
    unfold foldTri_value foldTri_flat
    by_cases h : foldTri_in P a s x p.1 ∧ foldTri_in P a s x p.2
    · rw [ite_eq_left h]
      refine (hc.sub (((e1.pow 2).mul (e2.pow 2)).mul (e3.pow 2))).congr' ?_
      filter_upwards [i1,i2] with i h1 h2
      simp only [f,Charts.Physical.tri_cell]
      rw [ite_eq_left ⟨h1.mpr h.1,h2.mpr h.2⟩,(Y i).valid.C_symm ((Y i).vertex x) ((Y i).vertex p.2)]
      rfl
    · rw [ite_eq_right h,sub_zero]
      refine hc.congr' ?_
      filter_upwards [i1,i2] with i h1 h2
      simp only [f,Charts.Physical.tri_cell]
      rw [ite_eq_right fun h' => h ⟨h1.mp h'.1,h2.mp h'.2⟩,sub_zero,(Y i).valid.C_symm ((Y i).vertex x) ((Y i).vertex p.2)]
  -- the dominated part
  obtain ⟨B,-,hM⟩ := P.tri_major_uniform a (factor P)
  have hmaj := (hM x).1.const_mul (6*K^6)
  have hb : ∀ᶠ i in atTop, ∀ᵐ p ∂ν.prod ν, ‖f i p - o i p*C i p^2‖ ≤ 6*K^6*P.tri_major a x p := by
    filter_upwards [hev] with i h
    exact foldTri_dominated s (Y i) (hY i) h.2 h.1
  have l1 : ∀ᵐ p ∂ν.prod ν, Tendsto (fun i => f i p - o i p*C i p^2) atTop
      (𝓝 (foldTri_value P a S s x p - foldTri_rest P a S s x p*P.resolvent S p^2)) := by
    filter_upwards [lo,lf,hC2] with p h1 h2 h3
    exact h2.sub (h1.mul (h3.pow 2))
  have m1 (i) : AEStronglyMeasurable (fun p => f i p - o i p*C i p^2) (ν.prod ν) :=
    ((hfm i).sub ((hom i).mul ((hCm i).pow_const 2))).aestronglyMeasurable
  have t1 := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m1) hb hmaj l1
  have i1 : Integrable (fun p => foldTri_value P a S s x p - foldTri_rest P a S s x p*P.resolvent S p^2) (ν.prod ν) := by
    refine hmaj.mono' (aestronglyMeasurable_of_tendsto_ae atTop m1 l1) ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp hb
    have hall : ∀ᵐ p ∂ν.prod ν, ∀ i : ℕ, ‖f (i+N) p - o (i+N) p*C (i+N) p^2‖ ≤ 6*K^6*P.tri_major a x p :=
      ae_all_iff.mpr fun i => hN _ (Nat.le_add_left _ _)
    filter_upwards [hall,l1] with p h1 h2
    exact le_of_tendsto ((tendsto_add_atTop_iff_nat N).mpr h2).norm (Eventually.of_forall h1)
  -- the bounded multiple of the square
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  have sqq : Strong (ν.prod ν) 1 (fun i p => C i p*C i p) (fun p => P.resolvent S p*P.resolvent S p) := hS.prod hS
  have sq' : Strong (ν.prod ν) 1 (fun i p => C (i+N) p*C (i+N) p) (fun p => P.resolvent S p*P.resolvent S p) :=
    ⟨fun i => sqq.meas _,fun i => sqq.mem _,sqq.limit,(tendsto_add_atTop_iff_nat (f := fun i =>
      eLpNorm ((fun p => C i p*C i p) - fun p => P.resolvent S p*P.resolvent S p) 1 (ν.prod ν)) N).mpr sqq.norm⟩
  have co : Converges (ν.prod ν) (fun i => o (i+N)) (foldTri_rest P a S s x) :=
    ⟨fun i => hom _,tendstoInMeasure_of_tendsto_ae (fun i => (hom _).aestronglyMeasurable) (by
      filter_upwards [lo] with p hp
      exact (tendsto_add_atTop_iff_nat N).mpr hp)⟩
  have hw := sq'.weight co (M := K^4) fun i => ae_of_all _ fun p =>
    P.tri_outside_bound width_pos (width_small P) s (Y (i+N)) (hY _) foldTri_width (hN _ (Nat.le_add_left _ _)).2
      (hN _ (Nat.le_add_left _ _)).1 _ _
  have i2 : Integrable (fun p => foldTri_rest P a S s x p*(P.resolvent S p*P.resolvent S p)) (ν.prod ν) :=
    memLp_one_iff_integrable.mp hw.limit
  have t2 : Tendsto (fun i => ∫ p, o i p*(C i p*C i p) ∂ν.prod ν) atTop
      (𝓝 (∫ p, foldTri_rest P a S s x p*(P.resolvent S p*P.resolvent S p) ∂ν.prod ν)) := by
    refine (tendsto_add_atTop_iff_nat N).mp ?_
    have h1 := hw.one_integral
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h1
    rw [← integral_sub (memLp_one_iff_integrable.mp (hw.mem i)) i2]
    exact norm_integral_le_integral_norm _
  have hv : Integrable (foldTri_value P a S s x) (ν.prod ν) := by
    refine (i1.add i2).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]; ring
  refine ⟨hv,?_⟩
  have t3 := foldTri_tail_limit (r := 1/160) (by norm_num) (fun i => QuarticField.mesh_pos (n i)) hmesh
  have hsum : (∫ p, (foldTri_value P a S s x p - foldTri_rest P a S s x p*P.resolvent S p^2) ∂ν.prod ν) +
      ∫ p, foldTri_rest P a S s x p*(P.resolvent S p*P.resolvent S p) ∂ν.prod ν = ∫ p, foldTri_value P a S s x p ∂ν.prod ν := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  rw [← hsum]
  refine (t3.sub (t1.add t2)).congr' ?_
  filter_upwards [hev] with i h
  rw [foldTri_mesh s (Y i) h.2 h.1]
  congr 1
  have j1 : Integrable (f i) (ν.prod ν) := (foldTri_pairs (Y i) (P.tri_cell width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x))).1
  have j2 : Integrable (fun p => o i p*C i p^2) (ν.prod ν) := (foldTri_pairs (Y i) fun j l =>
    P.tri_outside width_pos (width_small P) s (Y i) (1/160) ((Y i).vertex x) j l*(Y i).valid.C j l^2).1
  rw [integral_sub j1 j2]
  have e2 : ∫ p, o i p*C i p^2 ∂ν.prod ν = ∫ p, o i p*(C i p*C i p) ∂ν.prod ν :=
    integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  rw [← e2]
  ring

end many

/-! Exclusion of small chords. -/

variable {P a}

theorem foldTri_chord_pos {y z : Coordinates} (h : P.place a z ≠ P.place a y) : 0 < chord (P.lift a y) (P.lift a z) := by
  have hR := P.radius_pos
  by_cases hs : P.arc z = P.arc y
  · rw [scalarFold_chord P a hs]
    have h1 : 0 < ‖P.place a z - P.place a y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have h2 : 0 < ‖P.place a z‖ := hR.trans_le (P.sf_place_shell a z).1
    have h3 : 0 < ‖P.place a y‖ := hR.trans_le (P.sf_place_shell a y).1
    unfold scalarFold_dist; positivity
  · have hc : P.clock z - P.clock y ≠ 0 := by
      intro h0
      apply hs
      unfold Charts.Physical.arc
      rw [sub_eq_zero.mp h0]
    have hh : sinh ((P.clock z - P.clock y)/(2*P.R)) ≠ 0 := by
      rw [ne_eq,sinh_eq_zero]
      exact div_ne_zero hc (by positivity)
    refine sqrt_pos.mpr ?_
    change 0 < 4*P.R^2*sinh ((P.clock z - P.clock y)/(2*P.R))^2 + _
    have h1 : 0 < 4*P.R^2*sinh ((P.clock z - P.clock y)/(2*P.R))^2 := by positivity
    exact lt_of_lt_of_le h1 (le_add_of_nonneg_right (sq_nonneg _))

/-- The points of copy s over a flat ball carry Lebesgue measure. -/
theorem foldTri_push {B : Set E} (hB : MeasurableSet B) (hf : ∀ z ∈ B, P.flatOf (1/5) z) :
    MeasurePreserving (P.place a) ((P.coordMeasure (factor P)).restrict (P.place a ⁻¹' B ∩ {y | P.arc y = s}))
      (volume.restrict B) := by
  have hp := P.place_measurable a
  refine ⟨hp,?_⟩
  have h1 := congrArg (fun μ : Measure E => μ.restrict B) (P.push a (factor P) s)
  rw [Measure.restrict_map hp hB,Measure.restrict_restrict (hp hB),restrict_withDensity hB,Measure.restrict_restrict hB,
    inter_eq_left.mpr fun z hz => P.zone_shell width_pos foldTri_width (hf z hz)] at h1
  rw [h1]
  have h2 : (fun z => ENNReal.ofReal (P.conformal (factor P) s z^3)) =ᵐ[volume.restrict B] fun _ => 1 := by
    filter_upwards [ae_restrict_mem hB] with z hz
    have h3 : P.conformal (factor P) s z = 1 := P.zone_conformal width_pos (width_small P) foldTri_width s (hf z hz)
    rw [h3,one_pow,ENNReal.ofReal_one]
  exact (withDensity_congr_ae h2).trans withDensity_one

variable (P a)

/-- The pairs with three chords longer than η. -/
def foldTri_apart (η : ℝ) (x : Coordinates) : Set (Coordinates × Coordinates) :=
  {q | q.1 ∈ apart P a η x ∧ q.2 ∈ apart P a η x ∧ q.2 ∈ apart P a η q.1}

theorem foldTri_apart_general {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    {c : Y → Y → ℝ} (hc : Measurable (Function.uncurry c)) (η : ℝ) (x : X) :
    MeasurableSet {q : X × X | η < c (f x) (f q.1) ∧ η < c (f x) (f q.2) ∧ η < c (f q.1) (f q.2)} := by
  have h1 : Measurable fun q : X × X => c (f x) (f q.1) := hc.comp (measurable_const.prodMk (hf.comp measurable_fst))
  have h2 : Measurable fun q : X × X => c (f x) (f q.2) := hc.comp (measurable_const.prodMk (hf.comp measurable_snd))
  have h3 : Measurable fun q : X × X => c (f q.1) (f q.2) := hc.comp ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt measurable_const h2).inter
    (measurableSet_lt measurable_const h3))

theorem foldTri_apart_meas (η : ℝ) (x : Coordinates) : MeasurableSet (foldTri_apart P a η x) :=
  foldTri_apart_general (P.lift_meas a) (chord_meas P.R) η x

/-- The flat summand is integrable on the pairs outside small chords. -/
theorem foldTri_shell_int {R p r η : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) (hη : 0 < η) {z₀ : E} (hz : ‖z₀‖ = R*p)
    (hr : 0 < r) (hr1 : r ≤ 1/2) :
    IntegrableOn (fun q : E × E => euclideanTriangleIntegrand (q.1-z₀,q.2-z₀)) (foldTri_set R r z₀ η) := by
  have hp0 : 0 < p := by linarith
  have hR0 : 0 < R := by linarith
  have h0 : 1 ≤ ‖z₀‖ := by rw [hz]; nlinarith
  have hu : 0 < p*η := mul_pos hp0 hη
  have i2 : IntegrableOn euclideanTriangleIntegrand (foldTri_chords r z₀ (p*η)) :=
    (Ordered.FiniteParts.Flux.Chart.flat_int (half_pos hu)).mono_set fun a ha =>
      foldTri_cut_mem.mpr ((foldTri_edges h0 hr hr1 hu ha.1).1 ha)
  rw [← integrable_indicator_iff (foldTri_set_meas R r z₀ η)]
  have h1 := ((integrable_indicator_iff (foldTri_chords_meas r z₀ (p*η))).mpr i2).comp_sub_right (z₀,z₀)
  refine h1.congr (ae_of_all _ fun q => ?_)
  have hm : q ∈ foldTri_set R r z₀ η ↔ q - (z₀,z₀) ∈ foldTri_chords r z₀ (p*η) := by
    simp only [foldTri_set,foldTri_chords,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,add_sub_cancel,
      sub_sub_sub_cancel_right,foldTri_chord hR0 hp0 hη hz]
  by_cases h : q ∈ foldTri_set R r z₀ η
  · dsimp only
    rw [indicator_of_mem h,indicator_of_mem (hm.mp h)]
    rfl
  · dsimp only
    rw [indicator_of_notMem h,indicator_of_notMem fun h' => h (hm.mpr h')]

/-- The flat part outside small chords. -/
theorem foldTri_flat_part {x : Coordinates} (hx : x ∈ P.zoneOf (1/4) s) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (foldTri_flat P a s x) (foldTri_apart P a η x) ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) ∧
    ∫ p in foldTri_apart P a η x, foldTri_flat P a s x p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)) =
      foldTri_shell P.R (1/160) (P.place a x) η := by
  let ν := P.coordMeasure (factor P)
  let z₀ := P.place a x
  have hR := P.radius_pos
  have hz₀ : ‖z₀‖ = P.R*P.profile (P.clock x) := P.place_norm a x
  have hz₀R : P.R+1/4 < ‖z₀‖ ∧ ‖z₀‖ < 5*P.R-1/4 := by rw [hz₀]; exact hx.1
  have hp : 1 ≤ P.profile (P.clock x) := by
    by_contra! h
    have := hz₀R.1; rw [hz₀] at this
    nlinarith
  have harc : P.arc x = s := hx.2
  let B := {z : E | ‖z - z₀‖ < 1/160}
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hf : ∀ z ∈ B, P.flatOf (1/5) z := by
    intro z hz
    have h1 := abs_le.mp ((abs_norm_sub_norm_le z z₀).trans (le_of_lt hz))
    exact ⟨by linarith [hz₀R.1],by linarith [hz₀R.2]⟩
  have hpush := foldTri_push (a := a) s hB hf
  let D := P.place a ⁻¹' B ∩ {y | P.arc y = s}
  have hD : MeasurableSet D := ((P.place_measurable a) hB).inter (P.sf_copy_measurable s)
  let A := foldTri_set P.R (1/160) z₀ η
  have hA : MeasurableSet A := foldTri_set_meas P.R (1/160) z₀ η
  let g (q : E × E) := euclideanTriangleIntegrand (q.1-z₀,q.2-z₀)
  have hgi : Integrable (A.indicator g) := (integrable_indicator_iff hA).mpr
    (foldTri_shell_int P.hR hp hη hz₀ (by norm_num) (by norm_num))
  have hAB : A ⊆ B ×ˢ B := fun q hq => ⟨hq.1.1,hq.1.2⟩
  have hprod : MeasurePreserving (Prod.map (P.place a) (P.place a)) ((ν.prod ν).restrict (D ×ˢ D))
      (((volume : Measure E).prod volume).restrict (B ×ˢ B)) := by
    rw [← Measure.prod_restrict,← Measure.prod_restrict]
    exact hpush.prod hpush
  have hgr : Integrable (A.indicator g) (((volume : Measure E).prod volume).restrict (B ×ˢ B)) := hgi.restrict
  have hcomp := hprod.integrable_comp_of_integrable hgr
  have key (p : Coordinates × Coordinates) : (foldTri_apart P a η x).indicator (foldTri_flat P a s x) p =
      (D ×ˢ D).indicator (fun p => A.indicator g (Prod.map (P.place a) (P.place a) p)) p := by
    by_cases hd : p ∈ D ×ˢ D
    · have hin : foldTri_in P a s x p.1 ∧ foldTri_in P a s x p.2 := ⟨⟨hd.1.2,hd.1.1⟩,⟨hd.2.2,hd.2.1⟩⟩
      have c1 := scalarFold_chord P a (x := x) (y := p.1) (hin.1.1.trans harc.symm)
      have c2 := scalarFold_chord P a (x := x) (y := p.2) (hin.2.1.trans harc.symm)
      have c3 := scalarFold_chord P a (x := p.1) (y := p.2) (hin.2.1.trans hin.1.1.symm)
      have hiff : p ∈ foldTri_apart P a η x ↔ Prod.map (P.place a) (P.place a) p ∈ A := by
        change (η < chord _ _ ∧ η < chord _ _ ∧ η < chord _ _) ↔ (_ ∧ _) ∧ _
        rw [c1,c2,c3]
        exact ⟨fun h => ⟨⟨hin.1.2,hin.2.2⟩,h⟩,fun h => h.2⟩
      rw [indicator_of_mem hd]
      by_cases h : p ∈ foldTri_apart P a η x
      · rw [indicator_of_mem h,indicator_of_mem (hiff.mp h),foldTri_flat,ite_eq_left hin]
        simp only [g,Prod.map_fst,Prod.map_snd,euclideanTriangleIntegrand,Charts.Physical.flatPair,sub_sub_sub_cancel_right]
        rw [norm_sub_rev (P.place a x) (P.place a p.1),norm_sub_rev (P.place a x) (P.place a p.2)]
        ring
      · rw [indicator_of_notMem h,indicator_of_notMem fun h' => h (hiff.mpr h')]
    · rw [indicator_of_notMem hd]
      by_cases h : p ∈ foldTri_apart P a η x
      · rw [indicator_of_mem h,foldTri_flat]
        exact ite_eq_right fun h' => hd ⟨⟨h'.1.2,h'.1.1⟩,⟨h'.2.2,h'.2.1⟩⟩
      · exact indicator_of_notMem h _
  have hDD := hD.prod hD
  have hM := foldTri_apart_meas P a η x
  constructor
  · rw [← integrable_indicator_iff hM]
    exact ((integrable_indicator_iff hDD).mpr hcomp).congr (ae_of_all _ fun p => (key p).symm)
  · rw [← integral_indicator hM,integral_congr_ae (ae_of_all _ key),integral_indicator hDD]
    have h1 : ∫ p in D ×ˢ D, A.indicator g (Prod.map (P.place a) (P.place a) p) ∂ν.prod ν =
        ∫ q in B ×ˢ B, A.indicator g q ∂(volume : Measure E).prod volume := by
      rw [← hprod.map_eq,integral_map hprod.measurable.aemeasurable (by rw [hprod.map_eq]; exact hgr.1)]
    rw [h1,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun q hq => indicator_of_notMem (fun h => hq (hAB h)) _)]
    exact integral_indicator hA

/-- The limit of the triangle row, with the value by exclusion of small chords. The resolvent has to be
symmetric at the base point, which holds almost everywhere by `foldTri_symm`. -/
theorem scalarFold_tri_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {c A₀ : ℝ}
    (Y : ∀ i, P.Folded a (factor P) (n i) c)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
    {x : Coordinates} (hx : x ∈ P.zoneOf (1/4) s)
    (hin : ∀ᶠ i in atTop, (Y i).InnerOf (1/4) s ((Y i).vertex x))
    (hC : ∀ᵐ y ∂P.coordMeasure (factor P),
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y)) atTop (𝓝 (P.resolvent S (x,y))))
    (hsym : ∀ᵐ y ∂P.coordMeasure (factor P), P.resolvent S (y,x) = P.resolvent S (x,y))
    (hC2 : ∀ᵐ p ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)),
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex p.1) ((Y i).vertex p.2)) atTop (𝓝 (P.resolvent S p)))
    (hS : Strong ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) 2
      (Cells.kernel (fun i => (Y i).cells) fun i => (Y i).valid.C) (P.resolvent S)) :
    ∃ T : ℝ, Tendsto (fun i => (Y i).sf_row3 ((Y i).vertex x)) atTop (𝓝 T) ∧
      Tendsto (fun η => yukTri (P.profile (P.clock x)*η) - commonTri P a S η x) (𝓝[>] 0) (𝓝 T) := by
  obtain ⟨hv,hl⟩ := foldTri_graph P a S s hn Y hY hin hC hC2 hS
  refine ⟨_,hl,?_⟩
  let ν := P.coordMeasure (factor P)
  have hR := P.radius_pos
  have hz₀ : ‖P.place a x‖ = P.R*P.profile (P.clock x) := P.place_norm a x
  have hp : 1 ≤ P.profile (P.clock x) := by
    by_contra! h
    have h1 := hx.1.1
    nlinarith
  have hcut := foldTri_cut P.hR hp hz₀ (by norm_num : (0:ℝ) < 1/160) (by norm_num)
  have hd : Tendsto (fun η => ∫ p in foldTri_apart P a η x, foldTri_value P a S s x p ∂ν.prod ν) (𝓝[>] 0)
      (𝓝 (∫ p, foldTri_value P a S s x p ∂ν.prod ν)) := by
    have h1 : Tendsto (fun η => ∫ p, (foldTri_apart P a η x).indicator (foldTri_value P a S s x) p ∂ν.prod ν) (𝓝[>] 0)
        (𝓝 (∫ p, foldTri_value P a S s x p ∂ν.prod ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖foldTri_value P a S s x p‖)
        (Eventually.of_forall fun η => hv.1.indicator (foldTri_apart_meas P a η x))
        (Eventually.of_forall fun η => ae_of_all _ fun p => norm_indicator_le_norm_self _ _) hv.norm ?_
      filter_upwards [foldTri_distinct (a := a) x] with p hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (foldTri_chord_pos hp.1)),
        nhdsWithin_le_nhds (gt_mem_nhds (foldTri_chord_pos hp.2.1)),
        nhdsWithin_le_nhds (gt_mem_nhds (foldTri_chord_pos hp.2.2))] with η h1 h2 h3
      exact (indicator_of_mem (show p ∈ foldTri_apart P a η x from ⟨h1,h2,h3⟩) _).symm
    exact h1.congr fun η => integral_indicator (foldTri_apart_meas P a η x)
  refine (hcut.sub hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨i1,e1⟩ := foldTri_flat_part P a s hx hη
  have e2 : commonTri P a S η x = ∫ p in foldTri_apart P a η x, (foldTri_value P a S s x p + foldTri_flat P a s x p) ∂ν.prod ν := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hsym] with p hp
    change P.resolvent S (x,p.1)^2*P.resolvent S (p.1,p.2)^2*P.resolvent S (p.2,x)^2 = _
    rw [hp,foldTri_value,sub_add_cancel]
  rw [e2,integral_add hv.integrableOn i1,e1]
  ring

end Ordered.Profile.Built
end
