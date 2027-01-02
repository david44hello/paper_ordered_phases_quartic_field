-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingTrace

/-! The difference of the limit resolvent and the central line kernel is almost everywhere a function which is continuous at the diagonal. So the averages over small balls converge. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular AxisCells Square

theorem ring_average_limit' {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {x : X} (hp : ∀ r > 0, μ (Metric.ball x r) ≠ 0)
    (hf : ∃ r > 0, μ (Metric.ball x r) ≠ ∞) {h : X → ℝ} (hm : Measurable h) (hc : ContinuousAt h x) :
    Tendsto (fun r => ⨍ y in Metric.ball x r, h y ∂μ) (𝓝[>] 0) (𝓝 (h x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀,hr₀,h0⟩ := hf
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hr₀)] with r hr
  have h1 : μ (Metric.ball x r) ≠ ∞ := ne_top_of_le_ne_top h0
    (measure_mono (Metric.ball_subset_ball (hr.2.le.trans (min_le_right _ _))))
  have h2 := hp r hr.1
  have hb : ∀ y ∈ Metric.ball x r, ‖h y - h x‖ ≤ ε/2 := fun y hy => by
    have := hball (lt_of_lt_of_le hy (hr.2.le.trans (min_le_left _ _)))
    rw [Real.dist_eq] at this
    exact this.le
  have : IsFiniteMeasure (μ.restrict (Metric.ball x r)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact h1.lt_top⟩
  have hi : IntegrableOn h (Metric.ball x r) μ := by
    have h3 : MemLp h 1 (μ.restrict (Metric.ball x r)) := by
      refine MemLp.of_bound hm.aestronglyMeasurable (‖h x‖+ε/2) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      have := norm_add_le (h x) (h y - h x)
      rw [add_sub_cancel] at this
      linarith [hb y hy]
    exact memLp_one_iff_integrable.mp h3
  have hv : 0 < μ.real (Metric.ball x r) := ENNReal.toReal_pos h2 h1
  have h4 : (⨍ y in Metric.ball x r, h y ∂μ) - h x =
      (μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, (h y - h x) ∂μ := by
    rw [integral_sub hi (integrable_const _),setAverage_eq,smul_eq_mul,setIntegral_const,smul_eq_mul]
    field_simp
  rw [Real.dist_eq,h4,abs_mul,abs_of_pos (inv_pos.mpr hv)]
  have h5 := norm_setIntegral_le_of_norm_le_const (μ := μ) h1.lt_top hb
  rw [Real.norm_eq_abs] at h5
  rw [inv_mul_lt_iff₀ hv]
  nlinarith

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)

/-- The open box, without all cuts. -/
def inner : Set Coordinates := Ioo 0 P.period ×ˢ (Ioo 0 P.latLength ×ˢ Ioo 0 (2*π))

theorem inner_open : IsOpen P.inner := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem inner_full (F : Factor P) : ∀ᵐ x ∂P.coordMeasure F, x ∈ P.inner := by
  refine (P.coord_absolute F).ae_le ?_
  have h1 : ∀ᵐ x : Coordinates ∂P.boxMeasure, x.1 ∈ Ioo 0 P.period := by
    have h : ∀ᵐ t ∂volume.restrict (Ico 0 P.period), t ∈ Ioo 0 P.period := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      exact ae_restrict_mem measurableSet_Ioo
    exact Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ x : Coordinates ∂P.boxMeasure, x.2 ∈ P.ringBox :=
    Measure.quasiMeasurePreserving_snd.ae P.openBox_full
  have h3 : ∀ᵐ x : Coordinates ∂P.boxMeasure, x.2.2 ≠ 0 := by
    have h : ∀ᵐ θ ∂lonMeasure, θ ≠ 0 := by
      unfold lonMeasure weighted
      exact ae_restrict_of_ae ((withDensity_absolutelyContinuous volume _).ae_le (Measure.ae_ne volume 0))
    exact Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_snd (μ := P.latMeasure) (ν := lonMeasure)).ae h)
  filter_upwards [h1,h2,h3] with x q1 q2 q3
  exact ⟨q1,q2.1,lt_of_le_of_ne q2.2.1 (Ne.symm q3),q2.2.2⟩

theorem inner_absolute {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) :
    (volume : Measure Coordinates).restrict P.inner ≪ P.coordMeasure (P.smoothFactor ℓ hℓ hT) := by
  refine Measure.AbsolutelyContinuous.trans ?_ (Measure.absolutelyContinuous_of_le (P.coord_lower hℓ hT))
  unfold inner boxMeasure angleMeasure
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict]
  have h1 : volume.restrict (Ioo 0 P.period) ≪ volume.restrict (Ico 0 P.period) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)
  have h2 : volume.restrict (Ioo 0 P.latLength) ≪ P.latMeasure := by
    unfold latMeasure weighted
    refine Measure.AbsolutelyContinuous.trans ?_ (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono Ioo_subset_Ico_self le_rfl))
    rw [restrict_withDensity measurableSet_Ioo]
    refine withDensity_absolutelyContinuous'
      (P.meridian_cont.measurable.ennreal_ofReal.aemeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hr := P.radius_pos
    have h3 : 0 < sin (s/P.R) := sin_pos_of_pos_of_lt_pi (div_pos hs.1 hr) ((div_lt_iff₀ hr).mpr hs.2)
    exact (ENNReal.ofReal_pos.mpr (mul_pos hr h3)).ne'
  have h3 : volume.restrict (Ioo 0 (2*π)) ≪ lonMeasure := by
    unfold lonMeasure weighted
    have h4 : (volume.withDensity fun _ : ℝ => (1:ℝ≥0∞)) = volume := withDensity_one
    simp only [ENNReal.ofReal_one,h4]
    exact Measure.absolutelyContinuous_of_le (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)
  exact h1.prod (h2.prod h3)

theorem point_continuous {x : Coordinates} (hx : x ∈ P.inner) : ContinuousAt (P.ringPoint a) x := by
  have hn := P.inner_open.mem_nhds hx
  have h1 : ContinuousAt P.clock x := by
    refine continuousAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    exact rep_eq (Ioo_subset_Ico_self hy.1)
  have h2 : ContinuousAt (fun y : Coordinates => P.orient a y.2) x := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_
    change ContinuousAt (fun y : Coordinates => P.R • P.direction a (0,y.2)) x
    have h3 : Continuous fun y : Coordinates => P.R • Spherical.dir (pole a) a.w v (y.2.1/P.R) y.2.2 :=
      ((Spherical.dir_cont (pole a) a.w v).comp
        ((continuous_snd.fst.div_const P.R).prodMk continuous_snd.snd)).const_smul P.R
    refine h3.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    rw [P.direction_dir]
    dsimp only
    rw [rep_eq (Ioo_subset_Ico_self hy.2.1),rep_eq (Ioo_subset_Ico_self hy.2.2)]
  exact h1.prodMk h2

/-- Continuity of one image in its first point, away from coinciding points. -/
theorem image_first {x : Coordinates} (hx : x ∈ P.inner) (m : ℤ) (z : Coordinates)
    (h : P.clock z + m*P.period ≠ P.clock x) : ContinuousAt (fun y => P.image a K m y z) x := by
  have h1 : (((P.ringPoint a z).1 + m*P.period,(P.ringPoint a z).2) : Cyl P.R) ≠ P.ringPoint a x := by
    intro he
    exact h (congrArg Prod.fst he)
  have h2 := K.away _ _ h1
  have h3 : ContinuousAt (fun y => K.C ((P.ringPoint a z).1 + m*P.period,(P.ringPoint a z).2) (P.ringPoint a y)) x :=
    ContinuousAt.comp h2 (P.point_continuous a hx)
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact K.sym _ _

theorem image_second {x : Coordinates} (hx : x ∈ P.inner) {m : ℤ} (hm : m ≠ 0) :
    ContinuousAt (fun y => P.image a K m x y) x := by
  have h : P.clock x + ((-m:ℤ):ℝ)*P.period ≠ P.clock x := by
    intro h
    have h1 : ((-m:ℤ):ℝ)*P.period = 0 := by linarith
    have h2 : ((-m:ℤ):ℝ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)
    exact mul_ne_zero h2 P.period_pos.ne' h1
  refine (P.image_first a K hx (-m) x h).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact P.image_symm a K m x y

theorem far_ne {m : ℤ} (hm : 2 ≤ |m|) (x z : Coordinates) : P.clock z + m*P.period ≠ P.clock x := by
  intro h
  have hx := P.clock_mem x
  have hz := P.clock_mem z
  have hT := P.period_pos
  have h1 : (2:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast hm
  have h2 : |(m:ℝ)| * P.period < P.period := by
    rw [← abs_of_pos hT,← abs_mul,abs_of_pos hT,show (m:ℝ)*P.period = P.clock x - P.clock z by linarith]
    rw [abs_lt]
    constructor <;> linarith [hx.1,hx.2,hz.1,hz.2]
  nlinarith

/-- A row paired with a fixed square integrable function is continuous. -/
theorem image_pair {x : Coordinates} (hx : x ∈ P.inner) {g : Coordinates → ℝ}
    (hg : MemLp g 2 P.boxMeasure) (m : ℤ) :
    ContinuousAt (fun y => ∫ z, g z * P.image a K m y z ∂P.boxMeasure) x := by
  let p := P.ringPoint a
  have hb (y : Coordinates) : ∫ z, (P.image a K m y z - P.image a K m x z)^2 ∂P.boxMeasure ≤
      ∫ q, (K.C (p y) q - K.C (p x) q)^2 ∂cylMeasure P.R := by
    let f : Cyl P.R → ℝ := fun q => (K.C (p y) q - K.C (p x) q)^2
    have hK (y) : MemLp (K.C (p y)) 2 (cylMeasure P.R) :=
      (memLp_two_iff_integrable_sq (K.meas _).aestronglyMeasurable).mpr (K.norm _).1
    have hf : Integrable f (cylMeasure P.R) := ((hK y).sub (hK x)).integrable_sq
    have hu := unfold_sum P.period_pos (σ := sphereMeasure P.R) hf
    have h1 := le_hasSum hu.2 m (fun k _ => integral_nonneg fun q => sq_nonneg _)
    refine le_trans (le_of_eq ?_) h1
    have hm : Measurable fun q : Cyl P.R => f (q.1+m*P.period,q.2) :=
      (((K.meas _).sub (K.meas _)).pow_const 2).comp ((measurable_fst.add_const _).prodMk measurable_snd)
    have h2 := integral_map (μ := P.boxMeasure) (P.point_measurable a).aemeasurable
      (f := fun q : Cyl P.R => f (q.1+m*P.period,q.2)) hm.aestronglyMeasurable
    rw [(P.point_preserving a).map_eq] at h2
    exact h2.symm
  have ht : Tendsto (fun y => √(∫ z, g z^2 ∂P.boxMeasure) *
      √(∫ q, (K.C (p y) q - K.C (p x) q)^2 ∂cylMeasure P.R)) (𝓝 x) (𝓝 0) := by
    have h1 := ((K.strong (p x)).comp (P.point_continuous a hx)).sqrt.const_mul
      (√(∫ z, g z^2 ∂P.boxMeasure))
    rwa [sqrt_zero,mul_zero] at h1
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) ht
  have h1 := P.image_row_mem a K m
  have i1 (y) : Integrable (fun z => g z * P.image a K m y z) P.boxMeasure := hg.integrable_mul (h1 y)
  rw [Real.dist_eq,← integral_sub (i1 y) (i1 x)]
  have h2 := PeriodicWeak.cauchy hg ((h1 y).sub (h1 x))
  refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hb y)) (sqrt_nonneg _)))
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply]
  ring

theorem per_pair {x : Coordinates} (hx : x ∈ P.inner) {g : Coordinates → ℝ}
    (hg : MemLp g 2 P.boxMeasure) :
    ContinuousAt (fun y => ∫ z, g z * P.per a K y z ∂P.boxMeasure) x := by
  let far := fun y z => ∑' m : ↥((near : Set ℤ)ᶜ), P.image a K m y z
  have hb : Summable fun m : ℤ => P.farBound * (1/(m:ℝ)^2) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  have hb' : Summable fun m : ↥((near : Set ℤ)ᶜ) => P.farBound * (1/((m:ℤ):ℝ)^2) := hb.subtype _
  have hfar (y z) : ‖far y z‖ ≤ ∑' m : ↥((near : Set ℤ)ᶜ), P.farBound * (1/((m:ℤ):ℝ)^2) :=
    tsum_of_norm_bounded hb'.hasSum fun m => by
      rw [Real.norm_of_nonneg (P.image_pos a K _ _ _)]
      exact P.image_far a K (near_mem m.2) y z
  have mfar (y) : Measurable (far y) :=
    Measurable.tsum fun m => (P.image_measurable a K m).comp measurable_prodMk_left
  have he (y z) : P.per a K y z = (∑ m ∈ near, P.image a K m y z) + far y z :=
    ((P.image_summable a K y z).sum_add_tsum_compl (s := near)).symm
  have hfl (y) : MemLp (far y) 2 P.boxMeasure :=
    MemLp.of_bound (mfar y).aestronglyMeasurable _ (ae_of_all _ (hfar y))
  have hs (y) : ∫ z, g z * P.per a K y z ∂P.boxMeasure =
      (∑ m ∈ near, ∫ z, g z * P.image a K m y z ∂P.boxMeasure) + ∫ z, g z * far y z ∂P.boxMeasure := by
    have h1 (m : ℤ) : Integrable (fun z => g z * P.image a K m y z) P.boxMeasure :=
      hg.integrable_mul (P.image_row_mem a K m y)
    have h2 : Integrable (fun z => g z * far y z) P.boxMeasure := hg.integrable_mul (hfl y)
    rw [← integral_finsetSum _ fun m _ => h1 m,← integral_add (integrable_finsetSum _ fun m _ => h1 m) h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [he,mul_add,Finset.mul_sum]
  simp only [hs]
  refine ContinuousAt.add (tendsto_finsetSum _ fun m _ => P.image_pair a K hx hg m) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖g z‖ * ∑' m : ↥((near : Set ℤ)ᶜ), P.farBound * (1/((m:ℤ):ℝ)^2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y => hg.aestronglyMeasurable.mul (mfar y).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ae_of_all _ fun z => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hfar y z) (norm_nonneg _)
  · exact ((hg.integrable one_le_two).norm).mul_const _
  · refine ae_of_all _ fun z => Tendsto.const_mul _ ?_
    refine tendsto_tsum_of_dominated_convergence hb' (fun m => ?_) (Eventually.of_forall fun y m => ?_)
    · exact P.image_first a K hx m z (P.far_ne (near_mem m.2) x z)
    · rw [Real.norm_of_nonneg (P.image_pos a K _ _ _)]
      exact P.image_far a K (near_mem m.2) y z

/-- The nonzero images as a function of the second point. -/
def others (x y : Coordinates) := ∑' m : ℤ, if m = 0 then 0 else P.image a K m x y

theorem others_continuous {x : Coordinates} (hx : x ∈ P.inner) :
    ContinuousAt (P.others a K x) x := by
  let b := fun m : ℤ => if m ∈ near then P.image a K m x x + 1 else P.farBound * (1/(m:ℝ)^2)
  have hb : Summable b := by
    refine (Finset.summable_compl_iff near).mp ?_
    have h : Summable fun m : ↥((near : Set ℤ)ᶜ) => P.farBound * (1/((m:ℤ):ℝ)^2) :=
      ((Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _).subtype _
    exact h.congr fun m => (ite_eq_right m.2).symm
  have hn : ∀ᶠ y in 𝓝 x, ∀ m ∈ near, m ≠ 0 → P.image a K m x y ≤ P.image a K m x x + 1 := by
    refine (Finset.eventually_all near).mpr fun m _ => ?_
    by_cases hm : m = 0
    · exact Eventually.of_forall fun y h => absurd hm h
    · filter_upwards [(P.image_second a K hx hm).eventually (gt_mem_nhds (lt_add_one _))] with y hy _
      exact hy.le
  refine tendsto_tsum_of_dominated_convergence hb (fun m => ?_) ?_
  · by_cases hm : m = 0
    · simp only [hm,ite_true]; exact tendsto_const_nhds
    · simp only [hm,ite_false]; exact P.image_second a K hx hm
  · filter_upwards [hn] with y hy m
    by_cases hm : m = 0
    · subst hm
      simp only [ite_true,norm_zero,b]
      split_ifs
      · linarith [P.image_pos a K 0 x x]
      · have := P.farBound_nonneg; positivity
    · simp only [hm,ite_false,b]
      rw [Real.norm_of_nonneg (P.image_pos a K _ _ _)]
      split_ifs with h
      · exact hy m h hm
      · exact P.image_far a K (near_mem h) x y

theorem others_self (x : Coordinates) : P.others a K x x = ∑' l, P.off l := by
  refine tsum_congr fun m => ?_
  unfold off
  split_ifs with h
  · rfl
  · exact P.image_trace a K h x

theorem per_others (x y : Coordinates) : P.per a K x y = P.image a K 0 x y + P.others a K x y :=
  (P.image_summable a K x y).tsum_eq_add_tsum_ite 0

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)

/-- The value on the diagonal. -/
def ringValue (x : Coordinates) :=
  (∫ z, P.shift (P.smoothFactor ℓ hℓ hT) z * (P.resolvent S (x,z) *
    P.perK a K (P.smoothFactor ℓ hℓ hT) x z) ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) +
    (∑' l, P.off l) / (P.smoothFactor ℓ hℓ hT).f (P.clock x)

theorem ringValue_measurable : Measurable (P.ringValue a K hℓ hT S) := by
  let F := P.smoothFactor ℓ hℓ hT
  have h : Measurable fun p : Coordinates × Coordinates => P.shift F p.2 *
      (P.resolvent S p * P.perK a K F p.1 p.2) :=
    ((P.shift_measurable F).comp measurable_snd).mul
      ((P.resolvent_measurable hℓ hT S).mul (P.perK_measurable a K F))
  have hf : Measurable fun x : Coordinates => F.f (P.clock x) :=
    (F.continuous.pow 2).measurable.comp P.clock_measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable.add (measurable_const.div hf)

include hS in
/-- The averages of the difference at the diagonal. -/
theorem ring_averages : HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) univ
    (fun x => P.resolvent S x - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x.1 x.2)
    (P.ringValue a K hℓ hT S) := by
  let F := P.smoothFactor ℓ hℓ hT
  let ν := P.coordMeasure F
  obtain ⟨M,hM0,hM⟩ := P.shift_bound hℓ hT
  have hθ := P.shift_measurable F
  have mG := P.resolvent_measurable hℓ hT S
  have hG : MemLp (P.resolvent S) 2 (ν.prod ν) := Zonal.resolvent_mem P hℓ hT S hS
  have h1 : ∀ᵐ x ∂ν, MemLp (fun z => P.resolvent S (x,z)) 2 ν := by
    have h2 := (memLp_two_iff_integrable_sq mG.aestronglyMeasurable).mp hG
    filter_upwards [h2.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq (mG.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx
  have h2 := Measure.ae_ae_of_ae_prod (P.limit_identity a K hℓ hT S hS)
  filter_upwards [P.inner_full F,h1,h2] with x hx q1 q2
  intro _
  have hu (t) : 1 ≤ F.u t ∧ F.u t ≤ 5 := P.root_one hℓ hT t
  have hclock := (P.point_continuous a hx).fst
  have huc : ContinuousAt (fun y => F.u (P.clock y)) x := ContinuousAt.comp F.continuous.continuousAt hclock
  let g := fun z => P.resolvent S (x,z) * P.shift F z * (F.f (P.clock z)^3/F.u (P.clock z))
  have hg : MemLp g 2 P.boxMeasure := by
    have h3 := q1.mono_measure (P.coord_lower hℓ hT)
    have hw : Measurable fun z => P.shift F z * (F.f (P.clock z)^3/F.u (P.clock z)) :=
      hθ.mul ((((F.continuous.pow 2).pow 3).measurable.comp P.clock_measurable).div
        (F.continuous.measurable.comp P.clock_measurable))
    refine (h3.const_mul (M*25^3)).of_le ?_ (ae_of_all _ fun z => ?_)
    · refine ((mG.comp measurable_prodMk_left).mul hθ |>.mul ?_).aestronglyMeasurable
      exact (((F.continuous.pow 2).pow 3).measurable.comp P.clock_measurable).div
        (F.continuous.measurable.comp P.clock_measurable)
    · have hq := hu (P.clock z)
      have hf := P.smooth_bounds hℓ hT (P.clock z)
      have hf0 : 0 ≤ F.f (P.clock z) := (F.positive _).le
      have h4 : |F.f (P.clock z)^3/F.u (P.clock z)| ≤ 25^3 := by
        rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
        exact (div_le_self (by positivity) hq.1).trans (pow_le_pow_left₀ hf0 hf.2 3)
      simp only [g,Real.norm_eq_abs,abs_mul,abs_of_nonneg hM0]
      rw [abs_of_nonneg (show (0:ℝ) ≤ 25^3 by norm_num)]
      calc
        _ = |P.shift F z| * |F.f (P.clock z)^3/F.u (P.clock z)| * |P.resolvent S (x,z)| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (hM z) h4 (abs_nonneg _) hM0) (abs_nonneg _)
  let c := fun y => (∫ z, g z * P.per a K y z ∂P.boxMeasure) / F.u (P.clock y)
  have ec (y) : comp ν (weigh (P.resolvent S) (P.shift F))
      (fun p : Coordinates × Coordinates => P.perK a K F p.1 p.2) (x,y) = c y := by
    change ∫ z, P.resolvent S (x,z) * P.shift F z * P.perK a K F z y ∂P.coordMeasure F = _
    rw [coord_integral]
    simp only [c]
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [P.perK_symm,perK]
    have := (hu (P.clock y)).1
    have := (hu (P.clock z)).1
    simp only [g]
    field_simp
  let h := fun y => c y + P.others a K x y / (F.u (P.clock x) * F.u (P.clock y))
  have hpos (y) : 0 < F.u (P.clock y) := F.pos _
  have hc : ContinuousAt h x :=
    ((P.per_pair a K hx hg).div huc (hpos x).ne').add
      ((P.others_continuous a K hx).div (continuousAt_const.mul huc) (mul_pos (hpos x) (hpos x)).ne')
  have hv : h x = P.ringValue a K hℓ hT S x := by
    simp only [h,ringValue]
    congr 1
    · rw [← ec]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change P.resolvent S (x,z) * P.shift F z * P.perK a K F z x = _
      rw [P.perK_symm]
      ring
    · rw [P.others_self,← sq]
      rfl
  have mh : Measurable h := by
    have hum : Measurable fun y => F.u (P.clock y) := F.continuous.measurable.comp P.clock_measurable
    have m1 : Measurable c := by
      have h5 := (comp_meas (μ := ν) (weigh_meas mG hθ) (P.perK_measurable a K F)).comp
        (measurable_prodMk_left (x := x))
      have h6 : c = fun y => comp ν (weigh (P.resolvent S) (P.shift F))
          (fun p : Coordinates × Coordinates => P.perK a K F p.1 p.2) (x,y) := funext fun y => (ec y).symm
      rw [h6]
      exact h5
    have m2 : Measurable (P.others a K x) := by
      refine Measurable.tsum fun m => ?_
      by_cases hm : m = 0
      · simp only [hm,ite_true]; exact measurable_const
      · simp only [hm,ite_false]; exact (P.image_measurable a K m).comp measurable_prodMk_left
    exact m1.add (m2.div (measurable_const.mul hum))
  have hae : ∀ᵐ y ∂(volume : Measure Coordinates).restrict P.inner,
      P.resolvent S (x,y) - P.ringPair a F K x y = h y := by
    filter_upwards [(P.inner_absolute hℓ hT).ae_le q2] with y hy
    have h6 : P.resolvent S (x,y) - P.perK a K F x y = c y := hy.trans (ec y)
    have h7 : P.ringPair a F K x y = P.image a K 0 x y / (F.u (P.clock x) * F.u (P.clock y)) := by
      unfold ringPair
      congr 1
      change √(F.u (P.clock x)^2 * F.u (P.clock y)^2) = _
      rw [← mul_pow,sqrt_sq (mul_pos (hpos _) (hpos _)).le]
    rw [h7]
    simp only [h]
    rw [← h6,perK,P.per_others,add_div]
    ring
  rw [← hv]
  refine (ring_average_limit' (μ := volume) (fun r hr => (Metric.measure_ball_pos _ _ hr).ne')
    ⟨1,one_pos,measure_ball_lt_top.ne⟩ mh hc).congr' ?_
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp P.inner_open x hx
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine (setAverage_congr_fun Metric.isOpen_ball.measurableSet ?_).symm
  have h8 := (ae_restrict_iff' P.inner_open.measurableSet).mp hae
  filter_upwards [h8] with y hy hyb
  exact hy (hball (Metric.ball_subset_ball hr.2.le hyb))

end Ordered.Charts.Physical
end
