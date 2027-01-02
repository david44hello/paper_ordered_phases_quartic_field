-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingFunction

/-! Strong convergence of every single time image. At fixed times the images are functions of the spherical operators. A uniform bound in a higher exponent, from the full resolvent of the product graph, allows to integrate over the times. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular RingModes AxisCells Square RingScalar

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem line_abs (e w t : ℝ) : Longitude.line e w t = Longitude.line e w |t| := by
  unfold Longitude.line Longitude.profile
  rw [abs_abs]

theorem green_abs (w t : ℝ) : lineGreenKernel w t = lineGreenKernel w |t| := by
  unfold lineGreenKernel
  rw [abs_abs]

section Bound
variable {n m N : ℕ} [NeZero n] [NeZero m] [NeZero N]

theorem image_le (hn : 2 ≤ n) (hN2 : 2 ≤ N) (l : ℤ) (x y : RingSites n m N) :
    P.ringImage n m N l x y ≤ (P.ring_valid n m N).C x y :=
  le_hasSum (P.image_periodic hn hN2 m x y) l fun k _ => P.image_nonneg hn m N k x y

/-- The higher exponent bound for one image. -/
theorem image_higher : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (n m N : ℕ) [NeZero n] [NeZero m] [NeZero N],
    2 ≤ n → 2 ≤ N → ∀ l : ℤ,
    let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    let Q := P.partition hℓ hT n m N
    eLpNorm (fun p : Coordinates × Coordinates => P.ringImage n m N l (Q.site p.1) (Q.site p.2))
      (ENNReal.ofReal ((8:ℝ)/3)) (ν.prod ν) ≤ B := by
  let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
  let A := 24*(3*(4*16*Latitude.spatialConstant))^((5:ℝ)/3)
  refine ⟨ENNReal.ofReal ((ν.real univ * (25^3*(25^3*A)))^((8:ℝ)/3)⁻¹),ENNReal.ofReal_ne_top,?_⟩
  intro n m N _ _ _ hn hN2 l ν Q
  let U := fun x y => P.ringImage n m N l x y
  have hU (x y) : 0 ≤ U x y := P.image_nonneg hn m N l x y
  rw [(Q.pair_mem U _).eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness),
    ENNReal.toReal_ofReal (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  refine Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) ?_ (by positivity)
  simp only [Real.norm_eq_abs,abs_of_nonneg (hU _ _)]
  refine Q.integral_bound (by norm_num) (fun i => (P.partition_bounds hℓ hT i).1)
    (fun i j => U i j^((8:ℝ)/3)) (fun i j => Real.rpow_nonneg (hU i j) _) fun i => ?_
  have h := Thermal.freeResolvent_row_L8_3 (P.ring_markov hn hN2 m) (v := 1) le_rfl i
  rw [(P.ring_valid n m N).resolvent_eq (P.ring_markov hn hN2 m)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 25^3))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hf := P.smooth_bounds hℓ hT (P.instant j.1)
  have hf0 : 0 ≤ (P.smoothFactor ℓ hℓ hT).f (P.instant j.1) := by linarith [hf.1]
  have hw := (P.ring_valid n m N).pos j
  have h1 := Real.rpow_le_rpow (hU i j) (P.image_le hn hN2 l i j) (by norm_num : (0:ℝ) ≤ 8/3)
  have h0 := Real.rpow_nonneg (hU i j) ((8:ℝ)/3)
  change (P.smoothFactor ℓ hℓ hT).f (P.instant j.1)^3 * (P.ring n m N).w j * _ ≤ _
  have h2 := pow_le_pow_left₀ hf0 hf.2 3
  rw [mul_assoc]
  exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hw.le) (by positivity) (by norm_num)

end Bound

/-- The displacement in physical units. -/
theorem raw_step {n m N : ℕ} [NeZero N] (x y : RingSites n m N) (l : ℤ) :
    (raw x y l : ℝ) * (P.period/N) = P.instant y.1 - P.instant x.1 + l*P.period := by
  have h := P.step_total N
  unfold raw instant
  push_cast
  linear_combination (l:ℝ) * h

/-- One row of the resolvent at a fixed positive time distance, on the box. -/
theorem slice_acts (s t : ℝ) (h : t ≠ s) : Spectral.Acts (P.ringFrame a K)
    (fun w : Angles × Angles => K.C (s,P.orient a w.1) (t,P.orient a w.2))
    (fun k => lineGreenKernel (cylinderFreq P.R k.1) (t-s)) := by
  refine ae_of_all _ fun z => ⟨?_,fun k => ?_⟩
  · exact (K.row_lp (s,P.orient a z) h).comp_measurePreserving (P.orient_preserving a)
  · have h1 := K.modes_all (s,P.orient a z) h k.1 k.2
    refine Eq.trans ?_ h1
    have h2 := integral_map (μ := P.angleMeasure) (P.orient_measurable a).aemeasurable
      (f := fun y => K.C (s,P.orient a z) (t,y) * K.H.Y k.1 y k.2)
      (((K.row_cont (s,P.orient a z) h).measurable.mul
        (K.continuous k.1 k.2).measurable).aestronglyMeasurable)
    rw [(P.orient_preserving a).map_eq] at h2
    exact h2.symm

theorem slice_measurable (s t : ℝ) :
    Measurable (fun w : Angles × Angles => K.C (s,P.orient a w.1) (t,P.orient a w.2)) :=
  K.joint.comp ((measurable_const.prodMk ((P.orient_measurable a).comp measurable_fst)).prodMk
    (measurable_const.prodMk ((P.orient_measurable a).comp measurable_snd)))

theorem slice_mem (s t : ℝ) (h : t ≠ s) :
    MemLp (fun w : Angles × Angles => K.C (s,P.orient a w.1) (t,P.orient a w.2)) 2
      (P.angleMeasure.prod P.angleMeasure) := by
  refine MemLp.of_bound (P.slice_measurable a K s t).aestronglyMeasurable
    (48/|t-s|^3 * Resolution.total P.R) (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (K.positive _ _)]
  exact K.resolvent_far (s,P.orient a w.1) h _

variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)
include hS hn hn' hm hN

theorem step_limit : Tendsto (fun r => P.period/(N r)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)

include hN2

/-- Fixed times. -/
theorem slice_strong {s t : ℕ → ℝ} {τ : ℝ} (hτ : τ ≠ 0) (ht : Tendsto t atTop (𝓝 τ)) :
    ∀ {F : Angles × Angles → ℝ}, Measurable F →
    MemLp F 2 (P.angleMeasure.prod P.angleMeasure) →
    Spectral.Acts (P.ringFrame a K) F (fun k => lineGreenKernel (cylinderFreq P.R k.1) τ) →
    Strong (P.angleMeasure.prod P.angleMeasure) 2
      (P.specAt hn (m := m) fun r w => Longitude.line (P.period/(N r)) w (t r)) F := by
  intro F hF hF2 hA
  have h0 : 0 < |τ| := abs_pos.mpr hτ
  refine P.function_strong a K hℓ hT S hS hn hn' hm hN hN2 (g := fun w => lineGreenKernel w τ)
    (L := cap |τ|) (cap_pos h0).le (fun u w hu hw => ?_) (fun w hw => ?_) (fun δ hδ => ?_) hF hF2 hA
  · rw [green_abs u,green_abs w]
    exact green_compare h0 hu hw
  · rw [green_abs w]
    exact weight_bound h0 hw (green_pos _ (by linarith)).le (green_cube h0 hw)
  · filter_upwards [line_uniform (fun r => P.step_pos (N r))
      (P.step_limit hℓ hT S hS hn hn' hm hN) h0 ht.abs hδ] with r hr w hw
    rw [line_abs,green_abs w]
    refine le_trans ?_ (hr w hw)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (by norm_num)) (abs_nonneg _)

omit hN2 in
theorem tick_limit (s : ℝ) (hs : s ∈ Ico 0 P.period) :
    Tendsto (fun r => P.instant (tick P.period (N r) s)) atTop (𝓝 s) := by
  have h := P.sampled_time (n' := n) (m' := m) hN (s,0,0)
  change Tendsto _ _ (𝓝 (rep P.period s)) at h
  rwa [rep_eq hs] at h

/-- (ii) for each image, on grids with at least two time steps. -/
theorem image_strong_two (l : ℤ) :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong (μ.prod μ) 2 (Cells.kernel (fun r => P.partition hℓ hT (n r) (m r) (N r))
      fun r => P.ringImage (n r) (m r) (N r) l) (fun x => P.image a K l x.1 x.2) := by
  intro ν
  let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
  let U := fun r => Cells.kernel Q (fun r => P.ringImage (n r) (m r) (N r) l) r
  let J := fun x : Coordinates × Coordinates => P.image a K l x.1 x.2
  have mU (r) : Measurable (U r) := (Q r).measurable_pair _
  have mJ : Measurable J := P.image_measurable a K l
  have hbox : TendstoInMeasure (P.boxMeasure.prod P.boxMeasure) U atTop J := by
    intro ε hε
    let A := fun r => {p : Coordinates × Coordinates | ε ≤ edist (U r p) (J p)}
    have hA (r) : MeasurableSet (A r) := measurableSet_le measurable_const ((mU r).edist mJ)
    let φ := fun r (q : ℝ × ℝ) => (P.angleMeasure.prod P.angleMeasure) {w | join q w ∈ A r}
    have hmA (r) : MeasurableSet {q : (ℝ × ℝ) × (Angles × Angles) | join q.1 q.2 ∈ A r} :=
      join_measurable (hA r)
    have he (r) : (P.boxMeasure.prod P.boxMeasure) (A r) =
        ∫⁻ q, φ r q ∂P.timeMeasure.prod P.timeMeasure := by
      rw [← lintegral_indicator_one (hA r),← P.join_lintegral _ (measurable_one.indicator (hA r))]
      have h1 : Measurable fun q : (Angles × Angles) × (ℝ × ℝ) =>
          (A r).indicator (1 : Coordinates × Coordinates → ℝ≥0∞) (join q.2 q.1) :=
        (measurable_one.indicator (hA r)).comp (join_measurable.comp measurable_swap)
      rw [lintegral_lintegral_swap h1.aemeasurable]
      refine lintegral_congr fun q => ?_
      have h2 : MeasurableSet {w | join q w ∈ A r} := measurable_prodMk_left (hmA r)
      exact lintegral_indicator_one h2
    have hφ (r) : Measurable (φ r) := measurable_measure_prodMk_left (hmA r)
    have hlim : ∀ᵐ q ∂P.timeMeasure.prod P.timeMeasure, Tendsto (fun r => φ r q) atTop (𝓝 0) := by
      have h1 : ∀ᵐ q : ℝ × ℝ ∂P.timeMeasure.prod P.timeMeasure, q.1 ∈ Ico 0 P.period :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
      have h2 : ∀ᵐ q : ℝ × ℝ ∂P.timeMeasure.prod P.timeMeasure, q.2 ∈ Ico 0 P.period :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
      have h3 : ∀ᵐ q : ℝ × ℝ ∂P.timeMeasure.prod P.timeMeasure, q.2 + l*P.period ≠ q.1 := by
        have hs : MeasurableSet {q : ℝ × ℝ | q.2 + l*P.period ≠ q.1} :=
          (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
        rw [Measure.ae_prod_iff_ae_ae hs]
        refine ae_of_all _ fun s => ?_
        have h4 : ∀ᵐ t ∂P.timeMeasure, t ≠ s - l*P.period :=
          ae_restrict_of_ae (Measure.ae_ne volume _)
        filter_upwards [h4] with t ht h5
        exact ht (by linarith)
      filter_upwards [h1,h2,h3] with q q1 q2 q3
      let τ := q.2 + l*P.period - q.1
      have hτ : τ ≠ 0 := sub_ne_zero.mpr q3
      let t := fun r => P.instant (tick P.period (N r) q.2) - P.instant (tick P.period (N r) q.1) +
        l*P.period
      have ht : Tendsto t atTop (𝓝 τ) := by
        have := ((P.tick_limit hℓ hT S hS hn hn' hm hN q.2 q2).sub
          (P.tick_limit hℓ hT S hS hn hn' hm hN q.1 q1)).add_const (l*P.period)
        rwa [show q.2 - q.1 + l*P.period = τ by simp only [τ]; ring] at this
      have h5 := P.slice_strong a K hℓ hT S hS hn hn' hm hN hN2 (s := t) hτ ht
        (P.slice_measurable a K q.1 (q.2+l*P.period)) (P.slice_mem a K q.1 _ q3)
        (P.slice_acts a K q.1 _ q3)
      have h6 := (h5.conv (by norm_num)).lim ε hε
      refine h6.congr fun r => ?_
      congr 1
      ext w
      have e1 : U r (join q w) = P.specAt hn (m := m)
          (fun r w => Longitude.line (P.period/(N r)) w (t r)) r w := by
        change P.ringImage (n r) (m r) (N r) l (tick P.period (N r) q.1,P.cell (n r) (m r) w.1)
          (tick P.period (N r) q.2,P.cell (n r) (m r) w.2) = _
        rw [P.ringImage_spectral (hn r),P.raw_step]
        rfl
      have e2 : J (join q w) = K.C (q.1,P.orient a w.1) (q.2+l*P.period,P.orient a w.2) := by
        change K.C (rep P.period q.1,P.orient a w.1) (rep P.period q.2+l*P.period,P.orient a w.2) = _
        rw [rep_eq q1,rep_eq q2]
      change ε ≤ edist _ _ ↔ ε ≤ edist (U r (join q w)) (J (join q w))
      rw [e1,e2]
    simp only [A] at he
    have hz := tendsto_lintegral_of_dominated_convergence (μ := P.timeMeasure.prod P.timeMeasure)
      (F := φ) (f := fun _ => 0) (fun _ => (P.angleMeasure.prod P.angleMeasure) univ) hφ
      (fun r => ae_of_all _ fun q => measure_mono (subset_univ _))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hlim
    rw [lintegral_zero] at hz
    exact hz.congr fun r => (he r).symm
  have hconv : Converges (ν.prod ν) U J := by
    refine ⟨mU,fun ε hε => ?_⟩
    have h1 := Measure.prod_mono (P.coord_upper hℓ hT) (P.coord_upper hℓ hT)
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (25^3)*ENNReal.ofReal (25^3))
      (hbox ε hε) (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun r => h1 _
  obtain ⟨B,hB,hb⟩ := P.image_higher hℓ hT
  refine Strong.two_of_higher hconv (p := ENNReal.ofReal ((8:ℝ)/3)) ?_ ?_ hB
    fun r => hb (n r) (m r) (N r) (hn r) (hN2 r) l
  · rw [← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal; norm_num
  · rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num

omit hN2 in
/-- (ii) for each image. -/
theorem image_strong (l : ℤ) :
    let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Strong (μ.prod μ) 2 (Cells.kernel (fun r => P.partition hℓ hT (n r) (m r) (N r))
      fun r => P.ringImage (n r) (m r) (N r) l) (fun x => P.image a K l x.1 x.2) := by
  intro ν
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 2))
  have h := P.image_strong_two a K hℓ hT S hS (n := fun r => n (r+k)) (m := fun r => m (r+k))
    (N := fun r => N (r+k)) (fun r => hn _) ((tendsto_add_atTop_iff_nat k).mpr hn')
    ((tendsto_add_atTop_iff_nat k).mpr hm) ((tendsto_add_atTop_iff_nat k).mpr hN)
    (fun r => hk _ (by omega)) l
  exact ⟨fun r => (P.partition hℓ hT (n r) (m r) (N r)).measurable_pair _,
    fun r => (P.partition hℓ hT (n r) (m r) (N r)).pair_mem _ _,h.limit,
    (tendsto_add_atTop_iff_nat k).mp h.norm⟩

end Ordered.Charts.Physical
end
