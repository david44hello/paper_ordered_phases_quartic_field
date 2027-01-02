-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingStrong
public import Ordered.Proofs.LatitudeGeoRingMesh

/-! The average over both times is a contraction in the Hilbert-Schmidt norm. It takes the product resolvents to the spherical resolvents. So these converge, and with them all functions which are Lipschitz relative to 1/ω². -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature RingModes AxisCells Square

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)

def timeMeasure : Measure ℝ := volume.restrict (Ico 0 P.period)
instance : IsFiniteMeasure P.timeMeasure := by unfold timeMeasure; infer_instance

/-- Two points of the box from two times and two angles. -/
def join (r : ℝ × ℝ) (w : Angles × Angles) : Coordinates × Coordinates := ((r.1,w.1),(r.2,w.2))

theorem join_measurable : Measurable (fun q : (ℝ × ℝ) × (Angles × Angles) => join q.1 q.2) := by
  unfold join
  fun_prop

theorem join_lintegral (f : Coordinates × Coordinates → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, ∫⁻ r, f (join r w) ∂P.timeMeasure.prod P.timeMeasure ∂P.angleMeasure.prod P.angleMeasure =
      ∫⁻ p, f p ∂P.boxMeasure.prod P.boxMeasure := by
  have h0 : Measurable fun q : (ℝ × ℝ) × (Angles × Angles) => f (join q.1 q.2) :=
    hf.comp join_measurable
  have h0' : Measurable fun q : (Angles × Angles) × (ℝ × ℝ) => f (join q.2 q.1) :=
    h0.comp measurable_swap
  rw [lintegral_lintegral_swap h0'.aemeasurable,lintegral_prod _ hf.aemeasurable]
  rw [lintegral_prod _ (h0.lintegral_prod_right').aemeasurable]
  have h3 : Measurable fun x : Coordinates => ∫⁻ y, f (x,y) ∂P.boxMeasure := hf.lintegral_prod_right'
  change _ = ∫⁻ x, _ ∂P.timeMeasure.prod P.angleMeasure
  rw [lintegral_prod _ h3.aemeasurable]
  refine lintegral_congr fun s => ?_
  have h1 (s' : ℝ) : ∫⁻ w, f (join (s,s') w) ∂P.angleMeasure.prod P.angleMeasure =
      ∫⁻ z, ∫⁻ z', f ((s,z),(s',z')) ∂P.angleMeasure ∂P.angleMeasure :=
    lintegral_prod _ (h0.comp measurable_prodMk_left).aemeasurable
  simp only [h1]
  have h4 : Measurable fun q : (ℝ × Angles) × Angles => f ((s,q.1.2),(q.1.1,q.2)) :=
    hf.comp (by fun_prop)
  rw [lintegral_lintegral_swap (h4.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun z => ?_
  change _ = ∫⁻ y, f ((s,z),y) ∂P.timeMeasure.prod P.angleMeasure
  exact (lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable).symm

def mean (H : Coordinates × Coordinates → ℝ) (w : Angles × Angles) :=
  ∫ r, H (join r w) ∂P.timeMeasure.prod P.timeMeasure

theorem mean_measurable {H : Coordinates × Coordinates → ℝ} (hH : Measurable H) :
    Measurable (P.mean H) := by
  have h : Measurable fun q : (Angles × Angles) × (ℝ × ℝ) => H (join q.2 q.1) :=
    hH.comp (join_measurable.comp measurable_swap)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem square_mean {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ≥0∞)
    (hf : Measurable f) : (∫⁻ x, f x ∂μ)^2 ≤ μ univ * ∫⁻ x, f x^2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩)
    (f := fun _ => 1) (g := f) aemeasurable_const hf.aemeasurable
  have h2 := pow_le_pow_left₀ zero_le h 2
  have hh (x : ℝ≥0∞) : (x^(1/(2:ℝ)))^2 = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow,hh,hh] at h2
  simpa using h2

/-- The average is bounded in the square norm. -/
theorem mean_norm {H : Coordinates × Coordinates → ℝ} (hH : Measurable H) :
    ∫⁻ w, ‖P.mean H w‖ₑ^2 ∂P.angleMeasure.prod P.angleMeasure ≤
      (P.timeMeasure.prod P.timeMeasure) univ *
        ∫⁻ p, ‖H p‖ₑ^2 ∂P.boxMeasure.prod P.boxMeasure := by
  rw [← P.join_lintegral _ (hH.eNorm.pow_const 2)]
  have h0 : Measurable fun q : (Angles × Angles) × (ℝ × ℝ) => ‖H (join q.2 q.1)‖ₑ^2 :=
    (hH.comp (join_measurable.comp measurable_swap)).eNorm.pow_const 2
  rw [← lintegral_const_mul _ h0.lintegral_prod_right']
  refine lintegral_mono fun w => ?_
  refine (pow_le_pow_left₀ zero_le (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
  exact square_mean _ _ ((hH.comp (join_measurable.comp measurable_prodMk_right)).eNorm)

theorem mean_sub {H G : Coordinates × Coordinates → ℝ} (hH : Measurable H) (hG : Measurable G)
    (h1 : MemLp H 2 (P.boxMeasure.prod P.boxMeasure))
    (h2 : MemLp G 2 (P.boxMeasure.prod P.boxMeasure)) :
    P.mean H - P.mean G =ᵐ[P.angleMeasure.prod P.angleMeasure] P.mean (H-G) := by
  have hi {H : Coordinates × Coordinates → ℝ} (hH : Measurable H)
      (h1 : MemLp H 2 (P.boxMeasure.prod P.boxMeasure)) :
      ∀ᵐ w ∂P.angleMeasure.prod P.angleMeasure,
        Integrable (fun r => H (join r w)) (P.timeMeasure.prod P.timeMeasure) := by
    have h3 := P.join_lintegral _ hH.eNorm
    have h4 : (∫⁻ p, ‖H p‖ₑ ∂P.boxMeasure.prod P.boxMeasure) < ∞ :=
      (h1.integrable one_le_two).hasFiniteIntegral
    rw [← h3] at h4
    have h0 : Measurable fun q : (Angles × Angles) × (ℝ × ℝ) => ‖H (join q.2 q.1)‖ₑ :=
      (hH.comp (join_measurable.comp measurable_swap)).eNorm
    filter_upwards [ae_lt_top h0.lintegral_prod_right' h4.ne] with w hw
    exact ⟨(hH.comp (join_measurable.comp measurable_prodMk_right)).aestronglyMeasurable,hw⟩
  filter_upwards [hi hH h1,hi hG h2] with w p q
  exact (integral_sub p q).symm

section Discrete
variable {n m N : ℕ} [NeZero n] [NeZero m] [NeZero N]

def timeCells (N : ℕ) [NeZero N] : Cells P.timeMeasure (CircleHeat.mesh N (P.period/N)) where
  site := tick P.period N
  density _ := 1
  measurable := tick_measurable _ _
  mass i := by
    rw [one_mul,timeMeasure,measureReal_restrict_apply (tick_measurable _ _ _),tick_length P.period_pos]
    rfl

/-- The average of the product resolvent over both times. -/
theorem mean_ring (hn : 2 ≤ n) (w : Angles × Angles) :
    P.mean (fun p => (P.ring_valid n m N).C (P.label n m N p.1) (P.label n m N p.2)) w =
      Spectral.spec (P.ringSystem hn m)
        (fun α => P.period * (1/(frequency P.radius_pos hn α)^2)) w := by
  have hb := ((P.timeCells N).pair_mem (fun s t => (P.ring_valid n m N).C (s,P.cell n m w.1)
    (t,P.cell n m w.2)) 1)
  have hi : Integrable (fun r : ℝ × ℝ => (P.ring_valid n m N).C (P.label n m N (r.1,w.1))
      (P.label n m N (r.2,w.2))) (P.timeMeasure.prod P.timeMeasure) := memLp_one_iff_integrable.mp hb
  unfold mean join
  rw [integral_prod _ hi]
  have h1 (s : ℝ) : ∫ t, (P.ring_valid n m N).C (P.label n m N (s,w.1)) (P.label n m N (t,w.2))
      ∂P.timeMeasure = spectral P.radius_pos hn (fun w => 1/w^2) (P.cell n m w.1) (P.cell n m w.2) := by
    rw [← P.ring_average hn m N (tick P.period N s)]
    have h2 := (P.timeCells N).sum_eq fun t => (P.ring_valid n m N).C
      (tick P.period N s,P.cell n m w.1) (t,P.cell n m w.2)
    simp only [timeCells,one_mul] at h2
    exact h2
  simp only [h1]
  have hv : P.timeMeasure.real univ = P.period := by
    rw [timeMeasure,measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Ico_of_le
      P.period_pos.le,sub_zero]
  rw [integral_const,hv,smul_eq_mul]
  unfold spectral Spectral.spec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change _ = P.period * (1/(frequency P.radius_pos hn α)^2) *
    vector P.radius_pos hn α (P.cell n m w.1) * vector P.radius_pos hn α (P.cell n m w.2)
  ring

end Discrete

def meanPer := P.mean fun p => P.per a K p.1 p.2

/-- The average of the line kernel acts on harmonics by the inverse square frequency. -/
theorem mean_acts : Spectral.Acts (P.ringFrame a K) (P.meanPer a K)
    (fun k => P.period * (1/(cylinderFreq P.R k.1)^2)) := by
  let H := fun p : Coordinates × Coordinates => P.per a K p.1 p.2
  have mH : Measurable H := P.per_measurable a K
  have hH : MemLp H 2 (P.boxMeasure.prod P.boxMeasure) := P.per_mem a K
  have hL : MemLp (P.meanPer a K) 2 (P.angleMeasure.prod P.angleMeasure) := by
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ?_
    have h := (P.mean_norm mH).trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) (square_finite mH hH))
    rw [← square_norm (P.mean_measurable mH)] at h
    by_contra hc
    rw [not_lt,top_le_iff] at hc
    rw [show eLpNorm (P.mean H) 2 (P.angleMeasure.prod P.angleMeasure) = ∞ from hc] at h
    simp at h
  have h1 : ∀ᵐ z ∂P.angleMeasure, MemLp (fun z' => P.meanPer a K (z,z')) 2 P.angleMeasure := by
    have h2 := (memLp_two_iff_integrable_sq (P.mean_measurable mH).aestronglyMeasurable).mp hL
    filter_upwards [h2.prod_right_ae] with z hz
    exact (memLp_two_iff_integrable_sq
      ((P.mean_measurable mH).comp measurable_prodMk_left).aestronglyMeasurable).mpr hz
  have hM : Measurable fun q : Angles × (ℝ × ℝ) × Angles => H ((q.2.1.1,q.1),(q.2.1.2,q.2.2)) :=
    mH.comp (by fun_prop)
  have h3 : ∀ᵐ z ∂P.angleMeasure, Integrable (fun q : (ℝ × ℝ) × Angles =>
      H ((q.1.1,z),(q.1.2,q.2))^2) ((P.timeMeasure.prod P.timeMeasure).prod P.angleMeasure) := by
    have h4 : (∫⁻ z, ∫⁻ q : (ℝ × ℝ) × Angles, ‖H ((q.1.1,z),(q.1.2,q.2))^2‖ₑ
        ∂(P.timeMeasure.prod P.timeMeasure).prod P.angleMeasure ∂P.angleMeasure) < ∞ := by
      have h5 := P.join_lintegral _ (mH.pow_const 2).eNorm
      have h6 : (∫⁻ p, ‖H p^2‖ₑ ∂P.boxMeasure.prod P.boxMeasure) < ∞ := hH.integrable_sq.hasFiniteIntegral
      rw [← h5] at h6
      refine lt_of_le_of_lt (le_of_eq ?_) h6
      have h7 : Measurable fun q : (Angles × Angles) × (ℝ × ℝ) => ‖H (join q.2 q.1)^2‖ₑ :=
        ((mH.comp (join_measurable.comp measurable_swap)).pow_const 2).eNorm
      rw [lintegral_prod _ h7.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun z => ?_
      exact lintegral_prod_symm _
        (((hM.comp measurable_prodMk_left).pow_const 2).eNorm).aemeasurable
    filter_upwards [ae_lt_top ((hM.pow_const 2).eNorm.lintegral_prod_right') h4.ne] with z hz
    exact ⟨((hM.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable,hz⟩
  filter_upwards [h1,h3] with z hz hz'
  refine ⟨hz,fun k => ?_⟩
  let Y := fun z' => K.H.Y k.1 (P.orient a z') k.2
  have hY : MemLp Y 2 P.angleMeasure := (P.ringFrame a K).lp k
  have hw : 0 < cylinderFreq P.R k.1 := cylinderFreq_pos _ _
  have h8 (s : ℝ) : ∫ y, P.per a K (s,z) y * Y y.2 ∂P.boxMeasure =
      1/(cylinderFreq P.R k.1)^2 * Y z := by
    have h9 := P.per_inverts a K (η := fun _ => 1) (η₁ := fun _ => 0) (η₂ := fun _ => 0)
      (fun t => hasDerivAt_const _ _) (fun t => hasDerivAt_const _ _) continuous_const
      (fun _ => rfl) k.1 k.2 (s,z)
    have h10 : ∫ y, P.per a K (s,z) y * (K.H.Y k.1 (P.orient a y.2) k.2 *
        (cylinderFreq P.R k.1^2 * 1 - 0)) ∂P.boxMeasure =
        cylinderFreq P.R k.1^2 * ∫ y, P.per a K (s,z) y * Y y.2 ∂P.boxMeasure := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by simp only [Y]; ring)
    rw [h10,mul_one] at h9
    change _ = Y z at h9
    rw [← h9]
    field_simp
  have hm : Measurable fun q : (ℝ × ℝ) × Angles => H ((q.1.1,z),(q.1.2,q.2)) :=
    hM.comp measurable_prodMk_left
  have hl : MemLp (fun q : (ℝ × ℝ) × Angles => H ((q.1.1,z),(q.1.2,q.2))) 2
      ((P.timeMeasure.prod P.timeMeasure).prod P.angleMeasure) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hz'
  have hi : Integrable (fun q : (ℝ × ℝ) × Angles => H ((q.1.1,z),(q.1.2,q.2)) * Y q.2)
      ((P.timeMeasure.prod P.timeMeasure).prod P.angleMeasure) :=
    hl.integrable_mul (hY.comp_snd _)
  have hv : P.timeMeasure.real univ = P.period := by
    rw [timeMeasure,measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Ico_of_le
      P.period_pos.le,sub_zero]
  calc
    ∫ z', P.meanPer a K (z,z') * Y z' ∂P.angleMeasure =
        ∫ z', ∫ r : ℝ × ℝ, H ((r.1,z),(r.2,z')) * Y z' ∂P.timeMeasure.prod P.timeMeasure
          ∂P.angleMeasure := by
      refine integral_congr_ae (ae_of_all _ fun z' => ?_)
      exact (integral_mul_const _ _).symm
    _ = ∫ q : (ℝ × ℝ) × Angles, H ((q.1.1,z),(q.1.2,q.2)) * Y q.2
          ∂(P.timeMeasure.prod P.timeMeasure).prod P.angleMeasure := (integral_prod_symm _ hi).symm
    _ = ∫ q : ℝ × ℝ × Angles, H ((q.1,z),q.2) * Y q.2.2
          ∂P.timeMeasure.prod (P.timeMeasure.prod P.angleMeasure) := by
      have hp := measurePreserving_prodAssoc P.timeMeasure P.timeMeasure P.angleMeasure
      exact hp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
        (fun q : ℝ × ℝ × Angles => H ((q.1,z),q.2) * Y q.2.2)
    _ = ∫ s, ∫ y, P.per a K (s,z) y * Y y.2 ∂P.boxMeasure ∂P.timeMeasure := by
      refine integral_prod _ ?_
      have hp := measurePreserving_prodAssoc P.timeMeasure P.timeMeasure P.angleMeasure
      exact (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding
        (g := fun q : ℝ × ℝ × Angles => H ((q.1,z),q.2) * Y q.2.2)).mp hi
    _ = P.period * (1/(cylinderFreq P.R k.1)^2) * Y z := by
      simp only [h8]
      rw [integral_const,hv,smul_eq_mul]
      ring

end Ordered.Charts.Physical
end
