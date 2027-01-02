-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarLineTri

/-! The value of the triangle row. If the line triangle in the metric volume minus a triangle of the common kernel is integrable on pairs, then its integral is the limit of the two rows with three chord balls excluded. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux Curvature Charts QuarticField

variable (P : Charts.Physical) {v : E} (e : Motion.Axes v) (K : Resolution P.R)

/-- The images of the line triangle over pairs of points, in the metric volume. -/
def lineTriple (x : Coordinates) (q : Coordinates × Coordinates) : ℝ :=
  (∑' l : ℤ × ℤ, P.image e K l.1 x q.1 ^ 2 * P.image e K (l.2-l.1) q.1 q.2 ^ 2 *
    P.image e K (-l.2) q.2 x ^ 2) / ((factor P).f (P.clock q.1) ^ 3 * (factor P).f (P.clock q.2) ^ 3)

theorem line_tri_value : ∀ᵐ x ∂P.coordMeasure (factor P), ∀ g₀ : Coordinates × Coordinates → ℝ,
    Integrable (fun q => lineTriple P e K x q - g₀ q)
      ((P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) →
    Tendsto (fun η => lineTri K η - ∫ q in {q : Coordinates × Coordinates | q.1 ∈ apart P e η x ∧
        q.2 ∈ apart P e η x ∧ q.2 ∈ apart P e η q.1}, g₀ q
          ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P))) (𝓝[>] 0)
      (𝓝 (∫ q, (lineTriple P e K x q - g₀ q)
        ∂(P.coordMeasure (factor P)).prod (P.coordMeasure (factor P)))) := by
  let F := factor P
  let ν := P.coordMeasure F
  let T := P.period
  have hT : 0 < T := P.period_pos
  have hR : 0 < P.R := P.radius_pos
  filter_upwards [P.core_ae F] with x hx g₀ hi
  let c := P.lift e x
  have hc : c.1 ∈ Ioo 0 T := by
    change P.clock x ∈ Ioo 0 T
    rw [P.core_clock hx]
    exact hx.1
  let μ := (cylMeasure P.R).prod (cylMeasure P.R)
  let N : Set (Cyl P.R × Cyl P.R) := (Ico 0 T ×ˢ univ) ×ˢ (Ico 0 T ×ˢ univ)
  obtain ⟨j,l⟩ := line_unfold_tri K hR hT hc.1 hc.2
  let W : Cyl P.R × Cyl P.R → ℝ := fun p => ∑' l : ℤ × ℤ, lineEdges K c (turnPair T l p)
  let A (η : ℝ) : Set (Cyl P.R × Cyl P.R) := {p | η < lineLeast c p}
  have hA (η : ℝ) : MeasurableSet (A η) := measurableSet_lt measurable_const (lineLeast_meas c)
  let φ : Coordinates × Coordinates → Cyl P.R × Cyl P.R := fun q => (P.lift e q.1,P.lift e q.2)
  let w : Cyl P.R × Cyl P.R → ℝ := fun p => F.f p.1.1 ^ 3 * F.f p.2.1 ^ 3
  have hw (p) : 0 < w p := mul_pos (pow_pos (F.positive _) 3) (pow_pos (F.positive _) 3)
  have hv : Measurable (fun q : Cyl P.R => F.f q.1 ^ 3) := F.volume_continuous.measurable.comp measurable_fst
  have hwm : Measurable w := (hv.comp measurable_fst).mul (hv.comp measurable_snd)
  have hφ : MeasurePreserving φ (ν.prod ν) ((μ.restrict N).withDensity fun p => ENNReal.ofReal (w p)) := by
    have h := (P.lift_preserving e F).prod (P.lift_preserving e F)
    rw [prod_withDensity hv.ennreal_ofReal hv.ennreal_ofReal,Measure.prod_restrict] at h
    have he : (fun p : Cyl P.R × Cyl P.R => ENNReal.ofReal (F.f p.1.1 ^ 3) * ENNReal.ofReal (F.f p.2.1 ^ 3)) =
        fun p => ENNReal.ofReal (w p) := by
      funext p
      exact (ENNReal.ofReal_mul (pow_pos (F.positive _) 3).le).symm
    rw [he] at h
    exact h
  -- the images are the pairs of time images of one triangle
  have himage (q : Coordinates × Coordinates) : lineTriple P e K x q = W (φ q)/w (φ q) := by
    unfold lineTriple
    refine congrArg (· / _) (tsum_congr fun l => ?_)
    have e₂ : P.image e K (l.2-l.1) q.1 q.2 = K.C (turn T l.1 (P.lift e q.1)) (turn T l.2 (P.lift e q.2)) := by
      refine (K.physical.same_time (x' := turn T l.1 (P.lift e q.1)) (y' := turn T l.2 (P.lift e q.2))
        (x := P.lift e q.1)
        (y := ((P.lift e q.2).1 + ((l.2-l.1:ℤ):ℝ)*P.period,(P.lift e q.2).2)) rfl rfl ?_).symm
      change (P.lift e q.2).1 + l.2*T - ((P.lift e q.1).1 + l.1*T) =
        (P.lift e q.2).1 + ((l.2-l.1:ℤ):ℝ)*T - (P.lift e q.1).1
      push_cast
      ring
    have e₃ : P.image e K (-l.2) q.2 x = K.C (turn T l.2 (P.lift e q.2)) c := by
      refine (K.physical.same_time (x' := turn T l.2 (P.lift e q.2)) (y' := c) (x := P.lift e q.2)
        (y := ((P.lift e x).1 + ((-l.2:ℤ):ℝ)*P.period,(P.lift e x).2)) rfl rfl ?_).symm
      change (P.lift e x).1 - ((P.lift e q.2).1 + l.2*T) =
        (P.lift e x).1 + ((-l.2:ℤ):ℝ)*T - (P.lift e q.2).1
      push_cast
      ring
    rw [e₂,e₃]
    rfl
  let B (η : ℝ) : Set (Coordinates × Coordinates) := {q | q.1 ∈ apart P e η x ∧ q.2 ∈ apart P e η x ∧
    q.2 ∈ apart P e η q.1}
  have hB (η : ℝ) : B η = φ ⁻¹' A η := by
    ext q
    change _ ↔ η < min _ (min _ _)
    rw [lt_min_iff,lt_min_iff]
    rfl
  have hBm (η : ℝ) : MeasurableSet (B η) := by rw [hB]; exact hφ.measurable (hA η)
  have hpart (η : ℝ) (hη : 0 < η) : IntegrableOn (lineTriple P e K x) (B η) (ν.prod ν) ∧
      (∫ q in B η, lineTriple P e K x q ∂ν.prod ν) = ∫ p in N ∩ A η, W p ∂μ := by
    have hH : IntegrableOn ((A η).indicator W) N μ := by
      rw [IntegrableOn,integrable_indicator_iff (hA η),IntegrableOn,Measure.restrict_restrict (hA η),inter_comm]
      exact j η hη
    have hs (p : Cyl P.R × Cyl P.R) : (ENNReal.ofReal (w p)).toReal • ((A η).indicator W p/w p) =
        (A η).indicator W p := by
      rw [ENNReal.toReal_ofReal (hw p).le,smul_eq_mul,mul_div_cancel₀ _ (hw p).ne']
    have hG : Integrable (fun p => (A η).indicator W p/w p)
        ((μ.restrict N).withDensity fun p => ENNReal.ofReal (w p)) := by
      rw [integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hH.congr (ae_of_all _ fun p => (hs p).symm)
    have he : (B η).indicator (lineTriple P e K x) = fun q => (A η).indicator W (φ q)/w (φ q) := by
      funext q
      have hm : q ∈ B η ↔ φ q ∈ A η := by rw [hB]; rfl
      by_cases hq : q ∈ B η
      · rw [indicator_of_mem hq,indicator_of_mem (hm.mp hq),himage]
      · rw [indicator_of_notMem hq,indicator_of_notMem (mt hm.mpr hq),zero_div]
    constructor
    · rw [← integrable_indicator_iff (hBm η),he]
      exact hφ.integrable_comp_of_integrable hG
    · rw [← integral_indicator (hBm η),he]
      have h := integral_map hφ.aemeasurable (hφ.map_eq ▸ hG.aestronglyMeasurable)
      rw [hφ.map_eq] at h
      rw [← h,integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [hs]
      exact setIntegral_indicator (hA η)
  have hsplit (η : ℝ) (hη : 0 < η) : (∫ q in B η, g₀ q ∂ν.prod ν) = (∫ p in N ∩ A η, W p ∂μ) -
      ∫ q in B η, (lineTriple P e K x q - g₀ q) ∂ν.prod ν := by
    rw [← (hpart η hη).2,← integral_sub (hpart η hη).1 hi.integrableOn]
    exact integral_congr_ae (ae_of_all _ fun q => (sub_sub_cancel _ _).symm)
  -- remove the exclusion
  let d : Coordinates × Coordinates → ℝ := fun q => lineLeast c (φ q)
  have hd : Measurable d := (lineLeast_meas c).comp hφ.measurable
  have hpos : ∀ᵐ q ∂ν.prod ν, 0 < d q := by
    have h : ∀ᵐ p ∂μ, 0 < lineLeast c p := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (lineLeast_meas c))).mpr ?_
      filter_upwards [chord_ae hR c] with a ha
      filter_upwards [chord_ae hR c,chord_ae hR a] with b hb hb'
      exact lt_min ha (lt_min hb hb')
    exact hφ.quasiMeasurePreserving.ae ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae h))
  have hrem := removal (μ := ν.prod ν) hd (show IntegrableOn (fun q => lineTriple P e K x q - g₀ q)
    {q | 0 < d q} (ν.prod ν) from hi.integrableOn)
  rw [Measure.restrict_eq_self_of_ae_mem hpos] at hrem
  have total := hrem.sub l
  rw [sub_zero] at total
  refine total.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change _ = lineTri K η - ∫ q in B η, g₀ q ∂ν.prod ν
  rw [hsplit η hη]
  change (∫ q in {q | η < d q}, (lineTriple P e K x q - g₀ q) ∂ν.prod ν) -
    ((∫ p in N ∩ A η, W p ∂μ) - lineTri K η) = _
  rw [show {q | η < d q} = B η from (hB η).symm]
  ring

end Ordered.Profile.Built
end
