-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWeightSlice

/-! Sections 9 and 22. The normalized integral over ring labels, times and
angles, multiplied by the volume, is the time integral of the integral over
the slice sphere. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- A label with its time and angle as real numbers. -/
def place (x : Labels n b) : Fin n × ℝ × ℝ := (x.1,x.2.1.val,x.2.2.val)

theorem place_measurable : Measurable (place (n := n) (b := b)) :=
  measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd.fst).prodMk
    (measurable_subtype_coe.comp measurable_snd.snd))

/-- The constant between the normalized measures and Lebesgue measure. -/
def density (b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/b) * ENNReal.ofReal (1/(2*π))

theorem labels_map : P.labels.map place =
    P.ringProb.prod (density b • ((volume.restrict (Icc 0 b)).prod
      (volume.restrict (Icc 0 (2*π))))) := by
  let _ := uniform_prob P.period
  let _ := uniform_prob (by positivity : 0 < 2*π)
  have hc (c₁ c₂ : ℝ≥0∞) (τ α : Measure ℝ) [SFinite τ] [SFinite α] :
      (c₁ • τ).prod (c₂ • α) = (c₁*c₂) • τ.prod α := by
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have h : place (n := n) (b := b) = Prod.map id (Prod.map Subtype.val Subtype.val) := rfl
  rw [h,Model.labels,← Measure.map_prod_map _ _ measurable_id
    (measurable_subtype_coe.prodMap measurable_subtype_coe),
    ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    uniform_map,uniform_map,Measure.map_id,hc]
  rfl

theorem ring_ae {p : Fin n → Prop} (h : ∀ᵐ i ∂P.ringProb, p i) (i : Fin n) : p i := by
  by_contra hn
  have h₁ : P.ringProb {i} = 0 := measure_mono_null (singleton_subset_iff.mpr hn) h
  have h₂ := P.ring_value i
  rw [measureReal_def,h₁,ENNReal.toReal_zero] at h₂
  have hr := P.pos
  exact (div_pos (Charts.Latitude.weight_pos hr i) (by positivity : 0 < 2*R^2)).ne h₂

theorem density_real (hb : 0 < b) : (density b).toReal = 1/b * (1/(2*π)) := by
  rw [density,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

theorem labels_integral {g : Fin n × ℝ × ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x => g (place x)) P.labels) :
    IntervalIntegrable (fun t => ∑ i, Charts.Latitude.weight R i *
      ∫ θ in (0:ℝ)..2*π, g (i,t,θ)) volume 0 b ∧
    P.data.vol * ∫ x, g (place x) ∂P.labels =
      ∫ t in (0:ℝ)..b, ∑ i, Charts.Latitude.weight R i * ∫ θ in (0:ℝ)..2*π, g (i,t,θ) := by
  have hb := P.period
  have hr := P.pos
  let τ := (volume : Measure ℝ).restrict (Icc 0 b)
  let α := (volume : Measure ℝ).restrict (Icc 0 (2*π))
  have hd : density b ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hf : density b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hI : Integrable g (P.ringProb.prod (density b • (τ.prod α))) := by
    rw [← labels_map P]
    exact (integrable_map_measure hg.aestronglyMeasurable place_measurable.aemeasurable).mpr hi
  have hp (i : Fin n) : Integrable (fun p => g (i,p)) (τ.prod α) :=
    (integrable_smul_measure hd hf).mp (ring_ae P hI.prod_right_ae i)
  have he (i : Fin n) (t : ℝ) : ∫ θ in (0:ℝ)..2*π, g (i,t,θ) = ∫ θ, g (i,t,θ) ∂α := by
    rw [intervalIntegral.integral_of_le two_pi_nonneg,← integral_Icc_eq_integral_Ioc]
  have ht (i : Fin n) : Integrable (fun t => Charts.Latitude.weight R i *
      ∫ θ in (0:ℝ)..2*π, g (i,t,θ)) τ := by
    simp only [he]
    exact (hp i).integral_prod_left.const_mul _
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.le]
    exact integrable_finsetSum _ fun i _ => ht i
  rw [intervalIntegral.integral_of_le hb.le,← integral_Icc_eq_integral_Ioc,
    integral_finsetSum _ (fun i _ => ht i)]
  have hm : ∫ x, g (place x) ∂P.labels = ∫ x, g x ∂P.labels.map place :=
    (integral_map place_measurable.aemeasurable hg.aestronglyMeasurable).symm
  rw [hm,labels_map P,integral_prod _ hI,integral_fintype hI.integral_prod_left,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,integral_prod _ (hp i),P.ring_value,density_real hb,smul_eq_mul,
    smul_eq_mul,integral_const_mul]
  simp only [he]
  have hv : P.data.vol = b*(4*π*R^2) := rfl
  rw [hv]
  field_simp
  ring

/-- The integrand of the slice interaction on the sphere. -/
def sphereDensity (C : Couplings R) (l : ℕ) (a : ℝ) (x : OU.State) (i : Fin n) (θ : ℝ) : ℝ :=
  C.lam*a * wick₄ (P.M.contVariance l (P.data.x i)) (field P l x i θ) +
    (48*(C.lam*a)^2*P.Jc unitWeight i 0 + C.quadratic a) *
      wick₂ (P.M.contVariance l (P.data.x i)) (field P l x i θ)

theorem sphere_integral (C : Couplings R) (l : ℕ) (a : ℝ) (x : OU.State) :
    ∑ i, Charts.Latitude.weight R i * ∫ θ in (0:ℝ)..2*π, sphereDensity P C l a x i θ =
      slice P C l a x := by
  have h₄ (i : Fin n) : Continuous fun θ =>
      wick₄ (P.M.contVariance l (P.data.x i)) (field P l x i θ) := by
    have := slice_field_continuous P l x i
    unfold wick₄
    fun_prop
  have h₂ (i : Fin n) : Continuous fun θ =>
      wick₂ (P.M.contVariance l (P.data.x i)) (field P l x i θ) := by
    have := slice_field_continuous P l x i
    unfold wick₂
    fun_prop
  unfold sphereDensity slice Couplings.interaction quarticFull cubeFull squareFull
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_add (((h₄ i).const_mul _).intervalIntegrable _ _)
    (((h₂ i).const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem site_density (C : Couplings R) (v a J r u : ℝ) :
    Longitude.site (u*(C.lam*a)) v (C.lam*a*J) (u*(2*C.quadratic a)) r =
      u * (C.lam*a*wick₄ v r + (48*(C.lam*a)^2*J + C.quadratic a)*wick₂ v r) := by
  unfold Longitude.site Longitude.quadratic
  ring

end Ordered.RingLoop
end
