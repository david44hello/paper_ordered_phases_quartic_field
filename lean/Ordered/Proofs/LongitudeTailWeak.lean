-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeEnergy

/-! Square error estimates on the finite levels imply weak convergence
of real projections. No exponential bound is needed for this step. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology NNReal
namespace Ordered.Longitude.Interaction

variable {X Y : Interaction} {U : ℕ → Interaction} {C : ℝ}

theorem FiniteTail.test {f : ℝ → ℝ} {K : ℝ≥0} {B : ℝ} (hf : LipschitzWith K f)
    (hb : ∀ t, ‖f t‖ ≤ B) (h : X.FiniteTail C) (hc : 0 < C)
    (he : ∀ᵐ z ∂X.μ, Tendsto (fun n => X.cut n z) atTop (𝓝 (X.V z)))
    {n : ℕ} (hn : 1 ≤ n) :
    |(∫ z, f (X.V z) ∂X.μ) - (∫ z, f (X.cut n z) ∂X.μ)| ≤ K * (C*(1/2:ℝ)^n) := by
  let a := C * (1/2:ℝ)^n
  have ha : 0 < a := by unfold a; positivity
  have hi (m) : Integrable (fun z => f (X.cut m z)) X.μ :=
    Integrable.of_bound (hf.continuous.measurable.comp (X.cut_measurable m)).aestronglyMeasurable B
      (ae_of_all _ fun z => hb _)
  have ht : Tendsto (fun m => ∫ z, f (X.cut m z) ∂X.μ) atTop (𝓝 (∫ z, f (X.V z) ∂X.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (hi m).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun z => hb _) ?_
    exact he.mono fun z hz => (hf.continuous.tendsto _).comp hz
  apply le_of_tendsto (ht.sub_const _).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨hs,hq⟩ := h n hn m hm
  rw [← integral_sub (hi m) (hi n)]
  apply abs_integral_le_integral_abs.trans
  let W z := (|X.cut m z - X.cut n z|^2 + a^2) / (2*a)
  have hw : Integrable W X.μ := (hs.add (integrable_const _)).div_const _
  refine (integral_mono ((hi m).sub (hi n)).abs (hw.const_mul (K:ℝ)) fun z => ?_).trans ?_
  · refine (show |f (X.cut m z) - f (X.cut n z)| ≤ K * |X.cut m z - X.cut n z|
      by simpa [Real.dist_eq] using hf.dist_le_mul (X.cut m z) (X.cut n z)).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    unfold W
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|X.cut m z - X.cut n z| - a)]
  unfold W
  rw [integral_const_mul,integral_div,integral_add hs (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  rw [div_le_iff₀ (by positivity)]
  change _ + a^2 ≤ a*(2*a)
  change _ ≤ a^2 at hq
  linarith

theorem weak (h : CutoffLimit U Y) (hc : 0 < C)
    (hu : ∀ i, (U i).FiniteTail C) (hy : Y.FiniteTail C)
    (heu : ∀ i, ∀ᵐ z ∂(U i).μ, Tendsto (fun n => (U i).cut n z) atTop (𝓝 ((U i).V z)))
    (hey : ∀ᵐ z ∂Y.μ, Tendsto (fun n => Y.cut n z) atTop (𝓝 (Y.V z))) :
    TendstoInDistribution (fun i => (U i).V) atTop Y.V (fun i => (U i).μ) Y.μ := by
  refine ⟨fun i => (U i).measurable.aemeasurable,Y.measurable.aemeasurable,?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨D,hD⟩ ⟨K,hK⟩
  have hb (t : ℝ) : ‖f t‖ ≤ ‖f 0‖ + D := by
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (f t) (f 0)).trans (hD t 0)
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [integral_map (U _).measurable.aemeasurable hK.continuous.aestronglyMeasurable,
    integral_map Y.measurable.aemeasurable hK.continuous.aestronglyMeasurable]
  have ht : Tendsto (fun n : ℕ => K * (C*(1/2:ℝ)^n)) atTop (𝓝 0) := by
    simpa using! ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul C).const_mul (K:ℝ)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds h₃))).exists
  have hw := h n hn f hK.continuous ⟨_,hb⟩
  filter_upwards [Metric.tendsto_nhds.mp hw _ h₃] with i hi
  have h₁ := abs_le.mp ((hu i).test hK hb hc (heu i) hn)
  have h₂ := abs_le.mp (hy.test hK hb hc hey hn)
  rw [Real.dist_eq,abs_lt] at hi ⊢
  constructor <;> linarith

end Ordered.Longitude.Interaction
end
