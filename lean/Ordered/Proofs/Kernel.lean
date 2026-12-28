-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Ordered.Proofs.Interior
public import QuarticField.Boundary

/-! Section 25. Predicting a bounded interior observable from the trace.
We test the conditional law on one interior event at a time after restricting
the field law to an exterior event. -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuarticField Set Filter
namespace Ordered.Kernel

variable {D U : Set Space} {P : State} {γ : TraceMap} {b : ℝ}

/-- The expected value of the interior test at a given trace. -/
def value (k : InteriorKernel D) (v : Inside D → ℝ) (s : Trace) : ℝ :=
  ∫ y, v y ∂k s

theorem measurable_value (k : InteriorKernel D) {v : Inside D → ℝ} (hv : Measurable v) :
    Measurable (value k v) :=
  (hv.stronglyMeasurable.integral_kernel (κ := k)).measurable

theorem abs_value_le (k : InteriorKernel D) [IsMarkovKernel k] {v : Inside D → ℝ}
    (hbound : ∀ y, |v y| ≤ b) (s : Trace) : |value k v s| ≤ b := by
  simpa [value] using norm_integral_le_of_norm_le_const (μ := k s) (f := v) (C := b)
    (ae_of_all _ fun y => by simpa using hbound y)

/-- The measurable factor may be clipped away from the observed configurations
without changing its pullback at any field. -/
theorem exists_bounded_factor {F : Field → ℝ} (hF : Measurable[regionSigma D] F)
    (hb : 0 ≤ b) (hbound : ∀ X, |F X| ≤ b) :
    ∃ v : Inside D → ℝ, Measurable v ∧ (∀ y, |v y| ≤ b) ∧ F = v ∘ observe D := by
  obtain ⟨g, hg, he⟩ := hF.exists_eq_measurable_comp
  refine ⟨fun y => max (-b) (min (g y) b), measurable_const.max (hg.min measurable_const), ?_, ?_⟩
  · intro y
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hb) (min_le_right _ _)⟩
  · funext X
    have h := abs_le.mp (hbound X)
    change F X = max (-b) (min ((g ∘ observe D) X) b)
    rw [← he, min_eq_left h.2, max_eq_right h.1]

private theorem aemeasurable_trace (hγ : ReadFrom P U γ) :
    AEMeasurable γ P.toMeasure := by
  obtain ⟨z, hz, he⟩ := hγ
  exact ⟨z, hz.mono (regionSigma_le U) le_rfl, he⟩

variable {k : InteriorKernel D} {v : Inside D → ℝ}

private theorem integral_comp_map {μ : Measure Field} [IsFiniteMeasure μ]
    (hγ : AEMeasurable γ μ) (hv : Measurable v) (hi : Integrable v (k ∘ₘ μ.map γ)) :
    (∫ y, v y ∂(k ∘ₘ μ.map γ)) = ∫ X, value k v (γ X) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hi, ProbabilityTheory.Kernel.const_apply]
  exact integral_map hγ (measurable_value k hv).aestronglyMeasurable

variable [IsMarkovKernel k]

/-- For each exterior event, mixing the kernel against the restricted trace
law gives the restricted interior marginal. The null set in `hc` may vary
with the interior event used to test this equality of measures. -/
theorem comp_map_restrict_eq (hγ : ReadFrom P U γ) (hc : conditionalLaw P D U γ k)
    {S : Set Field} (hS : MeasurableSet[regionSigma U] S) :
    k ∘ₘ (P.toMeasure.restrict S).map γ = (P.toMeasure.restrict S).map (observe D) := by
  ext A hA
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hA' := measurable_observe D hA
  have hi : Integrable ((observe D ⁻¹' A).indicator (1 : Field → ℝ)) P.toMeasure :=
    (integrable_const _).indicator hA'
  rw [map_measureReal_apply (measurable_observe D) hA, ← integral_indicator_one hA,
    ← integral_indicator_one hA', ← setIntegral_condExp (regionSigma_le U) hi hS]
  refine (integral_comp_map (aemeasurable_trace hγ).restrict (measurable_const.indicator hA)
    ((integrable_const _).indicator hA)).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (hc A hA)] with X hX
  exact (integral_indicator_one (μ := k (γ X)) hA).trans hX

/-- The trace prediction is a version of the exterior conditional expectation
for each bounded measurable interior test. -/
theorem value_ae_eq_condExp (hγ : ReadFrom P U γ) (hc : conditionalLaw P D U γ k)
    (hv : Measurable v) (hbound : ∀ y, |v y| ≤ b) :
    (fun X => value k v (γ X)) =ᵐ[P.toMeasure] P.toMeasure[v ∘ observe D | regionSigma U] := by
  have hm : AEStronglyMeasurable[regionSigma U] (fun X => value k v (γ X)) P.toMeasure := by
    obtain ⟨z, hz, he⟩ := hγ
    exact ⟨value k v ∘ z, ((measurable_value k hv).comp hz).stronglyMeasurable,
      he.fun_comp (value k v)⟩
  have hi : Integrable (v ∘ observe D) P.toMeasure :=
    Integrable.of_bound (hv.comp (measurable_observe D)).aestronglyMeasurable b
      (ae_of_all _ fun X => by simpa using hbound (observe D X))
  have hp : Integrable (fun X => value k v (γ X)) P.toMeasure :=
    Integrable.of_bound (hm.mono (regionSigma_le U)) b
      (ae_of_all _ fun X => by simpa using abs_value_le k hbound (γ X))
  refine ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le U) hi
    (fun _ _ _ => hp.integrableOn) ?_ hm
  intro S hS _
  have hiv : Integrable v (k ∘ₘ (P.toMeasure.restrict S).map γ) :=
    Integrable.of_bound hv.aestronglyMeasurable b (ae_of_all _ fun y => by simpa using hbound y)
  rw [← integral_comp_map (aemeasurable_trace hγ).restrict hv hiv, comp_map_restrict_eq hγ hc hS]
  exact integral_map (measurable_observe D).aemeasurable hv.aestronglyMeasurable

/-- A bounded local observable admits a bounded measurable prediction on traces. -/
theorem exists_bounded_prediction (hγ : ReadFrom P U γ) (hc : conditionalLaw P D U γ k)
    {F : Field → ℝ} (hF : Measurable[regionSigma D] F) (hb : 0 ≤ b) (hbound : ∀ X, |F X| ≤ b) :
    ∃ f : Trace → ℝ, Measurable f ∧ (∀ s, |f s| ≤ b) ∧
      (fun X => f (γ X)) =ᵐ[P.toMeasure] P.toMeasure[F | regionSigma U] := by
  obtain ⟨v, hv, hvb, rfl⟩ := exists_bounded_factor hF hb hbound
  exact ⟨value k v, measurable_value k hv, abs_value_le k hvb, value_ae_eq_condExp hγ hc hv hvb⟩

end Ordered.Kernel
end
