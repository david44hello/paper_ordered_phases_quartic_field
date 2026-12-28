-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Extremal
public import QuarticField.Transfer
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
-- Modified for eventwise conditional laws and chosen one-sided trace approximations.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
open scoped ENNReal

namespace Mix

variable {P Q R : State} {t : ℝ}

theorem probability {Ω : Type} [MeasurableSpace Ω] (μ ν : ProbabilityMeasure Ω)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal t • μ.toMeasure + ENNReal.ofReal (1-t) • ν.toMeasure) := by
  constructor
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
  simp

theorem exists_state (P Q : State) (ht : t ∈ Icc (0:ℝ) 1) : ∃ R, Mix P Q R t :=
  ⟨⟨_, probability P Q ht⟩, rfl⟩

theorem field (h : Mix P Q R t) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : FieldLaw P) (hq : FieldLaw Q) : FieldLaw R := by
  obtain ⟨μ, rfl⟩ := hp
  obtain ⟨ν, rfl⟩ := hq
  refine ⟨⟨_, probability μ ν ht⟩, ?_⟩
  apply Subtype.ext
  change (ENNReal.ofReal t • μ.toMeasure + ENNReal.ofReal (1-t) • ν.toMeasure).map
    (Subtype.val : SobolevField → Field) = R.toMeasure
  rw [h, Measure.map_add _ _ measurable_subtypeVal, Measure.map_smul _ measurable_subtypeVal.aemeasurable,
    Measure.map_smul _ measurable_subtypeVal.aemeasurable]
  rfl

theorem normal {p : Parameters} (h : Mix P Q R t) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : LocallyNormal p P) (hq : LocallyNormal p Q) (hd : UniformDensities p)
    (hex : ∃ S, BoxLimit p S) : LocallyNormal p R := by
  refine ⟨h.field ht hp.1 hq.1, ?_⟩
  intro W ho hb
  obtain ⟨s, T, hs, hT, hac⟩ := hp.2 W ho hb
  have ha := (hd.normal_iff hex ho hb hs hT (P := Q)).mp (hq.2 W ho hb)
  refine ⟨s,T,hs,hT,?_⟩
  unfold marginal
  rw [h, Measure.map_add _ _ (measurable_observe W),
    Measure.map_smul _ (measurable_observe W).aemeasurable,
    Measure.map_smul _ (measurable_observe W).aemeasurable]
  unfold marginal at hac ha
  intro A hA
  rw [add_apply, hac.smul_left (ENNReal.ofReal t) hA,
    ha.smul_left (ENNReal.ofReal (1-t)) hA, add_zero]

theorem integral (h : Mix P Q R t) {f : Field → ℝ}
    (hp : Integrable f P.toMeasure) (hq : Integrable f Q.toMeasure) (A : Set Field) :
    (∫ X in A, f X ∂R.toMeasure) =
      (ENNReal.ofReal t).toReal * (∫ X in A, f X ∂P.toMeasure) +
      (ENNReal.ofReal (1-t)).toReal * (∫ X in A, f X ∂Q.toMeasure) := by
  rw [h, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (hp.integrableOn.smul_measure ENNReal.ofReal_ne_top)
      (hq.integrableOn.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure]
  rfl

theorem conditional (h : Mix P Q R t) {D U : Set Space} {γ : TraceMap} {k : InteriorKernel D}
    (hp : conditionalLaw P D U γ k) (hq : conditionalLaw Q D U γ k)
    (hr : ReadFrom R U γ) : conditionalLaw R D U γ k := by
  intro A ha
  let f : Field → ℝ := (observe D ⁻¹' A).indicator fun _ => 1
  let g : Field → ℝ := fun X => (k (γ X)).real A
  have hfi (S : State) : Integrable f S.toMeasure :=
    (integrable_const _).indicator (measurable_observe _ ha)
  have hgp : Integrable g P.toMeasure := integrable_condExp.congr (hp A ha).symm
  have hgq : Integrable g Q.toMeasure := integrable_condExp.congr (hq A ha).symm
  have hgr : Integrable g R.toMeasure := by
    rw [h]
    exact (hgp.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hgq.smul_measure ENNReal.ofReal_ne_top)
  apply ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le U) (hfi R)
    (fun _ _ _ => hgr.integrableOn)
  · intro B hb _
    rw [h.integral hgp hgq, h.integral (hfi P) (hfi Q)]
    have hp' : (∫ X in B, g X ∂P.toMeasure) = ∫ X in B, f X ∂P.toMeasure :=
      (integral_congr_ae (ae_restrict_of_ae (hp A ha))).trans
        (setIntegral_condExp (regionSigma_le U) (hfi P) hb)
    have hq' : (∫ X in B, g X ∂Q.toMeasure) = ∫ X in B, f X ∂Q.toMeasure :=
      (integral_congr_ae (ae_restrict_of_ae (hq A ha))).trans
        (setIntegral_condExp (regionSigma_le U) (hfi Q) hb)
    rw [hp', hq']
  · obtain ⟨v, hv, he⟩ := hr
    refine ⟨fun X => (k (v X)).real A,
      ((k.measurable_coe ha).ennreal_toReal.comp hv).stronglyMeasurable, ?_⟩
    filter_upwards [he] with X hx
    simp [g, hx]

end Mix

end QuarticField
end
