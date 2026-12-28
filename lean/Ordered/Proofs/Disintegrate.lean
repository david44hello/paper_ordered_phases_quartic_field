-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Probability.Kernel.CondDistrib
public import Ordered.Proofs.Average
public import Ordered.Proofs.ReferenceTilt
public import Ordered.Proofs.TransportTilt

/-! Section 2. Disintegrate the joint field and energy law once at the base
mass. The field is recovered from countably many tests, event by event.
The same kernel then represents the conditional laws at all real masses. -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuarticField Set Filter
open scoped ENNReal

namespace Ordered.Disintegrate

open Transport _root_.Ordered.Tilt

variable {p : Parameters} {s : ℕ} {b : ℝ} {P T : State} {γ : TraceMap}

/-- At the base mass the exponential density and its normalizer are both one. -/
theorem joint_fst (J : JointTorus p s b) :
    J.joint.toMeasure.map Prod.fst = (J.law b).toMeasure := by
  rw [J.projected, normalizedTiltedMeasure, realTiltDenom_eq_integral, tiltedMeasure]
  simp [realTiltWeight]

/-- Recover each measurable event separately. The diagonal of the entire
field product is not needed as a measurable set. -/
private theorem recover_event {f : Field → Field} (hf : Measurable f)
    (h : ∀ X : SobolevField, f X.val = X.val) (hP : FieldLaw P)
    {A : Set Field} (hA : MeasurableSet A) :
    ∀ᵐ X ∂P.toMeasure, f X ∈ A ↔ X ∈ A := by
  obtain ⟨ν, rfl⟩ := hP
  rw [ProbabilityMeasure.toMeasure_map]
  refine (ae_map_iff measurable_subtypeVal.aemeasurable
    (MeasurableSet.iff (hf hA) hA)).2 ?_
  exact ae_of_all _ fun X => iff_of_eq (congrArg (fun Y => Y ∈ A) (h X))

/-- A Markov disintegration on the actual field and energy space.
Only the recorded tests and the real energy enter `condDistrib`. -/
theorem exists_jointKernel {M : Measure (Field × ℝ)} [IsFiniteMeasure M]
    (hfst : M.map Prod.fst = P.toMeasure) (hP : FieldLaw P) (hγ : Measurable γ) :
    ∃ L : Kernel Trace (Field × ℝ), IsMarkovKernel L ∧
      (P.toMeasure.map γ) ⊗ₘ L = M.map (fun x => (γ x.1, x)) := by
  obtain ⟨a, d, hd, h⟩ := Average.exists_tests
  let S : Field × ℝ → Trace := γ ∘ Prod.fst
  let Y := Prod.map (Average.record a) (id : ℝ → ℝ)
  let F := Prod.map d (id : ℝ → ℝ)
  have hS : Measurable S := hγ.comp measurable_fst
  have hY : Measurable Y := (Average.measurable_record a).prodMap measurable_id
  have hF : Measurable F := hd.prodMap measurable_id
  refine ⟨(condDistrib Y S M).map F, Kernel.IsMarkovKernel.map _ hF, ?_⟩
  have hρ : P.toMeasure.map γ = M.map S := by
    rw [← hfst, Measure.map_map hγ measurable_fst]
  rw [hρ, Measure.compProd_map hF, compProd_map_condDistrib hS.aemeasurable hY.aemeasurable,
    Measure.map_map (measurable_id.prodMap hF) (hS.prodMk hY)]
  -- The field marginal alone would lose its correlation with the energy.
  -- Test recovery on each field event inside a trace × field × energy rectangle.
  apply Measure.ext_prod₃
  intro B A C hB hA hC
  have he : ∀ᵐ X ∂M.map Prod.fst, d (Average.record a X) ∈ A ↔ X ∈ A := by
    rw [hfst]
    exact recover_event (hd.comp (Average.measurable_record a)) h hP hA
  have hpair : Measurable (fun x : Field × ℝ => (γ x.1, x)) := hS.prodMk measurable_id
  rw [Measure.map_apply ((measurable_id.prodMap hF).comp (hS.prodMk hY))
      (hB.prod (hA.prod hC)),
    Measure.map_apply hpair (hB.prod (hA.prod hC))]
  apply measure_congr
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable he] with x hx
  change (S x ∈ B ∧ d (Average.record a x.1) ∈ A ∧ x.2 ∈ C) ↔
    (S x ∈ B ∧ x.1 ∈ A ∧ x.2 ∈ C)
  rw [hx]

/-- Reading the trace on the conditioning region allows testing the
conditional equation on trace events, giving the joint law on rectangles. -/
theorem compProd_of_conditionalLaw {D U : Set Space} {k : InteriorKernel D}
    [IsMarkovKernel k] (hγ : Measurable γ) (hr : ReadFrom P U γ)
    (hk : conditionalLaw P D U γ k) :
    (P.toMeasure.map γ) ⊗ₘ k = P.toMeasure.map (fun X => (γ X, observe D X)) := by
  obtain ⟨v, hv, he⟩ := hr
  apply Measure.ext_prod
  intro B A hB hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hobs := measurable_observe D hA
  have hi := (integrable_const (μ := P.toMeasure) (1 : ℝ)).indicator hobs
  have hm : Measurable (fun z => (k z).real A) := (k.measurable_coe hA).ennreal_toReal
  rw [Measure.compProd_apply_prod hB hA,
    ← integral_toReal (k.measurable_coe hA).aemeasurable
      (ae_of_all _ fun z => measure_lt_top (k z) A),
    Measure.map_apply (hγ.prodMk (measurable_observe D)) (hB.prod hA)]
  change (∫ z in B, (k z).real A ∂P.toMeasure.map γ) =
    P.toMeasure.real ((γ ⁻¹' B) ∩ (observe D ⁻¹' A))
  rw [setIntegral_map hB hm.aestronglyMeasurable hγ.aemeasurable,
    Measure.restrict_congr_set (he.preimage B),
    integral_congr_ae (ae_restrict_of_ae (hk A hA)),
    setIntegral_condExp (regionSigma_le U) hi (hv hB),
    Measure.restrict_congr_set (he.preimage B).symm,
    setIntegral_indicator hobs, setIntegral_const, smul_eq_mul, mul_one]

/-- A tilt pulls back along a measurable observation by pulling back the
energy. In particular appending the trace does not change the density. -/
private theorem tilted_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (M : Measure α) {f : α → β} (hf : Measurable f) {Q : β → ℝ} (hQ : Measurable Q)
    (b m : ℝ) :
    tiltedMeasure (M.map f) Q b m = (tiltedMeasure M (Q ∘ f) b m).map f := by
  have hw : Measurable (fun x => ENNReal.ofReal (realTiltWeight b m (Q x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hQ.const_mul (b - m)).div_const 2))
  ext A hA
  rw [tiltedMeasure, withDensity_apply _ hA, setLIntegral_map hA hw hf,
    Measure.map_apply hf hA, tiltedMeasure, withDensity_apply _ (hf hA)]
  rfl

/-- Exponential moments of the joint energy pass to the conditional
measures on one full set of traces. -/
private theorem joint_moments (J : JointTorus p s b) (hγ : Measurable γ)
    {L : Kernel Trace (Field × ℝ)} [IsMarkovKernel L]
    (hL : ((J.law b).toMeasure.map γ) ⊗ₘ L =
      J.joint.toMeasure.map (fun x => (γ x.1, x))) :
    ∀ᵐ z ∂(J.law b).toMeasure.map γ, HasAllExpMoments (L z) Prod.snd := by
  apply ae_hasAllExpMoments_of_compProd measurable_snd
  rw [hL]
  intro n hn
  have hpair : Measurable (fun x : Field × ℝ => (γ x.1, x)) :=
    (hγ.comp measurable_fst).prodMk measurable_id
  have hm : Measurable (fun x : Trace × Field × ℝ => Real.exp ((n : ℝ) * |x.2.2|)) :=
    Real.measurable_exp.comp ((measurable_snd.comp measurable_snd).abs.const_mul _)
  exact (integrable_map_measure hm.aestronglyMeasurable hpair.aemeasurable).mpr
    (J.moments n hn)

/-- Project the normalized tilt to the trace and interior. The scalar here
is the normalizer of the original joint law, independent of the trace. -/
private theorem compProd_tilted (J : JointTorus p s b) (hγ : Measurable γ)
    {L : Kernel Trace (Field × ℝ)}
    (hL : ((J.law b).toMeasure.map γ) ⊗ₘ L =
      J.joint.toMeasure.map (fun x => (γ x.1, x)))
    {D U : Set Space} {m : ℝ} {k : InteriorKernel D} [IsMarkovKernel k]
    (hr : ReadFrom (J.law m) U γ) (hk : conditionalLaw (J.law m) D U γ k) :
    ((J.law m).toMeasure.map γ) ⊗ₘ k =
      (ENNReal.ofReal (realTiltDenom J.joint.toMeasure Prod.snd b m))⁻¹ •
        (tiltedMeasure (((J.law b).toMeasure.map γ) ⊗ₘ L) (fun x => x.2.2) b m).map
          (Prod.map id (observe D ∘ Prod.fst)) := by
  have hpair : Measurable (fun x : Field × ℝ => (γ x.1, x)) :=
    (hγ.comp measurable_fst).prodMk measurable_id
  have hQ : Measurable (fun x : Trace × Field × ℝ => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hobs := hγ.prodMk (measurable_observe D)
  have hproj : Measurable (Prod.map (id : Trace → Trace)
      (observe D ∘ (Prod.fst : Field × ℝ → Field))) :=
    measurable_id.prodMap ((measurable_observe D).comp measurable_fst)
  rw [compProd_of_conditionalLaw hγ hr hk, J.projected m,
    Measure.map_map hobs measurable_fst, normalizedTiltedMeasure,
    Measure.map_smul _ (hobs.comp measurable_fst).aemeasurable, hL,
    tilted_map _ hpair hQ, Measure.map_map hproj hpair]
  rfl

/-- One chart disintegration works for all real masses and all regions
from which the fixed trace can be read. Both moments and the eventwise
ratio formula hold under the trace marginal at the physical mass. -/
theorem exists_chartTilt (D : Domain) (K : Specification) (hγ : Measurable (K.trace D))
    (J : JointTorus p s b) (hT : J.law p.mass = T) :
    ∃ R : ChartTilt D, R.Moments K T ∧
      ∀ (m : ℝ) (k : InteriorKernel D.val) [IsMarkovKernel k] {U : Set Space},
        ReadFrom (J.law m) U (K.trace D) →
        conditionalLaw (J.law m) D.val U (K.trace D) k →
        R.Represents (T.toMeasure.map (K.trace D)) k b m := by
  obtain ⟨L, hMarkov, hL⟩ :=
    exists_jointKernel (joint_fst J) (J.reference b).2.1 hγ
  have hexp := joint_moments J hγ hL
  have hac : T.toMeasure.map (K.trace D) ≪ (J.law b).toMeasure.map (K.trace D) := by
    rw [← hT]
    exact (J.ac p.mass b).map hγ
  refine ⟨ChartTilt.field D L, hac.ae_le hexp, ?_⟩
  intro m k _ U hr hk
  have hpos := realTiltDenom_pos J.moments measurable_snd.aestronglyMeasurable b m
  have hd := compProd_tilted J hγ hL hr hk
  have hrep := (ae_realCondRatio_of_compProd_tilted
    ((measurable_observe D.val).comp measurable_fst) measurable_snd b m hexp
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne') hd).2
  exact fun A hA => hac.ae_le (hrep A hA)

end Ordered.Disintegrate
end
