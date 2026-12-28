-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TransportTrace

/-! The invariant high-mass law identifies the two conditional events.
In this direction the inverse action is needed on *all* exterior events.
No identification of kernels under an invariant state is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter

namespace Ordered.Transport

variable {g : O} {h : E} {P T S : State} {D : Domain} {τ : Trace → Trace}
  {K : Specification} {p : Parameters} {family family' : Set State}

/-- Every source observation event is the pullback of an event on the
target chart. This also holds for an unbounded open exterior. -/
theorem event_preimage (g : O) (h : E) (U : Set Space) {B : Set Field}
    (hb : MeasurableSet[regionSigma (move g h ⁻¹' U)] B) :
    ∃ C, MeasurableSet[regionSigma U] C ∧ act g h ⁻¹' C = B := by
  refine ⟨act g.symm (-(g.symm h)) ⁻¹' B, ?_, ?_⟩
  · have hm := measurable_act_region g.symm (-(g.symm h)) (move g h ⁻¹' U) hb
    have he : move g.symm (-(g.symm h)) ⁻¹' (move g h ⁻¹' U) = U := by
      ext x
      simp only [mem_preimage, ← move_symm, Homeomorph.apply_symm_apply]
    rwa [he] at hm
  · ext X
    simp only [mem_preimage, inverse_act]

theorem condExp_act (he : P.map (act g h) = P) (U : Set Space)
    {f : Field → ℝ} (hi : Integrable f P.toMeasure) :
    P.toMeasure[f | regionSigma U] ∘ act g h =ᵐ[P.toMeasure]
      P.toMeasure[f ∘ act g h | regionSigma (move g h ⁻¹' U)] := by
  have hm : MeasurePreserving (act g h) P.toMeasure P.toMeasure :=
    ⟨measurable_act g h, congrArg ProbabilityMeasure.toMeasure he⟩
  let e : Field ≃ᵐ Field :=
    ⟨⟨act g h, act g.symm (-(g.symm h)), inverse_act g h, act_inverse g h⟩,
      measurable_act _ _, measurable_act _ _⟩
  have emb : MeasurableEmbedding (act g h) := e.measurableEmbedding
  apply ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le _)
    (hm.integrable_comp_of_integrable hi)
    (fun _ _ _ => (hm.integrable_comp_of_integrable integrable_condExp).integrableOn)
  · intro B hb _
    obtain ⟨C,hC,rfl⟩ := event_preimage g h U hb
    exact (hm.setIntegral_preimage_emb emb _ C).trans
      ((setIntegral_condExp (regionSigma_le U) hi hC).trans
        (hm.setIntegral_preimage_emb emb _ C).symm)
  · exact (stronglyMeasurable_condExp.comp_measurable
      (measurable_act_region g h U)).aestronglyMeasurable

/-- Any pair of measurable functions of the common traces representing the
conditional probabilities agree after transport under the source reference.
The functions can in particular be conditional tilt ratios. -/
theorem TraceAction.event_of_invariant
    (hτ : TraceAction K g h D T S τ) (he : P.map (act g h) = P)
    (ha : marginal P (source g h D).val ≪ marginal T (source g h D).val)
    (ha' : marginal T (source g h D).val ≪ marginal P (source g h D).val)
    (hb : marginal P D.val ≪ marginal S D.val)
    (hγ : SharpTrace (source g h D).val family (K.trace (source g h D)))
    (hγ' : SharpTrace D.val family' (K.trace D))
    (hT : T ∈ family) (hS : S ∈ family') (hP : P ∈ family) (hP' : P ∈ family')
    {A : Set (Inside D.val)} (hA : MeasurableSet A)
    {v w : Trace → ℝ} (mv : Measurable v) (mw : Measurable w)
    (hv : v ∘ K.trace (source g h D) =ᵐ[P.toMeasure]
      P.toMeasure[(observe (source g h D).val ⁻¹' (reindex g h D.val ⁻¹' A)).indicator
        (fun _ => (1 : ℝ)) | regionSigma (exterior (source g h D).val)])
    (hw : w ∘ K.trace D =ᵐ[P.toMeasure]
      P.toMeasure[(observe D.val ⁻¹' A).indicator (fun _ => (1 : ℝ)) |
        regionSigma (exterior D.val)]) :
    ∀ᵐ z ∂T.toMeasure.map (K.trace (source g h D)), w (τ z) = v z := by
  have hident := hτ.on_marginals ha (by rwa [he]) hγ hγ' hT hS hP (by rwa [he])
  have hdom := trace_ac hγ hT hP ha'
  apply hdom.ae_le
  apply (ae_map_iff hγ.1.aemeasurable (measurableSet_eq_fun (mw.comp hτ.1) mv)).mpr
  let f := (observe D.val ⁻¹' A).indicator (fun _ => (1 : ℝ))
  have hfi : Integrable f P.toMeasure :=
    (integrable_const _).indicator (measurable_observe _ hA)
  have htrans := condExp_act he (exterior D.val) hfi
  rw [← exterior_preimage] at htrans
  have hpull := ae_eq_comp' (measurable_act g h).aemeasurable hw
    (Measure.absolutelyContinuous_of_eq (congrArg ProbabilityMeasure.toMeasure he))
  exact (hident.symm.fun_comp w).trans (hpull.trans (htrans.trans hv.symm))

/-- High-mass event transport with a Euclidean DLR law. Its specification
may differ from the one supplying the reference charts, provided the trace
versions agree under P on the two relevant domains. -/
theorem TraceAction.event_of_euclidean_dlr {q : Parameters} {L : Specification}
    (hτ : TraceAction K g h D T S τ) (he : Euclidean P) (hp : DLR q L P)
    (ha : marginal P (source g h D).val ≪ marginal T (source g h D).val)
    (ha' : marginal T (source g h D).val ≪ marginal P (source g h D).val)
    (hb : marginal P D.val ≪ marginal S D.val)
    (hγ : SharpTrace (source g h D).val family (K.trace (source g h D)))
    (hγ' : SharpTrace D.val family' (K.trace D))
    (hT : T ∈ family) (hS : S ∈ family') (hP : P ∈ family) (hP' : P ∈ family')
    (hs : K.trace (source g h D) =ᵐ[P.toMeasure] L.trace (source g h D))
    (ht : K.trace D =ᵐ[P.toMeasure] L.trace D)
    (A : Set (Inside D.val)) (hA : MeasurableSet A) :
    ∀ᵐ z ∂T.toMeasure.map (K.trace (source g h D)),
      (L.inside D (τ z)).real A =
        (L.inside (source g h D) z).real (reindex g h D.val ⁻¹' A) := by
  have hB := measurable_reindex g h D.val hA
  let v := fun z => (L.inside (source g h D) z).real (reindex g h D.val ⁻¹' A)
  let w := fun z => (L.inside D z).real A
  exact hτ.event_of_invariant (he g h) ha ha' hb hγ hγ' hT hS hP hP' hA
    (v := v) (w := w) ((L.inside _).measurable_coe hB).ennreal_toReal
    ((L.inside _).measurable_coe hA).ennreal_toReal
    ((hs.fun_comp v).trans (hp.2 _ _ hB)) ((ht.fun_comp w).trans (hp.2 _ _ hA))

end Ordered.Transport
end
