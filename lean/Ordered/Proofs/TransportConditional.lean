-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Std.Tactic.BVDecide.Normalize.BitVec
public import Ordered.Proofs.TransportGeometry

/-! Conditional laws on the raw smear product. Neither a regular conditional
probability on that product nor a common null set over its events is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology

namespace Ordered.Transport

variable {P Q : State} {D U W : Set Space} {γ : TraceMap} {k : InteriorKernel D}

/-- Absolute continuity of a restriction transfers an almost sure identity between
two readings of that restriction. -/
theorem transfer_eq {F G : TraceMap} (h : marginal P W ≪ marginal Q W)
    (hf : Measurable[regionSigma W] F) (hg : Measurable[regionSigma W] G)
    (he : F =ᵐ[Q.toMeasure] G) : F =ᵐ[P.toMeasure] G := by
  have hs : MeasurableSet[regionSigma W] {X | ¬ F X = G X} :=
    (measurableSet_eq_fun hf hg).compl
  obtain ⟨A,hm,ha⟩ := hs
  rw [EventuallyEq, ae_iff, ← ha] at he ⊢
  unfold marginal at h
  rw [← Measure.map_apply (measurable_observe W) hm] at he ⊢
  exact h he

theorem factor_read (hr : ReadFrom P W γ) :
    ∃ F : Inside W → Trace, Measurable F ∧ F ∘ observe W =ᵐ[P.toMeasure] γ := by
  obtain ⟨v,hv,he⟩ := hr
  obtain ⟨F,hm,rfl⟩ := hv.exists_eq_measurable_comp
  exact ⟨F, hm, he.symm⟩

/-- A trace-valued random variable read on both sides of a conditional
equation factors measurably through the conditioning trace. We apply the
eventwise equation only to countably many Boolean coordinates. -/
theorem factor_through_trace (hc : conditionalLaw P D U γ k)
    {F : Inside D → Trace} {G : TraceMap}
    (hf : Measurable F) (hg : Measurable[regionSigma U] G)
    (he : F ∘ observe D =ᵐ[P.toMeasure] G) :
    ∃ τ : Trace → Trace, Measurable τ ∧
      F ∘ observe D =ᵐ[P.toMeasure] τ ∘ γ := by
  have hu : ¬ Countable Trace := by
    intro h
    have hi : Function.Injective (fun r : ℝ => fun _ : ℕ => r) :=
      fun _ _ h => congrFun h 0
    exact not_countable (α := ℝ) hi.countable
  let e : Trace ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivNatBoolOfNotCountable hu
  let A (i : ℕ) := {Y : Inside D | e (F Y) i = true}
  have ha (i : ℕ) : MeasurableSet (A i) :=
    ((measurable_pi_apply i).comp (e.measurable.comp hf)) (measurableSet_singleton true)
  let b (s : Trace) (i : ℕ) : Bool := if (k s).real (A i) = 1 then true else false
  have hb : Measurable b := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite
      ((k.measurable_coe (ha i)).ennreal_toReal (measurableSet_singleton 1))
      measurable_const measurable_const
  have step (i : ℕ) : ∀ᵐ X ∂P.toMeasure, e (F (observe D X)) i = b (γ X) i := by
    let B := observe D ⁻¹' A i
    let C := {X | e (G X) i = true}
    have hm : MeasurableSet[regionSigma U] C :=
      ((measurable_pi_apply i).comp (e.measurable.comp hg)) (measurableSet_singleton true)
    let f : Field → ℝ := B.indicator (fun _ => 1)
    have hfm : AEStronglyMeasurable[regionSigma U] f P.toMeasure := by
      refine ⟨C.indicator (fun _ => 1), stronglyMeasurable_const.indicator hm, ?_⟩
      filter_upwards [he] with X hx
      simp only [f, Set.indicator, B, mem_preimage, A, C, mem_ofPred_eq,
        ← Function.comp_apply (f := F) (g := observe D), hx]
    have hi : Integrable f P.toMeasure :=
      (integrable_const _).indicator (measurable_observe _ (ha i))
    have hval := (hc (A i) (ha i)).trans
      (condExp_of_aestronglyMeasurable' (regionSigma_le U) hfm hi)
    filter_upwards [hval] with X hx
    change (k (γ X)).real (A i) = f X at hx
    cases h : e (F (observe D X)) i <;> simp [b, hx, f, B, A, h]
  refine ⟨e.symm ∘ b, e.symm.measurable.comp hb, ?_⟩
  filter_upwards [ae_all_iff.mpr step] with X hx
  exact e.eq_symm_apply.mpr (funext hx)

/-- The two sides of the conditional equation transform by the same
preimage. In particular the conditioning events are measured in the open
exterior of the inverse image, even for non-coordinate events. -/
theorem conditionalLaw_act (g : O) (h : E) {D : Domain}
    {κ : InteriorKernel (source g h D).val} {κ' : InteriorKernel D.val}
    {γ' : TraceMap}
    (hc : conditionalLaw P (source g h D).val (exterior (source g h D).val) γ κ)
    (hm : Measurable γ') (hr : ReadFrom (P.map (act g h)) (exterior D.val) γ')
    (hk : ∀ A : Set (Inside D.val), MeasurableSet A →
      ∀ᵐ X ∂P.toMeasure, (κ' (γ' (act g h X))).real A =
        (κ (γ X)).real (reindex g h D.val ⁻¹' A)) :
    conditionalLaw (P.map (act g h)) D.val (exterior D.val) γ' κ' := by
  intro A ha
  let f : Field → ℝ := (observe D.val ⁻¹' A).indicator fun _ => 1
  let q : Field → ℝ := fun Y => (κ' (γ' Y)).real A
  have hf : Measurable f := measurable_const.indicator (measurable_observe _ ha)
  have hq : Measurable q := (κ'.measurable_coe ha).ennreal_toReal.comp hm
  have hi (ν : State) : Integrable f ν.toMeasure :=
    (integrable_const _).indicator (measurable_observe _ ha)
  have hi' : Integrable (f ∘ act g h) P.toMeasure :=
    (hi (P.map (act g h))).comp_measurable (measurable_act g h)
  have he : q ∘ act g h =ᵐ[P.toMeasure]
      P.toMeasure[f ∘ act g h | regionSigma (exterior (source g h D).val)] :=
    EventuallyEq.trans (hk A ha) (hc _ (measurable_reindex g h D.val ha))
  have hqi : Integrable q (P.map (act g h)).toMeasure :=
    (integrable_map_measure hq.aestronglyMeasurable (measurable_act g h).aemeasurable).mpr
      (integrable_condExp.congr he.symm)
  apply ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le _) (hi _)
    (fun _ _ _ => hqi.integrableOn)
  · intro B hb _
    have hb' : MeasurableSet[regionSigma (exterior (source g h D).val)]
        (act g h ⁻¹' B) := by
      change MeasurableSet[regionSigma (exterior (move g h ⁻¹' D.val))] _
      rw [exterior_preimage]
      exact measurable_act_region g h _ hb
    have hb₀ := regionSigma_le _ _ hb
    rw [ProbabilityMeasure.toMeasure_map, setIntegral_map hb₀ hq.aestronglyMeasurable
      (measurable_act g h).aemeasurable, setIntegral_map hb₀ hf.aestronglyMeasurable
      (measurable_act g h).aemeasurable]
    exact (integral_congr_ae (ae_restrict_of_ae he)).trans
      (setIntegral_condExp (regionSigma_le _) hi' hb')
  · obtain ⟨v,hv,hv'⟩ := hr
    refine ⟨fun X => (κ' (v X)).real A,
      ((κ'.measurable_coe ha).ennreal_toReal.comp hv).stronglyMeasurable, ?_⟩
    filter_upwards [hv'] with X hx
    simp [q, hx]

end Ordered.Transport
end
