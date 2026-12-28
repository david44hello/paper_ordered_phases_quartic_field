-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabGeometry
public import Ordered.Proofs.Classification
public import Ordered.Inputs.Published
public import Ordered.Proofs.Slabs
public import Ordered.Proofs.TransportGeometry

/-! A single readable trace for the finite law and a whole-space comparison
state. For a fixed interior rotation, compare the two predictions under the
isometry-invariant endpoint first. Absolute continuity then transports the
identity through the slab. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
namespace Ordered
open Transport

variable {p : Parameters} {K : Specification} {lo hi P T : State} {H : ℝ}
  {W : Set Space} {D : Domain} {γ : TraceMap} {c : E} {g : O}

theorem transfer_local {X : Type} [MeasurableSpace X] [MeasurableEq X]
    {f h : Field → X} (ha : marginal P W ≪ marginal T W)
    (hf : Measurable[regionSigma W] f) (hh : Measurable[regionSigma W] h)
    (he : f =ᵐ[T.toMeasure] h) : f =ᵐ[P.toMeasure] h := by
  have hs : MeasurableSet[regionSigma W] {Y | ¬ f Y = h Y} :=
    (measurableSet_eq_fun hf hh).compl
  obtain ⟨A,hm,heq⟩ := hs
  rw [EventuallyEq,ae_iff,← heq] at he ⊢
  rw [← Measure.map_apply (measurable_observe W) hm] at he ⊢
  exact ha he

/-- Read a countable trace from the same thin open shell for both laws.
It suffices to choose one large auxiliary torus for this fixed shell. -/
theorem common_chart (pub : Goel p K lo hi) (hp : NormalInside p P H)
    (hγ : ChartTrace p K D H P γ)
    (ho : IsOpen W) (hb : Bornology.IsBounded W) (hs : frontier D.val ⊆ W)
    (hw : closure W ⊆ B H) :
    marginal P W ≪ marginal hi W ∧
    ∃ read : TraceMap, Measurable[regionSigma W] read ∧
      read =ᵐ[P.toMeasure] γ ∧ read =ᵐ[hi.toMeasure] K.trace D := by
  obtain ⟨s₀, hT, hk⟩ := pub.common
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hγ.2 W ho hs hw)
  obtain ⟨s,hsm,hj,center,henc⟩ :=
    encloses_large (hb.union D.property.2) (max m s₀)
  have heW : Encloses W s := ⟨center,(closure_mono subset_union_left).trans henc⟩
  have heD : Encloses D.val s := ⟨center,(closure_mono subset_union_right).trans henc⟩
  have hss := (le_max_right m s₀).trans hsm
  obtain ⟨T,href⟩ := (hT s hss hj).exists
  obtain ⟨f,hf,hfp,hft⟩ := hm s ((le_max_left m s₀).trans hsm) heD T href
  have hh := pub.endpoints.2.1
  have hbox := (pub.box hi).mpr hh
  have hpt := (pub.comparison.normal_iff ⟨hi,hbox⟩ ho hb heW href).mp (hp W ho hb hw)
  obtain ⟨a,_,hc⟩ := pub.comparison W ho hb s T heW href
  obtain ⟨hle,hge⟩ := hc hi hbox
  have hht : marginal hi W ≪ marginal T W :=
    (Measure.absolutelyContinuous_of_le hle).trans (Measure.AbsolutelyContinuous.rfl.smul_left a)
  have hth : marginal T W ≪ marginal hi W :=
    (Measure.absolutelyContinuous_of_le hge).trans (Measure.AbsolutelyContinuous.rfl.smul_left a)
  have obs : Measurable[regionSigma W] (observe W) := Measurable.of_comap_le le_rfl
  refine ⟨hpt.trans hth,f ∘ observe W,hf.comp obs,hfp,?_⟩
  obtain ⟨f',hf',hft',hhi⟩ := (hk D).1.read_pair
    (Or.inl (Or.inl ⟨s,hss,heD,href⟩)) (Or.inr hh.1) ho hs
  exact (transfer_local hht (hf.comp obs) (hf'.comp obs) (hft.trans hft'.symm)).trans hhi

theorem rotate_region (hs : move g (c - g c) ⁻¹' W = W) :
    @Measurable Field Field (regionSigma W) (regionSigma W) (rotate c g) := by
  have h := measurable_act_region g (c-g c) W
  rw [hs] at h
  exact h

theorem rotate_inverse (c : E) (g : O) (X : Field) :
    rotate c g.symm (rotate c g X) = X := by
  simpa only [map_sub,LinearIsometryEquiv.symm_apply_apply,neg_sub,rotate] using
    inverse_act g (c-g c) X

/-- Pull conditional expectations through an isometry that preserves both
the reference law and the conditioning region. -/
theorem rotate_prediction (he : Euclidean hi) {F : Field → ℝ}
    (hm : Measurable F) (hf : Integrable F hi.toMeasure)
    (hs : move g (c - g c) ⁻¹' W = W)
    (hs' : move g.symm (c - g.symm c) ⁻¹' W = W) :
    (hi.toMeasure[F | regionSigma W]) ∘ rotate c g =ᵐ[hi.toMeasure]
      hi.toMeasure[F ∘ rotate c g | regionSigma W] := by
  have preserve : MeasurePreserving (rotate c g) hi.toMeasure hi.toMeasure := by
    refine ⟨measurable_act _ _, ?_⟩
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg ProbabilityMeasure.toMeasure (he _ _)
  have hcond : Measurable[regionSigma W] (hi.toMeasure[F | regionSigma W]) :=
    stronglyMeasurable_condExp.measurable
  have comp {f : Field → ℝ} (h : Integrable f hi.toMeasure) :
      Integrable (f ∘ rotate c g) hi.toMeasure := by
    have h' : Integrable f (hi.toMeasure.map (rotate c g)) := by rwa [preserve.map_eq]
    exact h'.comp_measurable preserve.measurable
  apply ae_eq_condExp_of_forall_setIntegral_eq (regionSigma_le W)
    (comp hf) (fun _ _ _ => (comp integrable_condExp).integrableOn)
  · intro A ha _
    let V := rotate c g.symm ⁻¹' A
    have hv : MeasurableSet[regionSigma W] V := rotate_region hs' ha
    have heq : rotate c g ⁻¹' V = A := by ext x; simp only [V,mem_preimage,rotate_inverse]
    have pullback (f : Field → ℝ) (mf : Measurable f) :
        (∫ X in A, (f ∘ rotate c g) X ∂hi.toMeasure) = ∫ X in V, f X ∂hi.toMeasure := by
      have h := setIntegral_map (μ := hi.toMeasure) (regionSigma_le W _ hv)
        mf.aestronglyMeasurable preserve.measurable.aemeasurable
      rw [preserve.map_eq,heq] at h
      exact h.symm
    exact (pullback _ (hcond.mono (regionSigma_le _) le_rfl)).trans
      ((setIntegral_condExp (regionSigma_le W) hf hv).trans (pullback F hm).symm)
  · exact (hcond.comp (rotate_region hs)).stronglyMeasurable.aestronglyMeasurable

end Ordered
end
