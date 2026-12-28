-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Classification
public import Ordered.Proofs.TransportSmears
public import Ordered.Proofs.TransportTilt

/-! Section 2. Euclidean covariance of the DLR equations.

The two inputs beyond the common trace laws are local equivalence on
buffered charts and equivariance of the interior kernels for almost every
reference trace. Neither input quantifies over Gibbs laws. The intrinsic
trace change of coordinates exists and is unique almost everywhere by
`exists_traceAction` and `TraceAction.unique`. The kernel comparison is
only needed for one sufficiently large pair of enclosing charts at a time.
The exceptional sets may depend on the motion and the domain. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

namespace Ordered.Transport

/-- The measure identity in Lemma 2.1, for a fixed source reference T.
The restriction of the transported field to D uses the coordinate map
`reindex` from its inverse image. -/
def Intertwines (K : Specification) (g : O) (h : E) (D : Domain)
    (T : State) (τ : Trace → Trace) : Prop :=
  ∀ᵐ z ∂T.toMeasure.map (K.trace (source g h D)),
    K.inside D (τ z) = (K.inside (source g h D) z).map (reindex g h D.val)

/-- The kernel hypothesis with no choice of trace representatives.
For arbitrarily large enclosing tori it suffices to compare the kernels
under any realization of the trace transport on these charts. -/
def KernelEquivariance (p : Parameters) (K : Specification) : Prop :=
  ∀ (g : O) (h : E) (D : Domain) (s₀ : ℕ),
    ∃ T ∈ referenceFamily p (source g h D) s₀, ∃ S ∈ referenceFamily p D s₀,
      ∀ τ, TraceAction K g h D T S τ → Intertwines K g h D T τ

/-- An eventwise variant. The exceptional set may also depend on the
individual interior event, and one may use any single trace reader. -/
def KernelEvents (p : Parameters) (K : Specification) : Prop :=
  ∀ (g : O) (h : E) (D : Domain) (s₀ : ℕ),
    ∃ T ∈ referenceFamily p (source g h D) s₀, ∃ S ∈ referenceFamily p D s₀,
      ∃ τ, TraceAction K g h D T S τ ∧
        ∀ A : Set (Inside D.val), MeasurableSet A →
          ∀ᵐ z ∂T.toMeasure.map (K.trace (source g h D)),
            (K.inside D (τ z)).real A =
              (K.inside (source g h D) z).real (reindex g h D.val ⁻¹' A)

variable {p : Parameters} {K : Specification} {P : State}

/-- Existence of the trace transport is proved using the source torus
conditional law and the two one-sided readings on the destination torus. -/
theorem KernelEquivariance.events (hk : KernelEquivariance p K)
    (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p) : KernelEvents p K := by
  obtain ⟨n,_,hl⟩ := hc
  intro g h D m
  obtain ⟨T,⟨s,hsm,he,ht⟩,S,⟨t,htm,he',hs⟩,hi⟩ := hk g h D (max n m)
  obtain ⟨τ,hτ⟩ := exists_traceAction hr he ht he' hs
    ((hl (source g h D)).2.1 s (le_trans (le_max_left _ _) hsm) he T ht).2
    (hl D).1 (Or.inl (Or.inl ⟨t,le_trans (le_max_left _ _) htm,he',hs⟩))
  refine ⟨T,⟨s,le_trans (le_max_right _ _) hsm,he,ht⟩,
    S,⟨t,le_trans (le_max_right _ _) htm,he',hs⟩,τ,hτ,?_⟩
  intro A hA
  filter_upwards [hi τ hτ] with z hz
  rw [hz]
  exact congrArg ENNReal.toReal (Measure.map_apply
    (μ := K.inside (source g h D) z) (measurable_reindex g h D.val) hA)

/-- Recover the kernel hypothesis from the high-mass conditional formulas
by transporting events and continuing one event at a time. -/
theorem ConditionalRatios.events (hq : ConditionalRatios p K)
    (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p) : KernelEvents p K := by
  obtain ⟨n,_,hl⟩ := hc
  intro g h D m
  obtain ⟨T,⟨s,hsm,he,ht⟩,S,⟨t,htm,he',hs⟩,⟨r⟩⟩ := hq g h D (max n m)
  have hT : T ∈ referenceFamily p (source g h D) n := ⟨s,le_trans (le_max_left _ _) hsm,he,ht⟩
  have hS : S ∈ referenceFamily p D n := ⟨t,le_trans (le_max_left _ _) htm,he',hs⟩
  obtain ⟨τ,hτ⟩ := exists_traceAction hr he ht he' hs
    ((hl (source g h D)).2.1 s (le_trans (le_max_left _ _) hsm) he T ht).2
    (hl D).1 (Or.inl (Or.inl hS))
  exact ⟨T,⟨s,le_trans (le_max_right _ _) hsm,he,ht⟩,
    S,⟨t,le_trans (le_max_right _ _) htm,he',hs⟩,τ,hτ,
    r.event hr hτ he ht he' hs (hl _).1 (hl D).1
      (Or.inl (Or.inl hT)) (Or.inl (Or.inl hS)) (fun _ h => ⟨Or.inr h, Or.inr h⟩)⟩

/-- Transport the DLR equation on each target domain. The source trace
law is dominated by the reference trace law by common interior recovery. -/
theorem dlr_map_of_events (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p)
    (hk : KernelEvents p K) (hp : DLR p K P) (g : O) (h : E) :
    DLR p K (P.map (act g h)) := by
  have hq := hr.normal_act hp.1 g h
  refine ⟨hq, ?_⟩
  obtain ⟨n,_,hl⟩ := hc
  intro D
  obtain ⟨T,hT,S,hS,τ,hτ,hi⟩ := hk g h D n
  obtain ⟨s,_,he,ht⟩ := id hT
  obtain ⟨t,_,he',hs⟩ := id hS
  have hγ := (hl (source g h D)).1
  have hγ' := (hl D).1
  have heq := hτ.on_normal hr hp.1 he ht he' hs hγ hγ'
    (Or.inl (Or.inl hT)) (Or.inl (Or.inl hS)) (Or.inr hp.1) (Or.inr hq)
  have ha := trace_ac hγ (Or.inr hp.1) (Or.inl (Or.inl hT))
    (hr.normal_ac hp.1 (source g h D).property.1.1 (source g h D).property.2 he ht)
  refine conditionalLaw_act g h (hp.2 (source g h D)) hγ'.1
    (hγ'.2.1 _ (Or.inr hq)).2 ?_
  intro A hA
  have hi' := ae_of_ae_map hγ.1.aemeasurable (ha.ae_le (hi A hA))
  filter_upwards [heq, hi'] with X hx hx'
  simp only [Function.comp_apply] at hx
  rw [hx]
  exact hx'

theorem dlr_map (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p)
    (hk : KernelEquivariance p K) (hp : DLR p K P) (g : O) (h : E) :
    DLR p K (P.map (act g h)) :=
  dlr_map_of_events hc hr (hk.events hc hr) hp g h

theorem covariant_of_events (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p)
    (hk : KernelEvents p K) : Covariant p K := by
  intro g h
  refine ⟨fun _ hp => dlr_map_of_events hc hr hk hp g h, ?_⟩
  intro Q hQ
  exact ⟨Q.map (act g.symm (-(g.symm h))),
    dlr_map_of_events hc hr hk hQ g.symm (-(g.symm h)), map_inverse g h Q⟩

/-- The class-level conclusion of Lemma 2.1, including surjectivity. -/
theorem covariant (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p)
    (hk : KernelEquivariance p K) : Covariant p K :=
  covariant_of_events hc hr (hk.events hc hr)

theorem covariant_of_ratios (hc : CommonTraceLaws p K) (hr : ReferenceEquivalence p)
    (hq : ConditionalRatios p K) : Covariant p K :=
  covariant_of_events hc hr (hq.events hc hr)

end Ordered.Transport
end
