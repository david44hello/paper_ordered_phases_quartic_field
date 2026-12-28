-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Orthants
public import QuarticField.Convexity

/-! The specification and endpoints at zero field. The mass parameter is unrestricted
except for the explicit subcritical alternative. -/
@[expose] public section
noncomputable section
open QuarticField MeasureTheory Set
namespace Ordered

/-- The trace and eventwise conditional laws. A single event at a time is
essential on the ambient product of all test coordinates. No transition on
non-distributional inputs is required. -/
def CommonTraceLaws (p : Parameters) (K : Specification) : Prop :=
  ∃ s₀ : ℕ, (∀ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) → ∃! T, Reference p s T) ∧
    ∀ D : Domain,
      SharpTrace D.val ((referenceFamily p D s₀ ∪ {P | BoxLimit p P}) ∪
        {P | LocallyNormal p P}) (K.trace D) ∧
      (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
        ReadFrom P (periodicExterior s D.val) (K.trace D) ∧
        conditionalLaw P D.val (periodicExterior s D.val) (K.trace D) (K.inside D)) ∧
      ProbabilityTheory.IsMarkovKernel (K.inside D)

theorem convex_of_trace {p : Parameters} {K : Specification}
    (hc : CommonTraceLaws p K) (hex : ∃ P, BoxLimit p P) (hd : UniformDensities p) :
    GibbsConvex p K := by
  obtain ⟨_, _, htr⟩ := hc
  intro P Q hp hq t ht
  obtain ⟨R, h⟩ := Mix.exists_state P Q ht
  have hr := h.normal ht hp.1 hq.1 hd hex
  refine ⟨R, ⟨hr, ?_⟩, h⟩
  intro D
  exact h.conditional (hp.2 D) (hq.2 D) ((htr D).1.2.1 R (Or.inr hr)).2

/-- The parts used from [G] Theorems 1.1 and 7.1, Lemma 3.3 and Propositions
5.1 and 8.1. The torus fields, critical mass and bounded-domain kernel
equations are those in QuarticField. No isometry covariance is included. -/
structure Goel (p : Parameters) (K : Specification) (lo hi : State) : Prop where
  zeroField : p.field = 0
  common : CommonTraceLaws p K
  box : ∀ P, BoxLimit p P ↔ DLR p K P
  comparison : UniformDensities p
  nonempty : (hotMasses p).Nonempty
  lower : BddBelow (hotMasses p)
  endpoints : Endpoints p K lo hi
  plusInvariant : Invariant hi
  minusInvariant : Invariant lo
  below : p.mass < criticalMass p → Opposite hi lo
  phase : (∃! P, DLR p K P) ↔ criticalMass p ≤ p.mass
  compact : GibbsCompact p K

end Ordered
end
