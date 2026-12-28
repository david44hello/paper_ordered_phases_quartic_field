-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderData


@[expose] public section
open QuarticField Set
namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi : State}

/-- Theorem 1.1. At positive coupling and zero field below critical mass, given Goel, Surface.Inputs,
TorusInputs, PeroniWeber, PeriodicInputs and Thermal.Laws, as well as the unfinished cylinder construction,
every locally normal Gibbs state is a convex mixture of the ordered endpoints
hi and lo with a unique coefficient in [0,1] multiplying hi. Every such
state is invariant under all Euclidean isometries. -/
theorem classification_of_cylinder (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (tori : TorusInputs p) (pw : PeroniWeber p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p) (laws : Thermal.Laws)
    (h : CylinderData.Built p laws) :
    Classification p K lo hi := by
  obtain ⟨_,_,hA,hB,hm⟩ := h.matched
  exact classification_from_matched pub surface tori pw hsub z hA hB hm

/-- Theorem 3.1. At positive coupling and any real mass, given the zero-field inputs from Goel
and, below critical mass, the lattice cut and distance estimates of Goel
and periodic inputs from Goel and Zhao, the translation-invariant locally normal Gibbs
states are exactly the convex mixtures of hi and lo. The two endpoints
coincide at and above critical mass. -/
theorem invariant_states (pub : Goel p K lo hi)
    (below : p.mass < criticalMass p → Surface.Inputs p ∧ PeriodicInputs p) :
    (∀ P, DLR p K P ∧ Invariant P ↔ ∃ t ∈ Icc (0 : ℝ) 1, Mix hi lo P t) ∧
    (criticalMass p ≤ p.mass → hi = lo) :=
  Invariant.theorem_3_1 pub fun h => block_data pub (below h).1 h (below h).2

/-- Theorem 25.1. At positive coupling, any real mass and zero field, given Goel, Surface.Inputs,
TorusInputs, PeroniWeber and Thermal.Laws, as well as the unfinished cylinder construction, both the
derivative and total variation estimates hold for Interior laws, including
the ChartTrace condition. The derivative uses SmoothLocal tests. Both use
the radii specified in Gradient and TranslationBound. The constants are
uniform over specifications and endpoints satisfying Goel at those parameters. -/
theorem finite_ball_of_cylinder (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (tori : TorusInputs p) (pw : PeroniWeber p) (laws : Thermal.Laws)
    (h : CylinderData.Built p laws) :
    UniformQuantitative p := by
  obtain ⟨_,_,hA,hB,hm⟩ := h.matched
  exact (finite_ball_from_matched pub surface tori pw hA hB hm).uniform pub

end Ordered
