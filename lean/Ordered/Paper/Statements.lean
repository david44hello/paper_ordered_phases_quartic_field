-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltAssembly
public import Ordered.Proofs.Conclusions


@[expose] public section
open QuarticField Set
namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi : State}

/-- Theorem 1.1. At positive coupling and zero field below critical mass, given the outside inputs
Goel, Surface.Inputs, TorusInputs,
PeroniWeber, PeriodicInputs, Thermal.Laws, CylinderData.Elliptic and ScaleEvolution.Calculus,
every locally normal Gibbs state is a convex mixture of the ordered endpoints
hi and lo with a unique coefficient in [0,1] multiplying hi. Every such
state is invariant under all Euclidean isometries. -/
theorem classification_of_inputs
    (pub : Goel p K lo hi) (surface : Surface.Inputs p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p) (laws : Thermal.Laws)
    (E₀ : CylinderData.Elliptic) (T : ScaleEvolution.Calculus) : Classification p K lo hi :=
  classification_of_cylinder pub surface tori pw hsub z laws E₀ T
    (Profile.Built.exists_built pub.zeroField surface laws E₀ T)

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

/-- Theorem 25.1. At positive coupling, zero field and any real mass, given the outside inputs
Goel, Surface.Inputs, TorusInputs,
PeroniWeber, Thermal.Laws, CylinderData.Elliptic and ScaleEvolution.Calculus,
both the derivative and total variation estimates hold for Interior laws with
the radii specified in Gradient and TranslationBound. The constants are
uniform over admissible specifications at those parameters. -/
theorem finite_ball_of_inputs
    (pub : Goel p K lo hi) (surface : Surface.Inputs p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (laws : Thermal.Laws) (E₀ : CylinderData.Elliptic) (T : ScaleEvolution.Calculus) :
    UniformQuantitative p :=
  finite_ball_of_cylinder pub surface tori pw laws E₀ T
    (Profile.Built.exists_built pub.zeroField surface laws E₀ T)

end Ordered
