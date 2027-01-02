-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Definitions
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
-- Modified for eventwise conditional laws and chosen one-sided trace approximations.
public import QuarticField.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped ContDiff ENNReal



theorem measurable_translateField (z : Space) : Measurable (translateField z) :=
  Measurable.of_eval fun f => measurable_pi_apply (translateTest z f)


def UnitSmear (f : Test) := (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1



def pair (P : State) (f g : Test) (z : Space) : ℝ :=
  ∫ X, X f * X (translateTest z g) ∂(P : Measure Field)

def PowerBounds (F : Space → ℝ) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 0 < R ∧ ∀ z, R ≤ ‖z‖ →
    c / (‖z‖ * Real.sqrt ‖z‖) ≤ F z ∧ F z ≤ C / ‖z‖

def CriticalDecay (P : State) : Prop :=
  HasMean P 0 ∧ ∀ f g, UnitSmear f → UnitSmear g →
    (∀ z, Integrable (fun X => X f * X (translateTest z g)) (P : Measure Field)) ∧
    PowerBounds (pair P f g) ∧ (∀ z, 0 ≤ pair P f g z) ∧
    (∫⁻ z, ENNReal.ofReal (pair P f g z)) = ⊤

/-- Theorem 7.1. Requiring a nonempty set bounded from below rules out
the default real infimum of the empty set and of an unbounded set. -/
def PhaseBoundary (p : Parameters) (K : Specification) : Prop :=
  (hotMasses p).Nonempty ∧ BddBelow (hotMasses p) ∧
  hotMasses p = Ioi (criticalMass p) ∧
  (p.field = 0 →
    ((∃! P, DLR p K P) ↔ criticalMass p ≤ p.mass) ∧
    (p.mass < criticalMass p → ∃ P Q, DLR p K P ∧ DLR p K Q ∧ P ≠ Q ∧
      Invariant P ∧ Invariant Q ∧ Opposite P Q) ∧
    (p.mass = criticalMass p → ∀ P, DLR p K P → CriticalDecay P))



abbrev traceSigma (γ : TraceMap) : MeasurableSpace Field :=
  MeasurableSpace.comap γ inferInstance

/-- Conditional independence expressed by the conditional-probability
identity. The ambient product of all test coordinates need not be standard Borel. -/
def Separated (P : State) (D : Set Space) (γ : TraceMap) : Prop :=
  let μ : Measure Field := P.toMeasure
  ∀ A B : Set Field, MeasurableSet[regionSigma D] A →
    MeasurableSet[regionSigma (exterior D)] B →
    μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | traceSigma γ] =ᵐ[μ]
      μ[A.indicator (fun _ => (1 : ℝ)) | traceSigma γ] * μ[B.indicator (fun _ => (1 : ℝ)) | traceSigma γ]

def SpatialMarkov (P : State) : Prop := ∀ D, Regular D →
  ∃ γ, SharpTrace D {P} γ ∧ Separated P D γ

/-- Theorem 9.1 puts no common unbounded-domain kernel across phases. -/
def UnboundedMarkov (p : Parameters) (K : Specification) : Prop :=
  (∃ lo hi, Endpoints p K lo hi) ∧
  (∀ lo hi, Endpoints p K lo hi → SpatialMarkov lo ∧ SpatialMarkov hi) ∧
  ((∃! P, DLR p K P) → ∀ P, DLR p K P → SpatialMarkov P)

theorem unique_separated {p : Parameters} {K : Specification}
    (hex : ∃ lo hi, Endpoints p K lo hi)
    (hend : ∀ lo hi, Endpoints p K lo hi → SpatialMarkov lo ∧ SpatialMarkov hi)
    (hu : ∃! P, DLR p K P) (P : State) (hP : DLR p K P) : SpatialMarkov P := by
  obtain ⟨lo, hi, h⟩ := hex
  rw [hu.unique hP h.1]
  exact (hend _ _ h).1

end QuarticField
end
