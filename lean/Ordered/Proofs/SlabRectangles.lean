-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Matched
public import Ordered.Proofs.SewnPathKernel

/-! Section 23 to Section 24. Retain path pieces by inserting one
event on each interval. The joint density and all tilted identities
are then consequences. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped ENNReal
namespace Ordered
open SlabTransfer Pressure SlabTimes Angular WeakSlabs SlabPieces

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {R : ℝ} {n : ℕ} {D : Traces} {P : Annulus G R D} {ρ : ℝ → G →L[ℂ] G}
    {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : SlabRotation μ} {J : Slice r ρ}
    {L : RingLaw} {c : E} {g : O}

namespace SlabPieces.Pieces

variable (p : Pieces S P J n)

/-- The Riesz operator for a bounded indicator insertion on a paired
interval. All event probabilities use unconditioned path pieces. -/
def events : Fin (n+1) → Set S → SewnPath.Op μ :=
  SewnPath.inserted (Z := fun _ => S) (τ := p.σ) (L := fun i => (p.paths i).K)
    (U := fun i => (p.paths i).op) (fun i => (p.paths i).endpoints)
    (fun i => (p.paths i).matrix)

/-- The normalization here is that of the full reflected loop. The
individual observations are read by restriction and longitude rotation. -/
structure Rectangles (L : RingLaw) (c : E) (g : O) where
  x : L.Ω → Fin (n+1) → S
  measurable : Measurable x
  posA : SewnPath.Positive p.A
  posB : SewnPath.Positive p.B
  prob : SewnPath.RectangleLaw (Y := fun _ => S) L.law.toMeasure x p.A p.B p.events
    (fun i => (p.gaps i).op) (D.mass R)
  read : ∀ i : Fin (n+1), SlabReadings.Local L c g R n i.val (p.σ i)
    (fun ω => x ω i) ((p.paths i).action.act (angle n))

def Rectangles.restriction (h : p.Rectangles L c g) : p.Restriction L c g where
  x := h.x
  measurable := h.measurable
  jointLaw := SewnPath.joint_of_endpoints (Z := fun _ => S) (τ := p.σ)
    (L := fun i => (p.paths i).K) (U := fun i => (p.paths i).op)
    (D := fun i => (p.gaps i).K) (G := fun i => (p.gaps i).op)
    (fun i => (p.paths i).endpoints) (fun i => (p.paths i).matrix)
    (fun i => (p.gaps i).matrix) h.posA h.posB (D.mass_pos R) h.measurable h.prob
  read := h.read

end SlabPieces.Pieces

namespace Matched

def LoopEvents (L : RingLaw) (c : E) (g : O) (P : Annulus G R D)
    (ρ : ℝ → G →L[ℂ] G) (n : ℕ) : Prop :=
  ∃ (X S : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace S)
    (μ : ProbabilityMeasure X) (r : SlabRotation μ.toMeasure)
    (J : Slice r ρ) (p : Pieces S P J n), Nonempty (p.Rectangles L c g)

theorem LoopEvents.disintegrates (h : LoopEvents L c g P ρ n) : Disintegrates L c g P ρ n := by
  obtain ⟨X,S,mX,mS,μ,r,J,p,⟨h⟩⟩ := h
  exact ⟨X,S,mX,mS,μ,r,J,p,⟨h.restriction p⟩⟩

end Matched
end Ordered
end
