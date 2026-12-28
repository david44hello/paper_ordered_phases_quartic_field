-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRestrictions
public import Ordered.Proofs.ScaleObserved
public import Ordered.Proofs.Collars
public import Ordered.Proofs.CollarsVolume
public import Ordered.Proofs.Profile
public import Ordered.Proofs.SpecChange
public import Ordered.Proofs.ThermalLoop
public import Ordered.Proofs.ThermalProfile
public import Ordered.Proofs.ProfileRingAssembly
public import Ordered.Proofs.LatitudeGeometry
public import Ordered.Proofs.LatitudeCanonicalBands
public import Ordered.Proofs.MeridianLoop
public import Ordered.Proofs.MeridianProcessLoop

/-! Section 23. The inserted paths of the loop law and the operators of its
retained intervals. Classical data of the cylinder are chosen once. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology
namespace Ordered
open SlabTransfer Pressure SlabTimes Angular WeakSlabs SlabPieces

namespace CylinderData

/-- Classical Green representation and the real spherical harmonic
resolution, chosen once for every radius. This supplies no estimates on
graph approximations and no finite-part identities. -/
abbrev Elliptic := ∀ R : ℝ, 1 ≤ R → FiniteParts.Flux.Resolution R

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {R : ℝ} {n : ℕ} {D : Traces} {P : Annulus G R D} {ρ : ℝ → G →L[ℂ] G}
    {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : SlabRotation μ} {J : Slice r ρ}
    {v : E}

section Observations
variable {lam mu b : ℝ} {hl : 0 < lam} {B : Profile.Budget}
    {W : Collars.Lattices lam mu} {d : ℕ → Traces}
    {cylinder : Profile.Cylinder R}
    (A : Profile.Annular.Data B W hl R b d cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i))
    (hc : Longitude.GaussianSites.DegreeFour) (i : ℕ)

local notation "lawAt" => (A.law a c cells hc i)

/-- The finite paths before tilt. It suffices to read truncated
longitude functions before and after ordinary translation of longitude. -/
structure Insertions (p : Pieces S P J n) where
  x : (lawAt).Ω → Fin (n+1) → S
  measurable : Measurable x
  posA : SewnPath.Positive p.A
  posB : SewnPath.Positive p.B
  prob : SewnPath.RectangleLaw (Y := fun _ => S) (lawAt).law.toMeasure x p.A p.B p.events
    (fun i => (p.gaps i).op) (D.mass R)
  reads : ∀ j, A.Restriction a c cells hc i j (p.σ j)
    (fun ω => x ω j) ((p.paths j).action.act (angle n))

variable {A a c cells hc i} in
def Insertions.rectangles {p : Pieces S P J n} (h : Insertions A a c cells hc i p)
    (hR : 0 < R) (hn : 0 < n) : p.Rectangles lawAt c (a.rotation (angle n)) where
  x := h.x
  measurable := h.measurable
  posA := h.posA
  posB := h.posB
  prob := h.prob
  read j := (A.coordinates a c cells hc i (h.reads j)).localRead hR hn

def PathsAt (P : Annulus G R D)
    (ρ : ℝ → G →L[ℂ] G) (n : ℕ) : Prop :=
  ∃ (X S : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace S)
    (μ : ProbabilityMeasure X) (r : SlabRotation μ.toMeasure)
    (J : Slice r ρ) (p : Pieces S P J n), Nonempty (Insertions A a c cells hc i p)

variable {A a c cells hc i} in
theorem PathsAt.events (h : PathsAt A a c cells hc i P ρ n) (hR : 0 < R) (hn : 0 < n) :
    Matched.LoopEvents lawAt c (a.rotation (angle n)) P ρ n := by
  obtain ⟨X,S,mX,mS,μ,r,J,p,⟨h⟩⟩ := h
  exact ⟨X,S,mX,mS,μ,r,J,p,⟨h.rectangles hR hn⟩⟩

end Observations

end CylinderData
end Ordered
end
