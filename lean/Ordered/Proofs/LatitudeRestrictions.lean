-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeCutoff
public import Ordered.Proofs.LatitudeRead

/-! The slab data on the physical annular law require the restrictions
of the cutoff fields. Their limiting readings follow from the law. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology Real
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs Latitude SlabTimes

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}
    {cylinder : Cylinder R} (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour)
    (i : ℕ)

def cutoff (z : (A.law a c cells hc i).Ω) (m : ℕ) : Cells.Values (A.count i) :=
  let P := A.fixed i
  let Q := P.changing (variableMass A.kernel hl mu) false (fine_full P.pos) (steps_full P.pos)
  Regular.unpack P (Q.limit m) z

theorem read (f : Test) (hf : f ∈ regionTests (annulus c R)) :
    ∀ᵐ z ∂(A.law a c cells hc i).law.toMeasure,
      Tendsto (fun m => (cells i).toCells.level a c R f (A.cutoff a c cells hc i z m))
        atTop (𝓝 ((A.law a c cells hc i).lift z f)) := by
  let P := A.fixed i
  let V := variableMass A.kernel hl mu
  have h := (P.jointLimit V false (fine_full P.pos) (steps_full P.pos)).limit
  have hz := (P.varying_loop V false (fine_full P.pos) (steps_full P.pos) hc).positive.2
  exact (cells i).read_limit a c P _ h hz (⟨f,hf⟩ : ↥(regionTests (annulus c R)))

variable {n : ℕ} {S : Type} [MeasurableSpace S]

structure Restriction (j : Fin (n+1)) (σ : Measure S)
    (x : (A.law a c cells hc i).Ω → S) (T : S → S) where
  piece : S → ℕ → Cells.Values (A.count i)
  measurable : ∀ (f : Test) (m : ℕ),
    Measurable (fun y => (cells i).toCells.level a c R f (piece y m))
  periodic : ∀ᵐ y ∂σ, ∀ m l t, Function.Periodic (piece y m l t) (2*Real.pi)
  rotate : ∀ᵐ y ∂σ, ∀ m, ∀ᵐ t : ℝ, ∀ l θ,
    piece (T y) m l t θ = piece y m l t (θ - angle n)
  agree : ∀ᵐ z ∂(A.law a c cells hc i).law.toMeasure, ∀ m, ∀ᵐ t : ℝ, ∀ l θ,
    t ∈ Ioo (start R j) (stop R j) → piece (x z) m l t θ = A.cutoff a c cells hc i z m l t θ

def coordinates {j : Fin (n+1)} {σ : Measure S} {x : (A.law a c cells hc i).Ω → S}
    {T : S → S} (r : A.Restriction a c cells hc i j σ x T) :
    Latitude.Coordinates (cells i).toCells a c R (A.law a c cells hc i) j σ x T where
  full := A.cutoff a c cells hc i
  piece := r.piece
  measurable := r.measurable
  periodic := r.periodic
  rotate := r.rotate
  agree := r.agree
  limit := A.read a c cells hc i

end Ordered.Profile.Annular.Data
end
