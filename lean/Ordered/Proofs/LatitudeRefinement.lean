-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeProbe
public import Ordered.Proofs.ScaleObserved
public import Ordered.Proofs.ScalePhysicalPair
public import Ordered.Proofs.ProfileRingAssembly

/-! The inner ring limit for the first-arc observation law. Only the
comparison to the second graph on joint diagonals uses scale data. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}
    {cylinder : Cylinder R} (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour)

def fixed (i : ℕ) := model A.kernel (A.two i) hl mu

def probe (i : ℕ) (f : ↥(regionTests (annulus c R))) :=
  (cells i).probe a c f.val (A.fixed i)

def sampled (i : ℕ) :=
  let P := A.fixed i
  P.sampledLaw (variableMass A.kernel hl mu) false (fine_full P.pos) (steps_full P.pos)
    (A.probe a c cells i) hc

def law (i : ℕ) :=
  let P := A.fixed i
  P.observedLaw (variableMass A.kernel hl mu) false (fine_full P.pos) (steps_full P.pos)
    (A.probe a c cells i) hc

theorem inner_limit (i k : ℕ) (f : Fin k → ↥(regionTests (annulus c R))) :
    Tendsto (fun j => Bulk.vector (A.sampled a c cells hc i j) f) atTop
      (𝓝 (Bulk.vector (A.law a c cells hc i) f)) :=
  (A.fixed i).observations (variableMass A.kernel hl mu) false (fine_full (A.fixed i).pos)
    (steps_full (A.fixed i).pos) (A.probe a c cells i) hc k f

def Diagonals (r : ℕ → RingLaw) : Prop :=
  ∃ lower : ℕ → ℕ, ∀ j : ℕ → ℕ, (∀ n, lower n ≤ j n) → Tendsto j atTop atTop →
    ∀ k (f : Fin k → ↥(regionTests (annulus c R))), ScaleEvolution.MeshPair
      (fun i => Bulk.vector (r i) f) (fun i => Bulk.vector (A.sampled a c cells hc i (j i)) f)

theorem refined {r : ℕ → RingLaw} (hr : A.Diagonals a c cells hc r)
    (T : ScaleEvolution.Calculus) :
    ScaleMatching.Refinements r (A.law a c cells hc) (annulus c R) := by
  obtain ⟨lower,hr⟩ := hr
  refine ⟨fun i j => A.sampled a c cells hc i (lower i + j),?_,?_⟩
  · intro i k f
    exact (A.inner_limit a c cells hc i k f).comp (tendsto_atTop_mono
      (fun j => Nat.le_add_left j (lower i)) tendsto_id)
  · intro j hj k f
    exact (hr (fun i => lower i + j i) (fun i => Nat.le_add_right _ _)
      (tendsto_atTop_mono (fun i => Nat.le_add_left _ _) hj) k f).coupled T

end Ordered.Profile.Annular.Data
end
