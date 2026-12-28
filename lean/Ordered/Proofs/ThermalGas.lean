-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalLines
public import Ordered.Proofs.PhysicalSpin
public import Ordered.Proofs.PhysicalSpinDSS
public import Ordered.Proofs.PhysicalStrip

/-! Relate the comparison in counting coordinates to the kernel in
volume coordinates. There is one and the same Gibbs pair. -/
@[expose] public section
noncomputable section
open Set
namespace Ordered.PhysicalSpin
open Thermal

variable {I : Type} [Fintype I] {w k r : I → ℝ} {L : I → I → ℝ}

theorem pair_skeleton (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (r : I → ℝ) :
    Skeleton.pair w L r k = pair w k r L := by
  funext i j
  rw [Skeleton.pair_gas w L r k hw hL hk]
  exact (pair_eq (M := Kinetic.gas hw hL hk) hL rfl r i j).symm

end Ordered.PhysicalSpin

namespace Ordered.Thermal.Geometry
open Skeleton PhysicalSpin ThermalInfo

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c) (hz : g.zhao)

theorem identifies {J : ℕ} [NeZero J] (hj : 2 ≤ J) :
    g.reference J c.v' 1 =
      PhysicalSpin.pair (prodWeight J ε w) (fun z => g.lam z.2)
        (periodMass (g.dataOfPlanes hz) J) (prodLapMat J ε g.space.lap) := by
  rw [reference,Product.one]
  exact pair_skeleton (prodWeight_pos g.step g.space.heat.hw)
    (prodLapMat_is_GraphLaplacian hj g.space.heat.hLx) (fun z => g.pos z.2) _

/-- The signed-source covariance comparison at one reference mass
for each period. The third moment bound is proved on the finite graph. -/
def referenceBounds (j : ℕ) [NeZero j] : Prop :=
  PhysicalSpin.DSS (prodWeight j ε w) (fun z => g.lam z.2)
    (periodMass (g.dataOfPlanes hz) j) (prodLapMat j ε g.space.lap)

theorem periods (h : g.referenceBounds hz N) (h' : g.referenceBounds hz (2*N)) :
    PeriodBounds (g.dataOfPlanes hz) :=
  PeriodInput.bounds (u := g.dataOfPlanes hz)
    ⟨g.identifies hz g.hN,g.identifies hz (by have := g.hN; omega),h,h'⟩

structure SpinData : Prop where
  dss : DSSZeroDiagonal (Fin (g.M-1) × I)
  short : g.referenceBounds hz N
  long : g.referenceBounds hz (2*N)

def spin_inputs (h : g.SpinData hz) : g.Inputs hz where
  dss := h.dss
  strip_pair := PhysicalStrip.stripEntries g hz
  first s hs _ := (g.periods hz h.short h.long).periods.field s ⟨hs.1.le,hs.2.le⟩
  second s hs _ := (g.periods hz h.short h.long).periods.field' s ⟨hs.1.le,hs.2.le⟩

end Ordered.Thermal.Geometry
end
