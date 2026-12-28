-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalSite
public import Ordered.Proofs.ThermalInfo
public import Ordered.Proofs.ThermalInfoConventions

/-! Combine the finite Gibbs pair estimates and the actual antipodal
information. The normalizations are those in the trace identity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal.Geometry
open ThermalTrace ThermalInfo Skeleton

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c) (hz : g.zhao)

theorem circle_entries : CircleEntries (g.dataOfPlanes hz) := by
  intro i j
  let A : TimeAction N ε w g.lam g.space.lap :=
    ⟨g.hN,g.step,g.space.heat.hw,g.pos,g.space.heat.hLx⟩
  change A.G g.start g.r 0 (0,i) (g.M,j) = g.reference N c.v 1 (0,i) (g.M,j)
  rw [← g.periodic_eq]
  change _ = pair (prodWeight N ε w) (prodLapMat N ε g.space.lap)
    (fun z => g.start z.2) (fun z => g.lam z.2) _ _
  rw [pair_gas _ _ _ _ (prodWeight_pos g.step g.space.heat.hw)
      (prodLapMat_is_GraphLaplacian g.hN g.space.heat.hLx) (fun z => g.pos z.2)]
  unfold TimeAction.G TimeAction.Z
  rw [show TimeAction.segment N g.start g.r 0 = (fun z => g.start z.2) by
    ext; simp [TimeAction.segment]]
  rfl

/-- DSS is the finite-spin external covariance comparison in the
convention with the diagonal removed from the interaction. -/
theorem info (hD : DSSZeroDiagonal (Fin (g.M-1) × I))
    (hs : StripEntries (g.dataOfPlanes hz)) :
    sliceInfo (g.dataOfPlanes hz) ≤ (g.dataOfPlanes hz).I_YZ_v :=
  ThermalInfo.hmi_dom _ hD.general hs (g.circle_entries hz)

structure Inputs where
  dss : DSSZeroDiagonal (Fin (g.M-1) × I)
  strip_pair : StripEntries (g.dataOfPlanes hz)
  first : ∀ s ∈ Set.Ioo (0:ℝ) 1, (g.dataOfPlanes hz).rangeAt (TimeWalk.heat (N := N) ε) s →
    (g.dataOfPlanes hz).compareAt (TimeWalk.heat (N := N) ε)
      (g.reference N c.v' 1) ((g.dataOfPlanes hz).G_b s)
  second : ∀ s ∈ Set.Ioo (0:ℝ) 1, (g.dataOfPlanes hz).rangeAt (TimeWalk.heat (N := 2*N) ε) s →
    (g.dataOfPlanes hz).compareAt (TimeWalk.heat (N := 2*N) ε)
      (g.reference (2*N) c.v' 1) ((g.dataOfPlanes hz).G_2b s)

def comparisons (p : g.Inputs hz) : ThermalTrace.Comparisons (g.dataOfPlanes hz) where
  information_le := g.info hz p.dss p.strip_pair
  first := p.first
  second := p.second

end Ordered.Thermal.Geometry
end
