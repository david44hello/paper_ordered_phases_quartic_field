-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoEmbedding
public import Ordered.Proofs.ThermalInfoCore
public import Ordered.Proofs.ThermalInfoMixed

/-! Use the general finite-spin DSS input on the pinned graph.
The short-period law and the conditional strip measures are constructed,
with all normalizers included. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

namespace Strip
open ProbabilityTheory

variable {I : Type} [Fintype I] (D : Action I) (m : ℕ) (x y : Slice I)

theorem facing (i j : I) :
    covariance (fun u => u (0,i)) (fun u => u (Fin.last m,j)) (spins D m x y) =
      connected D m x y i j := by
  rw [spins,covariance_map_equiv]
  rfl

variable [DecidableEq I] {N : ℕ} [NeZero N] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}
    {m : ℕ} (hn : N = (m+2)+(m+2))
    (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

theorem zero_model :
    (graph a d r s hn).law 0 (spins (ofTime a d r s) m 0 0) := by
  simpa only [external_zero] using bridge_model hn a d r s 0 0

include hn in
theorem zero_connected (i j : I) :
    connected (ofTime a d r s) m 0 0 i j = zeroPair (ofTime a d r s) m i j := by
  let D := ofTime a d r s
  have he : (∫ u, firstRow m i u ∂D.bridge (m+1) (0,0)) = 0 := by
    have h := (graph a d r s hn).mean_zero (zero_model hn a d r s) (0,i)
    rw [spins,integral_map_equiv] at h
    exact h
  change connected D m 0 0 i j = zeroPair D m i j
  rw [connected,covariance_eq_sub (first_mem D m 0 0 i) (last_mem D m 0 0 j),he,zero_mul,sub_zero]
  rfl

include hn in
theorem domination (dss : DingSongSun (Site I m)) :
    DSS (ofTime a d r s) m := by
  intro x y i j
  have h := dss (graph a d r s hn) _ _ _
    (bridge_model hn a d r s x y) (zero_model hn a d r s) (0,i) (Fin.last m,j)
  rw [facing,facing,zero_connected hn] at h
  exact h

end Strip
end Ordered.ThermalInfo
end
