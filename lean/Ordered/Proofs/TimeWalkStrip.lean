-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TimeWalk
public import Ordered.Proofs.Thermal.StripFlux
public import Ordered.Proofs.TimeWalkDistance

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! ## The remaining time-coordinate fields for a strip of half-period Mε

The two period interfaces are in `Ordered.Proofs.TimeWalk`. This module
also imports the strip definitions and identifies the interior indices
with their actual time sites.
-/

open Thermal

variable {N M : ℕ} {ε b : ℝ}

def embedT (N : ℕ) {M : ℕ} (k : Fin (M-1)) : ZMod N :=
  ((k.val+1:ℕ) : ZMod N)

theorem embedT_inj (even : N = 2*M) : Function.Injective (embedT N (M := M)) := by
  intro i j h
  have hi : i.val + 1 < N := by omega
  have hj : j.val + 1 < N := by omega
  have he := congrArg ZMod.val h
  simp only [embedT, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  exact Fin.ext (by omega)

theorem embedT_center [NeZero N] (even : N = 2*M) (i j : Fin (M-1)) :
    (embedT N j - embedT N i).valMinAbs = ((j.val+1:ℕ) : ℤ) - ((i.val+1:ℕ) : ℤ) := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_,?_,?_⟩
  · simp [embedT]
  · omega
  · omega

theorem embedT_dist [NeZero N] (even : N = 2*M) (he : 0 < ε) (i j : Fin (M-1)) :
    |stripTime M ε i - stripTime M ε j| = circle ε (embedT N i) (embedT N j) := by
  have habs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [circle, embedT_center even, habs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  unfold stripTime
  rw [← sub_mul, abs_mul, abs_of_pos he, mul_comm, abs_sub_comm]

theorem antipode (even : N = 2*M) (hbe : b = (N:ℝ)*ε) :
    circle ε (0:ZMod N) (M:ZMod N) = b / 2 := by
  have hm : M ≤ N / 2 := by omega
  rw [circle, sub_zero, ZMod.valMinAbs_natCast_of_le_half hm, Int.natAbs_natCast, hbe]
  have hn : (N : ℝ) = 2 * M := by exact_mod_cast even
  rw [hn]
  ring

theorem antipode_d1 (even : N = 2*M) (hbe : b = (N:ℝ)*ε) :
    b/2 ≤ circle ε (0:ZMod N) (M:ZMod N) := (antipode even hbe).symm.le

end Ordered.TimeWalk
