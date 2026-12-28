-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TimeWalkFlow
public import Ordered.Proofs.TimeWalkDistance

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! ## Projection of the double walk onto the base circle -/

variable {N : ℕ} [NeZero N] {ε : ℝ}

theorem period_ne : (N : ZMod (2*N)) ≠ 0 := by
  intro h
  have hN := NeZero.pos N
  have := Nat.le_of_dvd hN ((ZMod.natCast_eq_zero_iff N (2*N)).mp h)
  omega

theorem rep_disjoint (x y : ZMod N) : rep x ≠ rep y + (N : ZMod (2*N)) := by
  intro h
  have hxy := congrArg (proj N) h
  rw [proj_rep, proj_shift] at hxy
  subst y
  have hh := add_left_cancel (show rep x + (N : ZMod (2*N)) = rep x + 0 by rw [← h, add_zero])
  exact period_ne hh

theorem proj_kernel (x : ZMod (2*N)) (hx : proj N x = 0) :
    x = 0 ∨ x = (N : ZMod (2*N)) := by
  have hd : N ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (proj N), ZMod.natCast_zmod_val, hx]
  obtain ⟨k,hk⟩ := hd
  have h : k < 2 := by
    have hu := x.val_lt
    rw [hk, Nat.mul_comm 2] at hu
    exact (Nat.mul_lt_mul_left (NeZero.pos N)).mp hu
  have hh := x.natCast_zmod_val.symm
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · left
    simpa [hk] using hh
  · right
    simpa [hk] using hh

theorem proj_fiber (x : ZMod (2*N)) (y : ZMod N) :
    proj N x = y ↔ x = rep y ∨ x = rep y + (N : ZMod (2*N)) := by
  constructor
  · intro h
    have hh : proj N (x - rep y) = 0 := by rw [map_sub, h, proj_rep, sub_self]
    rcases proj_kernel _ hh with hz|hz
    · exact Or.inl (sub_eq_zero.mp hz)
    · right
      rw [add_comm, ← sub_eq_iff_eq_add]
      exact hz
  · rintro (rfl|rfl)
    · exact proj_rep y
    · exact proj_shift y

theorem Evolves.pull {u : ℝ → ZMod N → ℝ} (hu : Evolves ε u) :
    Evolves ε (fun s i => u s (proj N i)) := by
  intro s i
  simpa only [generator_apply, map_add, map_sub, map_one] using! hu s (proj N i)

theorem Evolves.add {u v : ℝ → ZMod N → ℝ} (hu : Evolves ε u) (hv : Evolves ε v) :
    Evolves ε (fun s => u s + v s) := by
  intro s i
  rw [map_add, Pi.add_apply]
  exact (hu s i).add (hv s i)

/-- Projection identity for an arbitrary starting point and all real times. -/
theorem fold (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (x : ZMod (2*N)) (y : ZMod N) :
    heat ε s (proj N x) y =
      heat ε s x (rep y) + heat ε s x (rep y + (N : ZMod (2*N))) := by
  have hu := (heat_evolves ε y).pull
  have hv := (heat_evolves ε (rep y)).add (heat_evolves ε (rep y + (N : ZMod (2*N))))
  refine hu.unique hv (by omega) he (fun i => ?_) s x
  simp only [Pi.add_apply, heat_zero, proj_fiber]
  by_cases h : i = rep y
  · subst i
    simp [rep_disjoint y y]
  · simp [h]

end Ordered.TimeWalk
