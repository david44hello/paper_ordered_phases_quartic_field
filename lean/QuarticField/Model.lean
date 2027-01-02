-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Definitions
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Finite
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity








theorem adj_symm {R : Type} [Ring R] {x y : Fin 3 → R} (h : adj x y) : adj y x := by
  obtain ⟨i, h, h'⟩ := h
  refine ⟨i, ?_, fun j hj => (h' j hj).symm⟩
  rcases h with h | h
  · right; rw [h, add_sub_cancel_right]
  · left; rw [h, sub_add_cancel]















theorem mesh_one : mesh 0 = 1 / 2 := by norm_num [mesh]

def exampleParams : Parameters := ⟨1, one_pos, -1, 2⟩

/-- A periodic law at nonzero field on 64 real spins with positive quartic coupling. -/
example : Fintype.card (Torus 0 0) = 64 ∧
    (periodic exampleParams 0 0 : Measure (Torus 0 0 → ℝ)) Set.univ = 1 := by
  refine ⟨?_, measure_univ⟩
  simp [Torus, ZMod.card, period, side]

example (n : ℕ) (B : Finset Site) :
    admissible n (B := B) (fun _ => (mesh n)⁻¹) ∧
    (pinned exampleParams n B (fun _ => (mesh n)⁻¹) : Measure (↥B → ℝ)) Set.univ = 1 := by
  refine ⟨fun y => ?_, measure_univ⟩
  exact le_of_eq (abs_of_pos (inv_pos.mpr (mesh_pos n)))

end QuarticField
end
