-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVaryingGas
public import Ordered.Proofs.ScaleReconstructMesh

/-! For a time profile, the original Laplacian and the mesh product give the same energy. This comparison counts both steps on a two-point circle. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

open ScaleEvolution

def tick (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) :=
  (cyclicIndex N).trans ((Equiv.addRight (1 : ZMod N)).trans (cyclicIndex N).symm)

lemma tick_apply {N : ℕ} [NeZero N] (i : Fin N) :
    cyclicIndex N (tick N i) = cyclicIndex N i + 1 := by
  simp [tick]

variable {I : Type} [Fintype I] [DecidableEq I] (w₀ : I → ℝ) (L : I → I → ℝ)
    (N : ℕ) [NeZero N] (ε : ℝ)

def timeMesh := Physical.meshOf (fun x : Fin N × I => ε*w₀ x.2) (lattice N ε L)

omit [Fintype I] in
lemma time_edge (hε : 0 < ε) (s t : Fin N) (i j : I) (h : s ≠ t) :
    (timeMesh w₀ L N ε).c (s,i) (t,j) =
      ((Physical.meshOf w₀ L).product (tick N) ε).c (s,i) (t,j) := by
  have h' : (s,i) ≠ (t,j) := fun he => h (congrArg Prod.fst he)
  have hn : (s.val : ZMod N) ≠ (t.val : ZMod N) := fun he => h ((cyclicIndex N).injective he)
  have h1 : (t.val : ZMod N) = (s.val : ZMod N) + 1 ↔ tick N s = t := by
    change cyclicIndex N t = cyclicIndex N s + 1 ↔ _
    rw [← tick_apply,Equiv.apply_eq_iff_eq,eq_comm]
  have h2 : (t.val : ZMod N) = (s.val : ZMod N) - 1 ↔ s = tick N t := by
    change cyclicIndex N t = cyclicIndex N s - 1 ↔ _
    rw [eq_sub_iff_add_eq,← tick_apply,Equiv.apply_eq_iff_eq,eq_comm]
  simp only [timeMesh,Physical.meshOf,PhysicalSpin.bond,ite_eq_right h',Thermal.Varying.lattice,prodLapMat,
    timeLapMat,ite_eq_right hn,Charts.Mesh.product,ite_eq_right h,h1,h2]
  split_ifs <;> field_simp <;> ring

lemma time_energy_eq (hε : 0 < ε) (k : Fin N → ℝ) :
    (timeMesh w₀ L N ε).energy (fun x => k x.1) =
      ((Physical.meshOf w₀ L).product (tick N) ε).energy (fun x => k x.1) := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases x with ⟨s,i⟩
  rcases y with ⟨t,j⟩
  by_cases h : s = t
  · simp [h]
  · rw [time_edge w₀ L N ε hε s t i j h]

end Ordered.RingModes.Model
end
