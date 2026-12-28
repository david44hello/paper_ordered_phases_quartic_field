-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleNoiseDistance

/-! Bound every shifted increment by the mass-one distance. The resolvent shift acts by a scalar contraction which fixes zero. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Overlap
def shift (s x : ℝ) := x / (1+s*x)

omit [Fintype I] in
lemma shifted {E : Type} (M : Modes E I) (hs : 0 ≤ s) (i : I) :
    M.r s i = shift s (M.r 0 i) := by
  have hp := M.pos i
  have hh := (M.r_pos (le_refl (0:ℝ)) i)
  rw [shift,eq_div_iff (by positivity)]
  simp only [Modes.r,add_zero]
  have ha := add_pos_of_pos_of_nonneg hp hs
  field_simp

lemma shift_diff (hs : 0 ≤ s) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (shift s x - shift s y)^2 ≤ 1*(x-y)^2 := by
  have ha : 1 ≤ 1+s*x := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ 1+s*y := le_add_of_nonneg_right (by positivity)
  have he : shift s x - shift s y = (x-y) / ((1+s*x)*(1+s*y)) := by
    unfold shift
    field_simp
    ring
  rw [he,div_pow,one_mul]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha hb))

lemma shift_sq (hs : 0 ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    (shift s x)^2 ≤ 1*x^2 := by simpa [shift] using shift_diff hs hx (le_refl (0:ℝ))

end Overlap

namespace Grid

theorem shift_le (G H : Grid ν d a b) (hs : 0 ≤ s) :
    ‖G.resolvent s - H.resolvent s‖^2 ≤ ‖G.resolvent 0 - H.resolvent 0‖^2 := by
  unfold resolvent
  rw [← CellModes.distance _ _ G.mesh.valid H.mesh.valid G.ortho H.ortho,
    ← CellModes.distance _ _ G.mesh.valid H.mesh.valid G.ortho H.ortho]
  refine le_trans ?_ (one_mul _).le
  unfold Overlap.discrepancy
  refine Overlap.contraction (fun _ _ => sq_nonneg _)
    (Overlap.rows G.orthonormal H.orthonormal) (Overlap.cols G.orthonormal H.orthonormal)
    1 zero_le_one _ _ ?_ ?_ ?_
  · intro i
    rw [Overlap.shifted G.system hs]
    exact Overlap.shift_sq hs (G.system.r_pos le_rfl i).le
  · intro j
    rw [Overlap.shifted H.system hs]
    exact Overlap.shift_sq hs (H.system.r_pos le_rfl j).le
  · intro i j
    rw [Overlap.shifted G.system hs,Overlap.shifted H.system hs]
    exact Overlap.shift_diff hs (G.system.r_pos le_rfl i).le (H.system.r_pos le_rfl j).le

theorem compare (G : A → Grid ν d a b) (F : Realization G) (n m : A) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (∫ z, ‖field G n s (s+h) z - field G m s (s+h) z‖^2 ∂F.prob.toMeasure) ≤
      h * ‖(G n).resolvent 0 - (G m).resolvent 0‖^2 :=
  (increments G F n m hs hh).2.trans (mul_le_mul_of_nonneg_left (shift_le _ _ hs) hh)

end Grid

end Ordered.ScaleEvolution
end
