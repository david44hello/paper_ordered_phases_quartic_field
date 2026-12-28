-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonComparison
public import Ordered.Proofs.SkeletonFourth

/-!
# Lebowitz and the first skeleton inequality by mass comparison

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Gas

variable {ι : Type} [Fintype ι] (A : Gas ι)

/-- Negative truncated fourth function, with three fixed marks. -/
def U (a b c : ι) (m : ι → ℝ) (i : ι) :=
  A.G m i a * A.G m b c + A.G m i b * A.G m a c + A.G m i c * A.G m a b -
    A.H m i a b c

theorem tame_U (a b c i : ι) : Tame (fun m => A.U a b c m i) :=
  ((((A.tame_G i a).mul (A.tame_G b c)).add ((A.tame_G i b).mul (A.tame_G a c))).add
    ((A.tame_G i c).mul (A.tame_G a b))).sub (A.tame_H i a b c)

def source (a b c : ι) (m : ι → ℝ) (i : ι) :=
  4*A.l i * (A.G m i a * A.cov m i b c + A.G m i b * A.cov m i a c +
    A.G m i c * A.cov m i a b)

variable [DecidableEq ι]

theorem eval_U (a b c : ι) (m : ι → ℝ) (i : ι) :
    A.Eval m i (A.U a b c) (A.source a b c m i) := by
  have h (x y z) := (A.eval_G m i x).mul (f := fun u => A.G u y z) (A.G_deriv m i y z)
  have he := (((h a b c).add (h b a c)).add (h c a b)).sub (A.eval_H m i a b c)
  unfold source
  convert he using 1
  · rfl
  · ring

/-- Four-point Lebowitz inequality, including repeated points. -/
theorem lebowitz (a b c : ι) (m : ι → ℝ) (i : ι) : 0 ≤ A.U a b c m i := by
  refine A.compare (A.tame_U a b c) (fun u j => ⟨_,?_,A.eval_U a b c u j⟩) m i
  unfold source
  exact mul_nonneg (mul_nonneg (by norm_num) (A.pos _).le)
    (add_nonneg (add_nonneg (mul_nonneg (A.positive ..) (A.cov_nonneg ..))
      (mul_nonneg (A.positive ..) (A.cov_nonneg ..)))
      (mul_nonneg (A.positive ..) (A.cov_nonneg ..)))

omit [DecidableEq ι] in
theorem cov_gap (m : ι → ℝ) (i a b : ι) :
    2 * A.G m i a * A.G m i b - A.cov m i a b = A.U i a b m i := by
  unfold cov U
  ring

theorem cov_le (m : ι → ℝ) (i a b : ι) :
    A.cov m i a b ≤ 2 * A.G m i a * A.G m i b :=
  sub_nonneg.mp ((A.lebowitz i a b m i).trans_eq (A.cov_gap m i a b).symm)

def tree (a b c : ι) (m : ι → ℝ) (i : ι) :=
  24 * A.l i * A.G m i a * A.G m i b * A.G m i c

theorem decreasing_tree (a b c i : ι) : Decreasing (fun m => A.tree a b c m i) :=
  ((((Decreasing.const (mul_nonneg (by norm_num) (A.pos i).le)).mul
    (A.decreasing i a)).mul (A.decreasing i b)).mul (A.decreasing i c))

theorem source_le (a b c : ι) (m : ι → ℝ) (i : ι) :
    A.source a b c m i ≤ A.tree a b c m i := by
  have h (x y z) := mul_le_mul_of_nonneg_left (A.cov_le m i y z)
    (mul_nonneg (A.pos i).le (A.positive m i x))
  unfold source tree
  linarith only [h a b c,h b a c,h c a b]

/-- All four points may coincide. No positivity of the bare quadratic
form is used. -/
theorem tree_bound (a b c : ι) (m : ι → ℝ) (i : ι) :
    A.U a b c m i ≤ A.solve (A.tree a b c) m i :=
  A.upper (A.tame_U a b c) (A.decreasing_tree a b c)
    (fun u j => ⟨_,A.source_le a b c u j,A.eval_U a b c u j⟩) m i

theorem cov_lower (m : ι → ℝ) (i x : ι) :
    2 * A.G m i x ^ 2 - A.cov m i x x ≤
      24 * ∑ z, A.l z * A.G m i z^2 * A.G m z x^2 := by
  rw [show 2 * A.G m i x ^ 2 = 2 * A.G m i x * A.G m i x by ring,
    A.cov_gap]
  refine (A.tree_bound i x x m i).trans_eq ?_
  rw [solve,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tree,A.symm m z i]
  ring

omit [DecidableEq ι] in
theorem tree_eq (m : ι → ℝ) (x y : ι) :
    A.solve (A.tree x x x) m y = vertex A.l (A.G m) x y := by
  rw [solve,vertex,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tree,A.symm m z x,A.symm m y z]
  ring

omit [DecidableEq ι] in
theorem U_repeat (m : ι → ℝ) (x y : ι) :
    A.U x x x m y = 3*A.G m x x*A.G m x y -
      (∫ X, X x^3 * X y ∂A.ν m) := by
  have hh : A.H m y x x x = (∫ X, X x^3 * X y ∂A.ν m) := by
    unfold H E
    exact integral_congr_ae (Eventually.of_forall fun X => by ring)
  unfold U
  rw [hh,A.symm m y x]
  ring

theorem first (m : ι → ℝ) :
    First A.l (A.G m) (fun x y => ∫ X, X x ^ 3 * X y ∂A.ν m) := by
  intro x y
  rw [← A.U_repeat, ← A.tree_eq]
  exact A.tree_bound x x x m y

end Gas
end Ordered.Skeleton
