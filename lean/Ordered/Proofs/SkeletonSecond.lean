-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonUrsell

/-!
# Second skeleton inequality on an arbitrary finite graph

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Gas

variable {ι : Type} [Fintype ι] (A : Gas ι)

/-- The second-order error at three identical external marks. -/
def error (x : ι) (m : ι → ℝ) (y : ι) :=
  A.solve (A.tree x x x) m y - A.U x x x m y

def bubble (x : ι) (m : ι → ℝ) (y : ι) :=
  ∑ z, A.l z * A.G m y z ^ 2 * A.G m z x ^ 2

def major (x : ι) (m : ι → ℝ) (y : ι) :=
  864 * A.l y * A.G m y x * A.bubble x m y

def change (x : ι) (m : ι → ℝ) (i z : ι) :=
  -36 * A.l z * A.G m z x ^ 2 * A.cov m i z x

/-- Two sources remain. One is the four-point deficit with two double
marks. The other differentiates the three equal branches of the tree. -/
def secondSource (x : ι) (m : ι → ℝ) (i : ι) :=
  (A.tree x x x m i - 8*A.l i * ∑ z, A.G m i z * A.change x m i z) -
    A.source x x x m i

theorem error_eq (m : ι → ℝ) (x y : ι) : A.error x m y =
    defect A.l (A.G m) (fun i j => ∫ X, X i ^ 3 * X j ∂A.ν m) x y := by
  rw [error,A.tree_eq,A.U_repeat]
  rfl

variable [DecidableEq ι]

theorem branch_deriv (x : ι) (m : ι → ℝ) (i z : ι) :
    HasDerivAt (fun t : ℝ => A.tree x x x (m+t • dir i) z) (A.change x m i z) 0 := by
  have hd := ((A.G_deriv m i z x).pow 3).const_mul (24*A.l z)
  rw [zero_smul,add_zero] at hd
  have he (u : ι → ℝ) : A.tree x x x u z = 24*A.l z * A.G u z x ^ 3 := by
    unfold tree
    ring
  simp_rw [he]
  convert hd using 1
  simp only [change,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem eval_error (x : ι) (m : ι → ℝ) (i : ι) :
    A.Eval m i (A.error x) (A.secondSource x m i) :=
  (A.eval_solve (P := A.tree x x x) (A.branch_deriv x m i)).sub (A.eval_U x x x m i)

theorem core_bound (x : ι) (m : ι → ℝ) (i : ι) :
    A.tree x x x m i - A.source x x x m i ≤
      288 * A.l i * A.G m i x * A.bubble x m i := by
  have h := mul_le_mul_of_nonneg_left (A.cov_lower m i x)
    (mul_nonneg (A.pos i).le (A.positive m i x))
  unfold tree source bubble
  linarith only [h]

theorem branch_bound (x : ι) (m : ι → ℝ) (i : ι) :
    -(8*A.l i * ∑ z, A.G m i z * A.change x m i z) ≤
      576 * A.l i * A.G m i x * A.bubble x m i := by
  rw [bubble,Finset.mul_sum,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hp : 0 ≤ A.l i * A.l z * A.G m i z * A.G m z x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (A.pos i).le (A.pos z).le)
      (A.positive ..)) (sq_nonneg _)
  unfold change
  linarith only [mul_le_mul_of_nonneg_left (A.cov_le m i z x) hp]

theorem source_bound (x : ι) (m : ι → ℝ) (i : ι) :
    A.secondSource x m i ≤ A.major x m i := by
  unfold secondSource major
  linarith only [A.core_bound x m i,A.branch_bound x m i]

theorem major_decreasing (x i : ι) : Decreasing (fun m => A.major x m i) := by
  have hb : Decreasing (fun m => A.bubble x m i) :=
    Decreasing.sum (f := fun z m => A.l z * A.G m i z^2 * A.G m z x^2)
      (fun z => ((Decreasing.const (A.pos z).le).mul ((A.decreasing i z).pow _)).mul
        ((A.decreasing z x).pow _))
  exact ((Decreasing.const (mul_nonneg (by norm_num) (A.pos i).le)).mul (A.decreasing i x)).mul hb

/-- One of the two diagrams of [J, Lemma 4.2] suffices here. The
coefficient 864 is the sum of the two separate source estimates. -/
theorem strong (m : ι → ℝ) (x y : ι) : A.error x m y ≤ A.solve (A.major x) m y := by
  exact A.upper (F := A.error x) (fun i =>
    (A.tame_solve (P := A.tree x x x) (fun j => (A.decreasing_tree x x x j).tame) i).sub
      (A.tame_U x x x i)) (A.major_decreasing x)
    (fun u i => ⟨_,A.source_bound x u i,A.eval_error x u i⟩) m y

omit [DecidableEq ι] in
theorem solve_major (m : ι → ℝ) (x y : ι) :
    A.solve (A.major x) m y =
    864 * ∑ u, ∑ z, A.l u * A.l z *
      (A.G m x u ^ 2 * A.G m x z) * A.G m u z ^ 2 * A.G m z y := by
  unfold solve major bubble
  rw [Finset.sum_comm (f := fun u z => A.l u * A.l z *
      (A.G m x u ^ 2 * A.G m x z) * A.G m u z ^ 2 * A.G m z y)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  rw [A.symm m y z,A.symm m z x,A.symm m z u,A.symm m u x]
  ring

theorem second (m : ι → ℝ) :
    Second A.l (A.G m) (fun x y => ∫ X, X x ^ 3 * X y ∂A.ν m) 864 := by
  intro x y
  rw [← A.error_eq]
  refine (A.strong m x y).trans ?_
  rw [A.solve_major,diagram]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (A.positive m x u) (sq_nonneg _))) (mul_nonneg (A.pos u).le (A.pos z).le))
    (sq_nonneg _)) (A.positive ..)

end Gas

/-- The cited [J] statement itself, for all real masses and positive site
quartics on finite ferromagnetic graphs. -/
theorem lemma42 (ι : Type) [Fintype ι] : Lemma42 ι 864 := by
  classical
  intro J m l hd hs hf hl
  let A : Gas ι := ⟨J,l,hs,hf,hd,hl⟩
  exact ⟨A.first m,A.second m⟩

end Ordered.Skeleton
