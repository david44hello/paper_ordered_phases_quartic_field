-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonMaximum

/-!
# Comparison by convolution with the interacting pair

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Gas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The products appearing on the right sides of both skeleton
inequalities have nonpositive derivatives in every site mass. -/
structure Decreasing (f : (ι → ℝ) → ℝ) : Prop where
  tame : Tame f
  nn : ∀ m, 0 ≤ f m
  deriv : ∀ m i, ∃ d, d ≤ 0 ∧ HasDerivAt (fun t : ℝ => f (m+t • dir i)) d 0

namespace Decreasing

variable {f g : (ι → ℝ) → ℝ}
omit [Fintype ι]

theorem const {c : ℝ} (h : 0 ≤ c) : Decreasing (fun _ : ι → ℝ => c) :=
  ⟨Tame.const _,fun _ => h,fun _ _ => ⟨0,le_rfl,hasDerivAt_const ..⟩⟩

theorem mul (hf : Decreasing f) (hg : Decreasing g) : Decreasing (fun m => f m*g m) := by
  refine ⟨hf.tame.mul hg.tame,fun m => mul_nonneg (hf.nn m) (hg.nn m),fun m i => ?_⟩
  obtain ⟨x,hx,hx'⟩ := hf.deriv m i
  obtain ⟨y,hy,hy'⟩ := hg.deriv m i
  have h := hx'.mul hy'
  rw [zero_smul,add_zero] at h
  exact ⟨_,add_nonpos (mul_nonpos_of_nonpos_of_nonneg hx (hg.nn m))
    (mul_nonpos_of_nonneg_of_nonpos (hf.nn m) hy),h⟩

theorem pow (hf : Decreasing f) (n : ℕ) : Decreasing (fun m => f m ^ n) := by
  induction n with
  | zero => simpa using (const (ι := ι) zero_le_one)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem sum {κ : Type*} [Fintype κ] {f : κ → (ι → ℝ) → ℝ} (h : ∀ j, Decreasing (f j)) :
    Decreasing (fun m => ∑ j, f j m) := by
  refine ⟨Tame.sum (fun j => (h j).tame),fun m =>
    Finset.sum_nonneg fun j _ => (h j).nn m,fun m i => ?_⟩
  choose d hd he using fun j => (h j).deriv m i
  exact ⟨_,Finset.sum_nonpos (fun j _ => hd j),HasDerivAt.fun_sum (fun j _ => he j)⟩

end Decreasing

variable (A : Gas ι)

theorem decreasing (a b : ι) : Decreasing (fun m => A.G m a b) := by
  refine ⟨A.tame_G _ _, fun _ => A.positive _ _ _, fun m i => ?_⟩
  exact ⟨_,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (A.cov_nonneg m i a b))
    (by norm_num),A.G_deriv m i a b⟩

def solve (P : (ι → ℝ) → ι → ℝ) (m : ι → ℝ) (i : ι) :=
  ∑ j, A.G m i j * P m j

omit [DecidableEq ι] in
theorem tame_solve {P : (ι → ℝ) → ι → ℝ} (hp : ∀ j, Tame (fun m => P m j))
    (i : ι) : Tame (fun m => A.solve P m i) :=
  Tame.sum (f := fun j m => A.G m i j * P m j) (fun j => (A.tame_G i j).mul (hp j))

/-- The exact source of a convolution, including the derivative term
discarded in the comparison. -/
theorem eval_solve {P : (ι → ℝ) → ι → ℝ} {m : ι → ℝ} {i : ι} {d : ι → ℝ}
    (hd : ∀ j, HasDerivAt (fun t : ℝ => P (m+t • dir i) j) (d j) 0) :
    A.Eval m i (A.solve P) (P m i - 8*A.l i * ∑ j, A.G m i j * d j) := by
  have h := Eval.sum (U := fun j u y => A.G u y j * P u j)
    (fun j => (A.eval_G m i j).mul (f := fun u => P u j) (hd j))
  have he : (∑ j, (dir i j * P m j - 8*A.l i * A.G m i j * d j)) =
      P m i - 8*A.l i * ∑ j, A.G m i j * d j := by
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
    simp [dir,ite_mul,mul_assoc]
  rw [he] at h
  exact h

/-- An upper bound for a source by a decreasing function of the masses
yields the corresponding bound by the interacting Green kernel. -/
theorem upper {F P : (ι → ℝ) → ι → ℝ}
    (hf : ∀ i, Tame (fun m => F m i)) (hp : ∀ j, Decreasing (fun m => P m j))
    (h : ∀ m i, ∃ a, a ≤ P m i ∧ A.Eval m i F a)
    (m : ι → ℝ) (i : ι) : F m i ≤ A.solve P m i := by
  refine sub_nonneg.mp (A.compare (F := fun u j => A.solve P u j - F u j)
    (fun j => (A.tame_solve (P := P) (fun z => (hp z).tame) j).sub (hf j)) ?_ m i)
  intro u y
  choose d hd he using fun j => (hp j).deriv u y
  obtain ⟨a,ha,h'⟩ := h u y
  refine ⟨_,?_,(A.eval_solve (P := P) (i := y) (m := u) (d := d) he).sub h'⟩
  have hn : ∑ j, A.G u y j * d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (A.positive u y j) (hd j)
  have hd' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (A.pos y).le) hn
  linarith only [ha,hd']

end Gas
end Ordered.Skeleton
