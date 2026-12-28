-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonFourth
public import Ordered.Proofs.Thermal.StripFlux

/-!
# Zero-boundary strip with both time diagonals retained

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Strip

variable {I : Type} [Fintype I] [DecidableEq I] {M : ℕ}

abbrev Site (M : ℕ) (I : Type) := Fin (M-1) × I

def vol (M : ℕ) (ε : ℝ) (w : I → ℝ) (x : Site M I) := ε * w x.2
def lift (M : ℕ) (a : I → ℝ) (x : Site M I) := a x.2

/-- Off-diagonal nearest-neighbor terms are restricted to the interior.
In particular a one-slice strip retains the full 2/ε². -/
def time (ε : ℝ) (i j : Fin (M-1)) :=
  ((if i = j then (2:ℝ) else 0) -
    ((if i.val+1 = j.val then 1 else 0) + (if j.val+1 = i.val then 1 else 0))) / ε^2

def lap (M : ℕ) (ε : ℝ) (L : I → I → ℝ) (x y : Site M I) :=
  (if x.1 = y.1 then L x.2 y.2 else 0) + if x.2 = y.2 then time ε x.1 y.1 else 0

variable {ε : ℝ} {w r lam : I → ℝ} {L : I → I → ℝ}

theorem symm (hL : GraphLaplacian w L) (x y : Site M I) :
    vol M ε w x * lap M ε L x y = vol M ε w y * lap M ε L y x := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  have hs : time ε a b = time ε b a := by
    unfold time
    by_cases he : a = b
    · subst b; rfl
    simp only [he,Ne.symm he,ite_false]
    rw [add_comm]
  by_cases h : i = j
  · subst j
    simp [lap,vol,hs,show a = b ↔ b = a from eq_comm]
  simp only [lap,vol,h,Ne.symm h,ite_false,add_zero]
  by_cases ha : a = b
  · subst b; simp [mul_assoc,hL.symm i j]
  simp [ha,Ne.symm ha]

theorem offdiag (hL : GraphLaplacian w L) (x y : Site M I) (hne : x ≠ y) :
    lap M ε L x y ≤ 0 := by
  unfold lap
  apply add_nonpos
  · split
    next h => exact hL.off_diag_nonpos _ _ (fun h' => hne (Prod.ext h h'))
    exact le_rfl
  split
  next h =>
    have ht : x.1 ≠ y.1 := fun he => hne (Prod.ext he h)
    rw [time,ite_eq_right ht]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by split <;> split <;> norm_num)) (sq_nonneg _)
  exact le_rfl

omit [Fintype I] [DecidableEq I] in
theorem interior (hM : 2 ≤ M) (g : Site M I → ℝ) (i : Fin (M-1)) (a : I) :
    stripExtZero hM g (⟨i.val+1,by omega⟩,a) = g (i,a) := by
  simp [stripExtZero,show i.val+1 ≠ M by omega]

omit [Fintype I] [DecidableEq I] in
theorem extension (hM : 2 ≤ M) (g : Site M I → ℝ) (i : Fin (M+1)) (a : I) :
    (∑ j : Fin (M-1), if j.val+1 = i.val then g (j,a) else 0) =
      stripExtZero hM g (i,a) := by
  unfold stripExtZero
  dsimp only
  split
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  split
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [Finset.sum_eq_single (⟨i.val-1,by omega⟩ : Fin (M-1))]
  · rw [ite_eq_left (by dsimp; omega)]
  · intro j _ hne
    exact ite_eq_right (by intro he; apply hne; ext; dsimp; omega)
  · simp

omit [Fintype I] [DecidableEq I] in
theorem time_act (hM : 2 ≤ M) (g : Site M I → ℝ) (i : Fin (M-1)) (a : I) :
    (∑ j, time ε i j * g (j,a)) =
    -((stripExtZero hM g (⟨i.val+2,by omega⟩,a) +
        stripExtZero hM g (⟨i.val,by omega⟩,a) - 2*g (i,a))/ε^2) := by
  have he : (∑ j : Fin (M-1), (if i.val+1 = j.val then g (j,a) else 0)) =
      stripExtZero hM g (⟨i.val+2,by omega⟩,a) := by
    rw [← extension hM g]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split <;> split <;> first | rfl | omega
  simp only [time,div_mul_eq_mul_div,sub_mul,add_mul,ite_mul,one_mul,zero_mul,
    ← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,he]
  rw [← extension hM g (⟨i.val,by omega⟩ : Fin (M+1))]
  dsimp only
  ring

theorem lap_act (hM : 2 ≤ M) (g : Site M I → ℝ) (x : Site M I) :
    matAct (lap M ε L) g x =
    matAct L (fun j => g (x.1,j)) x.2 -
      ((stripExtZero hM g (⟨x.1.val+2,by omega⟩,x.2) +
        stripExtZero hM g (⟨x.1.val,by omega⟩,x.2) - 2*g x)/ε^2) := by
  rw [matAct,Fintype.sum_prod_type]
  simp only [lap,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rw [time_act hM g x.1 x.2]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    sub_eq_add_neg,matAct]

theorem op_eq (hM : 2 ≤ M) (G : Site M I → Site M I → ℝ) (f : Site M I → ℝ)
    (x : Site M I) :
    stripOp hM L r lam G ε w (stripExtZero hM f) x =
    matAct (lap M ε L) f x + skelPotential (vol M ε w) (lift M r) (lift M lam) G x * f x -
      skelJumpOp (vol M ε w) (lift M lam) G f x := by
  simp only [stripOp, interior, lap_act hM, stripPot,stripJumpKer,skelPotential,skelJumpOp,
    vol,lift]
  have h₁ :
      (∑ z : Site M I, ε*w z.2*(96*lam x.2*lam z.2*G x z^3)) =
      96*lam x.2 * ∑ z : Site M I, ε*w z.2*lam z.2*G x z^3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h₂ :
      (∑ z : Site M I, ε*w z.2*(96*lam x.2*lam z.2*G x z^3)*(f x-f z)) =
      -(96*lam x.2 * ∑ z : Site M I, ε*w z.2*lam z.2*G x z^3*(f z-f x)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h₁,h₂]
  ring

def G (M : ℕ) (ε : ℝ) (w : I → ℝ) (L : I → I → ℝ) (r lam : I → ℝ) :=
  pair (vol M ε w) (lap M ε L) (lift M r) (lift M lam)

def H (M : ℕ) (ε : ℝ) (w : I → ℝ) (L : I → I → ℝ) (r lam : I → ℝ) :=
  triplePair (vol M ε w) (lap M ε L) (lift M r) (lift M lam)

theorem strip_skel1 (hM : 2 ≤ M) (he : 0 < ε) (hw : ∀ i, 0 < w i)
    (hL : GraphLaplacian w L) (hl : ∀ i, 0 < lam i)
    (hj : First (coupling (vol M ε w) (lift M lam)) (G M ε w L r lam) (H M ε w L r lam))
    (y x : Site M I) :
    stripOp hM L r lam (G M ε w L r lam) ε w
      (stripExtZero hM (fun u => G M ε w L r lam u y)) x ≤
      if x = y then (ε*w y.2)⁻¹ else 0 := by
  have hv (z : Site M I) : 0 < vol M ε w z := mul_pos he (hw z.2)
  have ht (z : Site M I) : 0 < lift M lam z := hl z.2
  rw [op_eq]
  refine (first_bound hv (fun z => (ht z).le) (symm hL)
    (regular_quartic hv ht _ _) hj x y).trans_eq ?_
  split <;> simp_all only [vol]

theorem pair_inputs (M : ℕ) (he : 0 < ε) (hw : ∀ i, 0 < w i)
    (hL : GraphLaplacian w L) (hl : ∀ i, 0 < lam i) (r : I → ℝ) :
    (∀ x y, 0 ≤ G M ε w L r lam x y) ∧
    (∀ x y, G M ε w L r lam x y = G M ε w L r lam y x) := by
  have hv (z : Site M I) : 0 < vol M ε w z := mul_pos he (hw z.2)
  exact ⟨pair_nonneg hv (offdiag hL) (regular_quartic hv (fun z => hl z.2) _ _),pair_symm _ _ _ _⟩

end Strip
end Ordered.Skeleton
