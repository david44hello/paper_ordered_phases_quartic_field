-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonSigns

/-!
# From the two fourth-correlation inequalities to the skeleton equation

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open LatticeGibbs

variable {ι : Type} [Fintype ι]

/-- The fourth correlation is evaluated at x,x,x,y. All sums in
the next two expressions use counting coordinates as in [J, Lemma 4.2]. -/
def vertex (l : ι → ℝ) (G : ι → ι → ℝ) (x y : ι) :=
  24 * ∑ z, l z * G x z ^ 3 * G z y

def diagram (l : ι → ℝ) (G : ι → ι → ℝ) (x y : ι) :=
  ∑ u, ∑ z, l u * l z * (G x u ^ 2 * G x z + G x u * G x z ^ 2) * G u z ^ 2 * G z y

def defect (l : ι → ℝ) (G H : ι → ι → ℝ) (x y : ι) :=
  vertex l G x y - (3 * G x x * G x y - H x y)

def First (l : ι → ℝ) (G H : ι → ι → ℝ) : Prop :=
  ∀ x y, 3 * G x x * G x y - H x y ≤ vertex l G x y

def Second (l : ι → ℝ) (G H : ι → ι → ℝ) (C : ℝ) : Prop :=
  ∀ x y, defect l G H x y ≤ C * diagram l G x y

/-- Direct finite-spin formulation of the citation. In particular the
mass m in this formulation is arbitrary and may be negative. -/
def Lemma42 (ι : Type) [Fintype ι] (C : ℝ) : Prop :=
  ∀ (J : ι → ι → ℝ) (m l : ι → ℝ), (∀ i, J i i = 0) →
    (∀ i j, J i j = J j i) → (∀ i j, 0 ≤ J i j) → (∀ i, 0 < l i) →
    let μ := Quartic.gibbsMeasure J 0 m l
    let G := fun i j => ∫ X, X i * X j ∂μ
    let H := fun i j => ∫ X, X i ^ 3 * X j ∂μ
    First l G H ∧ Second l G H C

variable {w r k : ι → ℝ} {L : ι → ι → ℝ} {C K : ℝ}

def triplePair (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ι → ℝ) (i j : ι) :=
  four w L r k i i i j

theorem from_counting (hJ : Lemma42 ι C) (hw : ∀ i, 0 < w i)
    (hs : ∀ i j, w i * L i j = w j * L j i)
    (hf : ∀ i j, i ≠ j → L i j ≤ 0) (hk : ∀ i, 0 < k i) (r : ι → ℝ) :
    First (coupling w k) (pair w L r k) (triplePair w L r k) ∧
    Second (coupling w k) (pair w L r k) (triplePair w L r k) C := by
  classical
  have h := hJ (edges w L) (mass w L r) (coupling w k) (by simp [edges])
    (edges_symm w L hs) (edges_nonneg w L hw hf) (fun i => mul_pos (hw i) (hk i))
  have he : pair w L r k = fun i j =>
      ∫ X, X i * X j ∂Quartic.gibbsMeasure (edges w L) 0 (mass w L r) (coupling w k) :=
    funext fun i => funext fun j => mean_gibbs w L r k hw hk _
  have ht : triplePair w L r k = fun i j =>
      ∫ X, X i ^ 3 * X j ∂Quartic.gibbsMeasure (edges w L) 0 (mass w L r) (coupling w k) := by
    funext i j
    rw [triplePair,four_repeat,mean_gibbs w L r k hw hk]
  rw [he,ht]
  exact h

theorem diagram_weighted (w k : ι → ℝ) (G : ι → ι → ℝ) (x y : ι) :
    diagram (coupling w k) G x y =
      ∑ z, w z * (∑ u, w u * (k z * k u) *
        ((G x u^2 * G x z + G x u * G x z^2) * G u z^2)) * G z y := by
  rw [diagram,Finset.sum_comm]
  simp only [Finset.mul_sum,Finset.sum_mul,coupling]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => by ring

theorem F_expand (w : ι → ℝ) (G : ι → ι → ℝ) (x z : ι) :
    skelFKernel w G x z =
      ∑ u, w u * ((G x u^2 * G x z + G x u * G x z^2) * G u z^2) := by
  rw [skelFKernel,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem diagram_bound {G : ι → ι → ℝ}
    (hw : ∀ i, 0 < w i) (hk : ∀ i, k i ∈ Icc 0 K) (hg : ∀ i j, 0 ≤ G i j) (x y : ι) :
    diagram (coupling w k) G x y ≤ K^2 * ∑ z, w z * skelFKernel w G x z * G z y := by
  rw [diagram_weighted,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc (K^2),mul_left_comm (K^2) (w z), F_expand]
  conv_rhs => rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun u _ => ?_) (hw z).le) (hg _ _)
  have hal : k z * k u ≤ K^2 := by
    rw [sq]
    exact mul_le_mul (hk z).2 (hk u).2 (hk u).1 ((hk z).1.trans (hk z).2)
  rw [mul_left_comm (K^2),mul_assoc (w u) (k z*k u)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hal
    (mul_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (hg _ _))
      (mul_nonneg (hg _ _) (sq_nonneg _))) (sq_nonneg _))) (hw u).le

def remainder (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ι → ℝ) (x y : ι) :=
  4*k x * defect (coupling w k) (pair w L r k) (triplePair w L r k) x y

variable [DecidableEq ι]

/-- The jump's diagonal subtraction cancels the last term in the
potential. The source has units of inverse site volume. -/
theorem jump_equation (hw : ∀ i, 0 < w i)
    (hs : ∀ i j, w i * L i j = w j * L j i)
    (h : Regular w L r k) (x y : ι) :
    let G := pair w L r k
    matAct L (fun j => G j y) x + skelPotential w r k G x * G x y -
      skelJumpOp w k G (fun j => G j y) x =
      (if x = y then (w x)⁻¹ else 0) - remainder w L r k x y := by
  dsimp only
  rw [← equation hw hs h x y]
  unfold skelPotential skelJumpOp remainder defect vertex coupling triplePair
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem first_bound (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 ≤ k i)
    (hs : ∀ i j, w i * L i j = w j * L j i) (h : Regular w L r k)
    (hj : First (coupling w k) (pair w L r k) (triplePair w L r k)) (x y : ι) :
    let G := pair w L r k
    matAct L (fun j => G j y) x + skelPotential w r k G x * G x y -
      skelJumpOp w k G (fun j => G j y) x ≤ if x = y then (w x)⁻¹ else 0 := by
  dsimp only
  rw [jump_equation hw hs h x y]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hk x)) (sub_nonneg.mpr (hj x y)))

/-- Conversion of the counting-coordinate inequalities to the exact
interface of Thermal.hm_pair_bootstrap. -/
theorem skeleton (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (h : Regular w L r k)
    (hk : ∀ i, k i ∈ Icc 0 K) (hc : 0 ≤ C)
    (h₁ : First (coupling w k) (pair w L r k) (triplePair w L r k))
    (h₂ : Second (coupling w k) (pair w L r k) (triplePair w L r k) C) :
    SkeletonPairEquation w L r k (4*C*K^3) (pair w L r k) := by
  have hg := pair_nonneg hw hL.off_diag_nonpos h
  have hr (x y) : 0 ≤ defect (coupling w k) (pair w L r k) (triplePair w L r k) x y :=
    sub_nonneg.mpr (h₁ x y)
  refine ⟨pair_symm _ _ _ _,hg,remainder w L r k,
    fun x y => mul_nonneg (mul_nonneg (by norm_num) (hk x).1) (hr x y),
    fun x y => ?_,jump_equation hw hL.symm h⟩
  have hK := (hk x).1.trans (hk x).2
  have hd := (h₂ x y).trans (mul_le_mul_of_nonneg_left (diagram_bound hw hk hg x y) hc)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hk x).2 (by norm_num : (0:ℝ) ≤ 4))
    hd (hr x y) (by positivity)).trans_eq ?_
  ring

end Ordered.Skeleton
