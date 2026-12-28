-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalAction
public import Ordered.Proofs.Parity
public import QuarticField.Finite

/-!
# The graph Gibbs integral in physical and counting coordinates

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open Ordered.FiniteParts LatticeGibbs

variable {ι : Type} [Fintype ι] (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ι → ℝ)

/-- The quadratic form includes every diagonal entry. This convention
also applies to a principal submatrix with pins outside the graph. -/
def kinetic (X : ι → ℝ) := (∑ i, w i * X i * matAct L X i) / 2

def exponent (X : ι → ℝ) := -kinetic w L X - ∑ i, w i * (k i * X i^4 + r i * X i^2/2)

def weight (X : ι → ℝ) := Real.exp (exponent w L r k X)
def Z := ∫ X, weight w L r k X
def mean (f : (ι → ℝ) → ℝ) := (∫ X, weight w L r k X * f X) / Z w L r k
def pair (i j : ι) := mean w L r k (fun X => X i * X j)
def four (i j l m : ι) := mean w L r k (fun X => X i * X j * X l * X m)

theorem pair_symm (i j : ι) : pair w L r k i j = pair w L r k j i := by
  unfold pair
  congr 1
  funext X
  ring

theorem four_repeat (i j : ι) : four w L r k i i i j =
    mean w L r k (fun X => X i^3 * X j) := by
  unfold four
  congr 1
  funext X
  ring

theorem weight_gas (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i) :
    weight w L r k = (Kinetic.gas hw hL hk).weight r := by
  funext X
  simp only [weight,exponent,QuarticGibbsModel.weight,Kinetic.gas,Kinetic.quadratic hL,kinetic]

theorem pair_gas (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (i j : ι) :
    pair w L r k i j =
      (∫ X, X i * X j * (Kinetic.gas hw hL hk).weight r X) /
        (Kinetic.gas hw hL hk).partitionZ r := by
  unfold pair mean Z QuarticGibbsModel.partitionZ
  rw [weight_gas w L r k hw hL hk]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _)

theorem pair_diag (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (i : ι) : pair w L r k i i = (Kinetic.gas hw hL hk).secondMoment r i := by
  rw [pair_gas w L r k hw hL hk]
  simp only [QuarticGibbsModel.secondMoment,pow_two]

variable [DecidableEq ι]

/-- Off-diagonal couplings go into the interaction matrix. Its diagonal
is removed and included in the counting-coordinate mass instead. -/
def edges (i j : ι) := if i = j then 0 else -(w i * L i j)
def mass (i : ι) := w i * (r i + L i i)
def coupling (i : ι) := w i * k i

omit [Fintype ι] in
theorem edges_symm (hs : ∀ i j, w i * L i j = w j * L j i) (i j : ι) :
    edges w L i j = edges w L j i := by
  by_cases h : i = j
  · rw [h]
  simp [edges,h,Ne.symm h,hs i j]

omit [Fintype ι] in
theorem edges_nonneg (hw : ∀ i, 0 < w i) (hf : ∀ i j, i ≠ j → L i j ≤ 0) (i j : ι) :
    0 ≤ edges w L i j := by
  unfold edges
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i).le (hf i j ‹_›))

theorem edge_row (i : ι) (f : ι → ℝ) :
    ∑ j, edges w L i j * f j = w i * L i i * f i - w i * matAct L f i := by
  rw [matAct,Finset.mul_sum]
  conv_rhs => lhs; rw [← Finset.sum_ite_eq_of_mem Finset.univ i
    (fun j => w i * L i j * f j) (Finset.mem_univ i)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [edges,mul_assoc]
  · simp [edges,h,mul_assoc]

theorem counting (X : ι → ℝ) : exponent w L r k X =
    Quartic.logWeight (edges w L) 0 (mass w L r) (coupling w k) X := by
  have he (i : ι) : (∑ j, edges w L i j * X i * X j) =
      X i * (w i * L i i * X i - w i * matAct L X i) := by
    rw [← edge_row,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold exponent kinetic Quartic.logWeight
  simp only [he,Finset.sum_div,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply,mass,coupling]
  ring

theorem counting_weight :
    weight w L r k = Quartic.weight (edges w L) 0 (mass w L r) (coupling w k) := by
  funext X
  rw [weight,counting]
  rfl

theorem mean_gibbs (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (f : (ι → ℝ) → ℝ) :
    mean w L r k f =
    ∫ X, f X ∂Quartic.gibbsMeasure (edges w L) 0 (mass w L r) (coupling w k) := by
  rw [Quartic.integral_gibbsMeasure _ _ _ (coupling w k) (fun i => mul_pos (hw i) (hk i))]
  unfold mean Z
  rw [counting_weight]
  rfl

end Ordered.Skeleton
