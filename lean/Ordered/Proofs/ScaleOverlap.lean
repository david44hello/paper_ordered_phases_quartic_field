-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientUniform
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

/-! Comparison of two finite orthonormal expansions with nonnegative overlap weights and row and column masses at most one. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace Ordered.ScaleEvolution

namespace Overlap
variable {I J : Type} [Fintype I] [Fintype J]

def cost (p : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :=
  (∑ i, (x i)^2) + (∑ j, (y j)^2) - 2 * ∑ i, ∑ j, p i j * x i * y j

theorem cost_eq (p : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    cost p x y =
      (∑ i, ∑ j, p i j * (x i - y j)^2) +
      (∑ i, (1 - ∑ j, p i j) * (x i)^2) +
      (∑ j, (1 - ∑ i, p i j) * (y j)^2) := by
  have he (i : I) (j : J) :
      p i j * (x i - y j)^2 =
        p i j * (x i)^2 + p i j * (y j)^2 - 2 * (p i j * x i * y j) := by
    ring
  unfold cost
  simp only [he,sub_mul,one_mul,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => p i j * (y j)^2)]
  ring

variable {p : I → J → ℝ}

theorem cost_nonneg (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, ∑ j, p i j ≤ 1) (hc : ∀ j, ∑ i, p i j ≤ 1)
    (x : I → ℝ) (y : J → ℝ) : 0 ≤ cost p x y := by
  rw [cost_eq]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp i j) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hr i)) (sq_nonneg _)
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (hc j)) (sq_nonneg _)

theorem contraction (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, ∑ j, p i j ≤ 1) (hc : ∀ j, ∑ i, p i j ≤ 1)
    (c : ℝ) (_hc0 : 0 ≤ c) {x : I → ℝ} {y : J → ℝ}
    (x' : I → ℝ) (y' : J → ℝ)
    (hx : ∀ i, (x' i)^2 ≤ c * (x i)^2)
    (hy : ∀ j, (y' j)^2 ≤ c * (y j)^2)
    (hd : ∀ i j, (x' i - y' j)^2 ≤ c * (x i - y j)^2) :
    cost p x' y' ≤ c * cost p x y := by
  have weight {w a b : ℝ} (hw : 0 ≤ w) (h : a ≤ c * b) :
      w * a ≤ c * (w * b) := by
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left h hw
  rw [cost_eq p x' y',cost_eq p x y]
  simp only [mul_add,Finset.mul_sum]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      weight (hp i j) (hd i j)
  · exact Finset.sum_le_sum fun i _ =>
      weight (sub_nonneg.mpr (hr i)) (hx i)
  · exact Finset.sum_le_sum fun j _ =>
      weight (sub_nonneg.mpr (hc j)) (hy j)

end Overlap

end Ordered.ScaleEvolution
end
