-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace Ordered.Marks

theorem localization {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hint : ∀ f : Fin p → ι, Integrable (fun x => ∏ j, X (f j) x) μ)
    (hmom : ∀ f : Fin p → ι, 0 ≤ ∫ x, (∏ j, X (f j) x) ∂μ) :
    (∫ x, (∑ i, a i * X i x)^p ∂μ) ≤ ∫ x, (∑ i, b i * X i x)^p ∂μ := by
  classical
  have expand (c : ι → ℝ) :
      (∫ x, (∑ i, c i * X i x)^p ∂μ) =
        ∑ f : Fin p → ι, (∏ j, c (f j)) * ∫ x, (∏ j, X (f j) x) ∂μ := by
    simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
    rw [integral_finsetSum _ (fun f _ => (hint f).const_mul _)]
    simp_rw [integral_const_mul]
  rw [expand,expand]
  refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_right ?_ (hmom f)
  exact Finset.prod_le_prod₀ (fun _ _ => ha _) (fun _ _ => hab _)

end Ordered.Marks
end
