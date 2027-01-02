-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailSquare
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

/-! The time weight with exponent 1/508 balances the 127 powers in the dual estimate against the quarter power in the increment norm. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace ResolventTail
variable {g : Model I} (b : TruePair.Block.Path g) {p : Heat g}
variable {s t u M : ℝ}

def budget (s u : ℝ) := s^((1:ℝ)/508) * u^(-(507:ℝ)/508)

theorem integral_budget (hs : 0 < s) :
    IntegrableOn (budget s) (Ioc 0 s⁻¹) ∧ (∫ u in Ioc 0 s⁻¹, budget s u) = 508 := by
  refine ⟨(intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s⁻¹)
    (by norm_num : (-1:ℝ) < -507/508)).1.const_mul _,?_⟩
  unfold budget
  rw [integral_const_mul,← intervalIntegral.integral_of_le (inv_nonneg.mpr hs.le),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -507/508)),
    show -(507:ℝ)/508 + 1 = 1/508 by norm_num,zero_rpow (by norm_num),sub_zero,
    inv_rpow hs.le,← mul_div_assoc,mul_inv_cancel₀ (rpow_pos_of_pos hs _).ne']
  norm_num

theorem young {a x v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hx : 0 ≤ x) :
    a^127 * x ≤ v * a^128 + (v^127)⁻¹ * x^128 := by
  rcases le_total x (v*a) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^127)).trans_eq (by ring)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [le_inv_mul_iff₀ (by positivity),← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 127) hx).trans_eq (by ring)

theorem weight {a x : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hu : 0 < u) :
    u⁻¹ * (a^127 * |x|) ≤ budget s u * a^128 +
      (s^(-(1:ℝ)/4) * u^(-(5:ℝ)/4)) * x^128 := by
  let v := s^((1:ℝ)/508) * u^((1:ℝ)/508)
  have hv : 0 < v := by unfold v; positivity
  have h1 : u⁻¹ * v = budget s u := by
    unfold v budget
    rw [mul_left_comm,← rpow_neg_one,← rpow_add hu]
    norm_num
  have h2 : u⁻¹ * (v^127)⁻¹ = s^(-(1:ℝ)/4) * u^(-(5:ℝ)/4) := by
    unfold v
    rw [mul_pow,← rpow_mul_natCast hs.le,← rpow_mul_natCast hu.le,
      mul_inv,mul_left_comm,← rpow_neg hs.le,← rpow_neg hu.le,← rpow_neg_one,
      ← rpow_add hu]
    norm_num
  refine (mul_le_mul_of_nonneg_left (young ha hv (abs_nonneg x)) (inv_nonneg.mpr hu.le)).trans_eq ?_
  rw [mul_add,← mul_assoc,h1,← mul_assoc,h2,(show Even 128 by decide).pow_abs]

end ResolventTail

end Ordered.ScaleEvolution
end
