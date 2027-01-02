-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Convex.Integral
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

/-! From the moment of order 2n to the moment of order 4n, given a bound for the
square centered with an independent copy. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Ordered.Profile.Built.RoughPath

theorem even_split (x z : ℝ) (n : ℕ) : (x+z)^(2*n) ≤ 4^n * (x^(2*n)+z^(2*n)) ∧
    (x-z)^(2*n) ≤ 4^n * (x^(2*n)+z^(2*n)) := by
  have h (x z : ℝ) : (x+z)^(2*n) ≤ 4^n * (x^(2*n)+z^(2*n)) := by
    have h₁ := add_pow_le (abs_nonneg x) (abs_nonneg z) (2*n)
    rw [(even_two_mul n).pow_abs,(even_two_mul n).pow_abs] at h₁
    have h₂ : (x+z)^(2*n) ≤ (|x|+|z|)^(2*n) := by
      rw [← (even_two_mul n).pow_abs (x+z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _
    refine h₂.trans (h₁.trans (mul_le_mul_of_nonneg_right ?_ ?_))
    · rw [show (4:ℝ)^n = 2^(2*n) by rw [pow_mul]; norm_num]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    · exact add_nonneg ((even_two_mul n).pow_nonneg _) ((even_two_mul n).pow_nonneg _)
  refine ⟨h x z,?_⟩
  have := h x (-z)
  rwa [Even.neg_pow (even_two_mul n),← sub_eq_add_neg] at this

section Abstract
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {A : X → ℝ}

/-- The passage from order 2n to order 4n, for the square centered with an independent copy. -/
theorem double_moment (hm : Measurable A) (hi : ∀ n, Integrable (fun x => A x^n) μ) (n : ℕ)
    (hL : (∫ z, (A z.1^2-A z.2^2)^(2*n) ∂μ.prod μ) ≤ (2*4^n * ∫ x, A x^(2*n) ∂μ)^2) :
    (∫ x, A x^(4*n) ∂μ) ≤ 4^n * ((∫ x, A x^2 ∂μ)^(2*n) + (2*4^n * ∫ x, A x^(2*n) ∂μ)^2) := by
  let a := ∫ x, A x^2 ∂μ
  have hp : Integrable (fun z : X × X => (A z.1^2-A z.2^2)^(2*n)) (μ.prod μ) := by
    have h₁ : Integrable (fun z : X × X => 4^n * ((A z.1^2)^(2*n)+(A z.2^2)^(2*n))) (μ.prod μ) := by
      simp_rw [← pow_mul]
      exact (((hi _).comp_fst μ).add ((hi _).comp_snd μ)).const_mul _
    refine h₁.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg ((even_two_mul n).pow_nonneg _)]
    exact (even_split _ _ n).2
  have hj : ∀ᵐ x ∂μ, (A x^2-a)^(2*n) ≤ ∫ u, (A x^2-A u^2)^(2*n) ∂μ := by
    filter_upwards [hp.prod_right_ae] with x hx
    have hc : ConvexOn ℝ univ (fun x : ℝ => x^(2*n)) := (even_two_mul n).convexOn_pow
    have hf : Integrable (fun u => A x^2-A u^2) μ := (integrable_const _).sub (hi 2)
    have h := hc.map_integral_le (μ := μ) (f := fun u => A x^2-A u^2)
      (continuous_pow _).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hf hx
    rwa [integral_sub (integrable_const _) (hi 2),integral_const,probReal_univ,one_smul] at h
  have hc : Integrable (fun x => (A x^2-a)^(2*n)) μ := by
    have h₁ : Integrable (fun x => 4^n * ((A x^2)^(2*n)+a^(2*n))) μ := by
      simp_rw [← pow_mul]
      exact ((hi _).add (integrable_const _)).const_mul _
    refine h₁.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg ((even_two_mul n).pow_nonneg _)]
    exact (even_split _ _ n).2
  have hd : (∫ x, (A x^2-a)^(2*n) ∂μ) ≤ (2*4^n * ∫ x, A x^(2*n) ∂μ)^2 := by
    refine (integral_mono_ae hc hp.integral_prod_left hj).trans ?_
    rw [← integral_prod _ hp]
    exact hL
  calc
    _ ≤ ∫ x, 4^n * ((A x^2-a)^(2*n)+a^(2*n)) ∂μ := by
      refine integral_mono (hi _) ((hc.add (integrable_const _)).const_mul _) fun x => ?_
      have h := (even_split (A x^2-a) a n).1
      rw [sub_add_cancel,← pow_mul,show 2*(2*n) = 4*n by ring] at h
      exact h
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hc (integrable_const _),integral_const,probReal_univ,
        one_smul,add_comm]
      gcongr

end Abstract

end Ordered.Profile.Built.RoughPath
end
