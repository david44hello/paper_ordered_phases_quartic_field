-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal
namespace Ordered.Projection

theorem sine_error {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Ω → ℝ) (hd : Integrable d μ) {c t α l : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hα : 0 ≤ α)
    (hb : ∀ᵐ x ∂μ, |d x| ≤ c*α) (hm : |(∫ x, d x ∂μ) - α*l| ≤ c*α^2) :
    |(∫ x, Real.sin (t*d x) ∂μ) - t*α*l| ≤ ((t*c)^2 + t*c)*α^2 := by
  have nonneg_of_hasDerivAt_nonneg :
      ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → 0 ≤ f 0 →
      (∀ x, 0 < x → 0 ≤ f' x) → ∀ u : ℝ, 0 ≤ u → 0 ≤ f u := by
    intro f f' hf hf0 hf' u hu
    rcases eq_or_lt_of_le hu with rfl | hu'
    · exact hf0
    · obtain ⟨x₀, hx₀, hxeq⟩ := exists_hasDerivAt_eq_slope f f' hu'
        (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
      have h1 : 0 ≤ (f u - f 0) / (u - 0) := by
        rw [← hxeq]
        exact hf' x₀ hx₀.1
      have h2 : 0 ≤ f u - f 0 := by
        have hmul := mul_nonneg h1 (sub_nonneg.mpr hu)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hu'))] at hmul
      linarith
  have abs_sin_sub_le_sq : ∀ u : ℝ, |Real.sin u - u| ≤ u ^ 2 := by
    have hnonneg : ∀ v : ℝ, 0 ≤ v → |Real.sin v - v| ≤ v ^ 2 := by
      intro v hv
      have h1 : 0 ≤ v - Real.sin v :=
        nonneg_of_hasDerivAt_nonneg (fun x => x - Real.sin x) (fun x => 1 - Real.cos x)
          (fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
          (by simp)
          (fun x _ => by linarith [Real.cos_le_one x])
          v hv
      have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 2 * x - 1 + Real.cos x := fun x hx =>
        nonneg_of_hasDerivAt_nonneg (fun y => 2 * y - 1 + Real.cos y) (fun y => 2 - Real.sin y)
          (fun y => by
            have h := (((hasDerivAt_id' y).const_mul (2 : ℝ)).sub
              (hasDerivAt_const y (1 : ℝ))).add (Real.hasDerivAt_cos y)
            convert h using 1
            ring)
          (by rw [Real.cos_zero]; norm_num)
          (fun y _ => by linarith [Real.sin_le_one y])
          x hx
      have h3 : 0 ≤ v ^ 2 - v + Real.sin v :=
        nonneg_of_hasDerivAt_nonneg (fun x => x ^ 2 - x + Real.sin x)
          (fun x => 2 * x - 1 + Real.cos x)
          (fun x => by
            have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
              simpa using hasDerivAt_pow (2 : ℕ) x
            exact (hpow.sub (hasDerivAt_id' x)).add (Real.hasDerivAt_sin x))
          (by simp)
          (fun x hx => h2 x (le_of_lt hx))
          v hv
      rw [abs_le]
      constructor <;> linarith [sq_nonneg v]
    intro u
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have h := hnonneg (-u) (neg_nonneg.mpr hu)
      rw [Real.sin_neg, neg_sq] at h
      have heq : Real.sin u - u = -(-Real.sin u - -u) := by ring
      rw [heq, abs_neg]
      exact h
  have htd : Integrable (fun x => t * d x) μ := hd.const_mul t
  have hsin : Integrable (fun x => Real.sin (t * d x)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_sin.comp_aestronglyMeasurable htd.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one (t * d x))
  have hae : ∀ᵐ x ∂μ, |Real.sin (t * d x) - t * d x| ≤ (t * c) ^ 2 * α ^ 2 := by
    filter_upwards [hb] with x hx
    have h1 : |Real.sin (t * d x) - t * d x| ≤ (t * d x) ^ 2 := abs_sin_sub_le_sq (t * d x)
    have h2 : |t * d x| ≤ t * (c * α) := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hx (le_of_lt ht)
    have h3 : (t * d x) ^ 2 ≤ (t * (c * α)) ^ 2 := by
      rw [← sq_abs (t * d x), sq, sq]
      exact mul_le_mul h2 h2 (abs_nonneg _) (mul_nonneg (le_of_lt ht) (mul_nonneg hc hα))
    have h4 : (t * (c * α)) ^ 2 = (t * c) ^ 2 * α ^ 2 := by ring
    linarith
  have hint_err : |(∫ x, Real.sin (t * d x) ∂μ) - t * ∫ x, d x ∂μ| ≤ (t * c) ^ 2 * α ^ 2 := by
    rw [← integral_const_mul, ← integral_sub hsin htd]
    have hle1 : |∫ x, (Real.sin (t * d x) - t * d x) ∂μ| ≤
        ∫ x, |Real.sin (t * d x) - t * d x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ) (fun x => Real.sin (t * d x) - t * d x)
    have hle2 : ∫ x, |Real.sin (t * d x) - t * d x| ∂μ ≤
        ∫ _ : Ω, ((t * c) ^ 2 * α ^ 2) ∂μ :=
      integral_mono_ae
        ((integrable_const ((t * c) ^ 2 * α ^ 2)).mono'
          ((Real.continuous_sin.sub (continuous_id : Continuous fun x : ℝ => x)).abs.comp_aestronglyMeasurable
            htd.aestronglyMeasurable)
          (by
            filter_upwards [hae] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            exact hx))
        (integrable_const ((t * c) ^ 2 * α ^ 2))
        hae
    have hconst : ∫ _ : Ω, ((t * c) ^ 2 * α ^ 2) ∂μ = (t * c) ^ 2 * α ^ 2 := by
      simp
    linarith
  have hmean : |t * (∫ x, d x ∂μ) - t * α * l| ≤ t * c * α ^ 2 := by
    have heq : t * (∫ x, d x ∂μ) - t * α * l = t * ((∫ x, d x ∂μ) - α * l) := by ring
    rw [heq, abs_mul, abs_of_pos ht]
    have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt ht)
    rwa [← mul_assoc] at hmul
  have htri : |(∫ x, Real.sin (t * d x) ∂μ) - t * α * l| ≤
      |(∫ x, Real.sin (t * d x) ∂μ) - t * ∫ x, d x ∂μ| +
      |t * (∫ x, d x ∂μ) - t * α * l| :=
    abs_sub_le _ _ _
  have hrhs : (t * c) ^ 2 * α ^ 2 + t * c * α ^ 2 = ((t * c) ^ 2 + t * c) * α ^ 2 := by ring
  linarith

end Ordered.Projection
end
