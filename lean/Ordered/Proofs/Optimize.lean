-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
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

/-! Passing from the signed angular observations to the cost at a single scale.
No estimate is required uniformly in the phase parameter or in the scale. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Ordered

def width : ℝ := Real.log (3 / 2)
theorem width_pos : 0 < width := Real.log_pos (by norm_num)

def angle (n : ℕ) : ℝ := width / n

/-- If a sum of absolute values is bounded and its signed terms have a common
first-order expansion, the same budget controls the limiting coefficient. -/
theorem sum_linear_limit {A M K : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∃ s : ℕ → ℝ,
      (∀ j < n, |s j - A * angle n| ≤ K * (angle n)^2) ∧
      ∑ j ∈ Finset.range n, |s j| ≤ M) :
    |A| * width ≤ M := by
  have lim : Tendsto (fun n : ℕ => M + (K * width^2) / (n : ℝ)) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M) (f := atTop (α := ℕ))).add
      ((tendsto_const_nhds (x := K * width^2)).div_atTop tendsto_natCast_atTop_atTop)
  apply ge_of_tendsto lim
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨s, hs, hsum⟩ := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have ha : 0 ≤ angle n := div_nonneg width_pos.le hn'.le
  have point (j : ℕ) (hj : j ∈ Finset.range n) :
      |A| * angle n ≤ |s j| + K * angle n ^ 2 := by
    rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha]
    have h₁ := hs j (Finset.mem_range.mp hj)
    have h₂ := abs_sub_abs_le_abs_sub (A * angle n) (s j)
    rw [abs_sub_comm] at h₂
    linarith
  calc
    |A| * width = ∑ _j ∈ Finset.range n, |A| * angle n := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, angle]
      field_simp
    _ ≤ ∑ j ∈ Finset.range n, (|s j| + K * angle n ^ 2) := Finset.sum_le_sum point
    _ ≤ M + K * width^2 / (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine add_le_add hsum (le_of_eq ?_)
      unfold angle
      field_simp

/-- The two rotations about opposite centers differ by a translation.
The bound is valid also for a zero loss, without dividing by the loss. -/
theorem subtract_optimize {R D L C Δ : ℝ} (hR : 0 < R) (hC : 0 < C) (hΔ : 0 ≤ Δ)
    (hm : ∀ t : ℝ, 0 < t → |t * (L - R*D)| * width ≤ C * (R^2 + t^2 * Δ))
    (hp : ∀ t : ℝ, 0 < t → |t * (L + R*D)| * width ≤ C * (R^2 + t^2 * Δ)) :
    D^2 ≤ (2*C/width)^2 * Δ := by
  have hw := width_pos
  by_cases hd : D = 0
  · rw [hd, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) hΔ
  have hD := abs_pos.mpr hd
  have angleBound (t : ℝ) (ht : 0 < t) : t * R * |D| * width ≤ C * (R^2 + t^2 * Δ) := by
    have aux := abs_sub (t * (L + R*D)) (t * (L - R*D))
    rw [show t * (L + R*D) - t * (L - R*D) = (2*t*R)*D by ring, abs_mul,
      abs_of_pos (by positivity : 0 < 2*t*R)] at aux
    linarith only [mul_le_mul_of_nonneg_right aux hw.le, hm t ht, hp t ht]
  have opt := angleBound (2*C*R/(width*|D|)) (by positivity)
  have target : |D|^2 ≤ (2*C/width)^2 * Δ := by
    field_simp at opt ⊢
    nlinarith only [opt]
  rwa [sq_abs] at target

end Ordered
end
