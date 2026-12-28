-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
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

/-!
# Dyadic summation for quantitative translation stability

Section 25 of `the paper` bounds the squared derivative by a constant times
`J R - J (4 * R)` at each admissible dyadic radius. Consecutive powers of two
turn this into a two-step difference. Only the first two values of `J` need
upper bounds and only the last two need lower bounds.
-/

@[expose] public section

noncomputable section

namespace Ordered.Dyadic

/-- Summing two-step differences leaves two terms at each end. -/
theorem sum_two_step_sub (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i + 2)) =
      f 0 + f 1 - (f n + f (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- There are at least `(2/5) * log (H/r)` consecutive powers of two in
`[2r, H/8]`. The starting exponent can be negative. -/
theorem exists_dyadic_scales {r H : ℝ} (hr : 0 < r) (hH : 64 * r ≤ H) :
    ∃ (k : ℤ) (n : ℕ), 2 * Real.log (H / r) ≤ 5 * (n : ℝ) ∧
      ∀ i : ℕ, i < n →
        2 * r ≤ (2 : ℝ) ^ k * 2 ^ i ∧ 8 * ((2 : ℝ) ^ k * 2 ^ i) ≤ H := by
  -- Increase 2r to a power of two, losing strictly less than a factor of two.
  obtain ⟨j, hj, hstart⟩ :=
    exists_mem_Ioc_zpow (show 0 < 2 * r by positivity) (show (1 : ℝ) < 2 by norm_num)
  have hfirst : (2 : ℝ) ^ (j + 1) < 4 * r := by
    rw [zpow_add₀ (by norm_num), zpow_one]
    linarith only [hj]
  -- Even when H = 64r we can take the first two scales.
  have h64 : 0 < 64 * r := by positivity
  obtain ⟨m, hm, hm'⟩ :=
    exists_nat_pow_near ((one_le_div h64).2 hH) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨j + 1, m + 2, ?_, fun i hi => ⟨?_, ?_⟩⟩
  · have hratio : H / r < (2 : ℝ) ^ (m + 7) := by
      rw [div_lt_iff₀ h64, pow_succ] at hm'
      rw [div_lt_iff₀ hr, pow_add]
      linarith only [hm']
    have hlog := Real.log_lt_log (div_pos (h64.trans_le hH) hr) hratio
    rw [Real.log_pow] at hlog
    push_cast at hlog ⊢
    have htwo : Real.log 2 ≤ 5 / 7 := by linarith only [Real.log_two_lt_d9]
    have hmul := mul_le_mul_of_nonneg_left htwo (show 0 ≤ (m : ℝ) + 7 by positivity)
    linarith only [hlog, hmul, Nat.cast_nonneg (α := ℝ) m]
  · exact hstart.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  · have hpow : (2 : ℝ) ^ i ≤ 2 ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hi)
    calc
      8 * ((2 : ℝ) ^ (j + 1) * 2 ^ i) ≤ 8 * (4 * r * 2 ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfirst.le hpow (by positivity) (by positivity))
          (by norm_num)
      _ = 2 ^ m * (64 * r) := by rw [pow_succ]; ring
      _ ≤ H := (le_div_iff₀ h64).1 hm

/-- The dyadic summation step in Section 25. No monotonicity of `J` is required. -/
theorem sq_le_of_dyadic_drop {J : ℝ → ℝ} {V D C r H : ℝ}
    (hV : 0 ≤ V) (hC : 0 ≤ C) (hr : 0 < r) (hH : 64 * r ≤ H)
    (hJ : ∀ R : ℝ, 0 ≤ J R ∧ J R ≤ V)
    (hdrop : ∀ R : ℝ, (∃ k : ℤ, R = (2 : ℝ) ^ k) → 2 * r ≤ R → 8 * R ≤ H →
      D ^ 2 ≤ C * (J R - J (4 * R))) :
    D ^ 2 ≤ (5 * C / Real.log (H / r)) * V := by
  obtain ⟨k, n, hcount, hscales⟩ := exists_dyadic_scales hr hH
  let R (i : ℕ) : ℝ := (2 : ℝ) ^ k * 2 ^ i
  let f (i : ℕ) := J (R i)
  have hsum : (n : ℝ) * D ^ 2 ≤ C * (2 * V) := by
    calc
      (n : ℝ) * D ^ 2 = ∑ _i ∈ Finset.range n, D ^ 2 := by simp
      _ ≤ ∑ i ∈ Finset.range n, C * (f i - f (i + 2)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hl, hu⟩ := hscales i (Finset.mem_range.mp hi)
        have hdyadic : R i = (2 : ℝ) ^ (k + (i : ℤ)) := by
          rw [zpow_add₀ (by norm_num), zpow_natCast]
        have hstep : R (i + 2) = 4 * R i := by
          unfold R
          rw [pow_add]
          ring
        unfold f
        rw [hstep]
        exact hdrop (R i) ⟨_, hdyadic⟩ hl hu
      _ = C * (f 0 + f 1 - (f n + f (n + 1))) := by
        rw [← Finset.mul_sum, sum_two_step_sub]
      _ ≤ C * (2 * V) := by
        apply mul_le_mul_of_nonneg_left _ hC
        unfold f
        linarith only [(hJ (R 0)).2, (hJ (R 1)).2, (hJ (R n)).1, (hJ (R (n + 1))).1]
  have hlog : 0 < Real.log (H / r) := Real.log_pos ((one_lt_div hr).2 (by linarith))
  have hn : 0 < (n : ℝ) := by linarith only [hlog, hcount]
  calc
    D ^ 2 ≤ C * (2 * V) / n := (le_div_iff₀ hn).2 (by rwa [mul_comm])
    _ ≤ (5 * C / Real.log (H / r)) * V := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hn hlog]
      linarith only [mul_le_mul_of_nonneg_right hcount (mul_nonneg hC hV)]

end Ordered.Dyadic

end
