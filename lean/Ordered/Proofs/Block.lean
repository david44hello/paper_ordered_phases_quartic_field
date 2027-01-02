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
namespace Ordered.Block

def order (θ L : ℝ) : ℕ := 2 * ⌊θ * L ^ 3 / 2⌋₊

theorem block_pair_eq {C R x y : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (h : ∀ γ : ℝ, 0 < γ → ∃ θ : ℝ, 0 < θ ∧ ∃ᶠ L : ℝ in atTop,
      R^3/2 * (L/(2*R)-3) * (L/(2*R))^2 * |x-y| ≤
        Real.exp (2*C*L^2 / (order θ L : ℝ)) * γ * L^3) : x = y := by
  by_contra hxy
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h64exp : 0 < 64 * Real.exp 1 := by linarith only [hexp1]
  have hγ : 0 < |x - y| / (64 * Real.exp 1) := div_pos hd h64exp
  obtain ⟨θ, hθ, hfreq⟩ := h (|x - y| / (64 * Real.exp 1)) hγ
  obtain ⟨L, hL₀, h_ineq⟩ :=
    Filter.frequently_atTop.mp hfreq (1 + 12 * R + 4 / θ + 4 * C / θ)
  have h4θ_pos : 0 < 4 / θ := div_pos (by norm_num) hθ
  have h4C_nonneg : 0 ≤ 4 * C / θ := div_nonneg (by linarith only [hC]) hθ.le
  have hL1 : 1 ≤ L := by linarith only [hL₀, hR, h4θ_pos, h4C_nonneg]
  have hL12R : 12 * R ≤ L := by linarith only [hL₀, h4θ_pos, h4C_nonneg]
  have hL4θ : 4 / θ ≤ L := by linarith only [hL₀, hR, h4C_nonneg]
  have hL4C : 4 * C / θ ≤ L := by linarith only [hL₀, hR, h4θ_pos]
  have hL_pos : 0 < L := by linarith only [hL1]
  have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
  have hL_le_L3 : L ≤ L ^ 3 := by
    have h1 : 0 ≤ (L - 1) * L ^ 2 :=
      mul_nonneg (by linarith only [hL1]) (sq_nonneg L)
    have h2 : 0 ≤ (L - 1) * L := mul_nonneg (by linarith only [hL1]) hL_pos.le
    linarith only [h1, h2]
  have h4_le : 4 ≤ θ * L ^ 3 := by
    have h1 : 4 / θ ≤ L ^ 3 := hL4θ.trans hL_le_L3
    have h2 : 4 / θ * θ ≤ L ^ 3 * θ := mul_le_mul_of_nonneg_right h1 hθ.le
    rw [div_mul_cancel₀ _ hθ.ne', mul_comm (L ^ 3) θ] at h2
    exact h2
  have h_ord_eq : (order θ L : ℝ) = 2 * (⌊θ * L ^ 3 / 2⌋₊ : ℝ) := by
    simp only [order, Nat.cast_mul, Nat.cast_ofNat]
  have h_floor : θ * L ^ 3 / 2 < (⌊θ * L ^ 3 / 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (θ * L ^ 3 / 2)
  have h_ord_gt : θ * L ^ 3 / 2 < (order θ L : ℝ) := by
    linarith only [h4_le, h_ord_eq, h_floor]
  have h_ord_pos : 0 < (order θ L : ℝ) := by
    linarith only [h4_le, h_ord_gt]
  have h4C_le : 4 * C ≤ θ * L := by
    have h1 : 4 * C / θ * θ ≤ L * θ := mul_le_mul_of_nonneg_right hL4C hθ.le
    rw [div_mul_cancel₀ _ hθ.ne', mul_comm L θ] at h1
    exact h1
  have h4CL2_le : 4 * C * L ^ 2 ≤ θ * L ^ 3 := by
    calc
      4 * C * L ^ 2 ≤ (θ * L) * L ^ 2 :=
        mul_le_mul_of_nonneg_right h4C_le (sq_nonneg L)
      _ = θ * L ^ 3 := by ring
  have h2CL2_le : 2 * C * L ^ 2 ≤ (order θ L : ℝ) := by
    linarith only [h4CL2_le, h_ord_gt]
  have h_div_le1 : 2 * C * L ^ 2 / (order θ L : ℝ) ≤ 1 :=
    (div_le_one h_ord_pos).mpr h2CL2_le
  have h_exp_le : Real.exp (2 * C * L ^ 2 / (order θ L : ℝ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr h_div_le1
  have hLR : L / (2 * R) * R = L / 2 := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hR.ne']
  have h_lhs_id :
      R ^ 3 / 2 * (L / (2 * R) - 3) * (L / (2 * R)) ^ 2 =
        L ^ 3 / 32 + L ^ 2 * (L - 12 * R) / 32 := by
    calc
      R ^ 3 / 2 * (L / (2 * R) - 3) * (L / (2 * R)) ^ 2 =
          ((L / (2 * R) * R - 3 * R) * (L / (2 * R) * R) ^ 2) / 2 := by ring
      _ = ((L / 2 - 3 * R) * (L / 2) ^ 2) / 2 := by rw [hLR]
      _ = L ^ 3 / 32 + L ^ 2 * (L - 12 * R) / 32 := by ring
  have h_rem_nonneg : 0 ≤ L ^ 2 * (L - 12 * R) / 32 :=
    div_nonneg (mul_nonneg (sq_nonneg L) (by linarith only [hL12R])) (by norm_num)
  have h_pref_ge :
      L ^ 3 / 32 ≤ R ^ 3 / 2 * (L / (2 * R) - 3) * (L / (2 * R)) ^ 2 := by
    rw [h_lhs_id]
    linarith only [h_rem_nonneg]
  have h_lhs_ge :
      L ^ 3 / 32 * |x - y| ≤
        R ^ 3 / 2 * (L / (2 * R) - 3) * (L / (2 * R)) ^ 2 * |x - y| :=
    mul_le_mul_of_nonneg_right h_pref_ge hd.le
  have h_rhs_le1 :
      Real.exp (2 * C * L ^ 2 / (order θ L : ℝ)) *
          (|x - y| / (64 * Real.exp 1)) * L ^ 3 ≤
        Real.exp 1 * (|x - y| / (64 * Real.exp 1)) * L ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_exp_le hγ.le) hL3_pos.le
  have hexp_cancel :
      Real.exp 1 * (|x - y| / (64 * Real.exp 1)) = |x - y| / 64 := by
    rw [div_mul_eq_div_div, mul_comm (Real.exp 1), div_mul_cancel₀ _ hexp1.ne']
  have h_rhs_eq :
      Real.exp 1 * (|x - y| / (64 * Real.exp 1)) * L ^ 3 =
        L ^ 3 / 64 * |x - y| := by
    rw [hexp_cancel]
    ring
  have h_chain : L ^ 3 / 32 * |x - y| ≤ L ^ 3 / 64 * |x - y| := by
    calc
      L ^ 3 / 32 * |x - y| ≤
          R ^ 3 / 2 * (L / (2 * R) - 3) * (L / (2 * R)) ^ 2 * |x - y| := h_lhs_ge
      _ ≤ Real.exp (2 * C * L ^ 2 / (order θ L : ℝ)) *
            (|x - y| / (64 * Real.exp 1)) * L ^ 3 := h_ineq
      _ ≤ Real.exp 1 * (|x - y| / (64 * Real.exp 1)) * L ^ 3 := h_rhs_le1
      _ = L ^ 3 / 64 * |x - y| := h_rhs_eq
  have h_prod_pos : 0 < L ^ 3 * |x - y| := mul_pos hL3_pos hd
  linarith only [h_chain, h_prod_pos]

end Ordered.Block
end
