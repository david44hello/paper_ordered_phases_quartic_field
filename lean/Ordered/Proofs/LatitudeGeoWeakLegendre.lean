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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! The Legendre operator on polynomials. Its eigenpolynomials span all polynomials. -/
@[expose] public section
noncomputable section
open Polynomial
namespace Ordered.Charts.Zonal

/-- The operator ((1-X²)p')'. -/
def legendre : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  derivative ∘ₗ LinearMap.mulLeft ℝ (1 - X^2) ∘ₗ derivative

theorem legendre_apply (p : ℝ[X]) :
    legendre p = derivative ((1 - X^2) * derivative p) := rfl

theorem legendre_eval (p : ℝ[X]) (x : ℝ) : (legendre p).eval x =
    (1-x^2) * (derivative (derivative p)).eval x - 2*x*(derivative p).eval x := by
  rw [legendre_apply, derivative_mul]
  simp
  ring

def rate (k : ℕ) : ℝ := k*(k+1)

theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := by unfold rate; positivity

theorem rate_lt {k n : ℕ} (h : k < n) : rate k < rate n := by
  have h1 : (k:ℝ) < n := Nat.cast_lt.mpr h
  have h2 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  unfold rate
  nlinarith

def Eigen (p : ℝ[X]) (k : ℕ) := legendre p = -(rate k) • p

def below (n : ℕ) : Submodule ℝ ℝ[X] := Submodule.span ℝ {p | ∃ k < n, Eigen p k}

theorem below_mono (n : ℕ) : below n ≤ below (n+1) :=
  Submodule.span_mono fun _ ⟨k,hk,h⟩ => ⟨k,hk.trans n.lt_succ_self,h⟩

/-- The shifted operator is onto below its own eigenvalue. -/
theorem below_solve {n : ℕ} {r : ℝ[X]} (hr : r ∈ below n) :
    ∃ q ∈ below n, legendre q + rate n • q = r := by
  induction hr using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k,hk,h⟩ := hp
    have hd : rate n - rate k ≠ 0 := (sub_pos.mpr (rate_lt hk)).ne'
    refine ⟨(rate n - rate k)⁻¹ • p, Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,hk,h⟩), ?_⟩
    rw [map_smul, h, smul_smul, smul_smul, ← add_smul]
    rw [show (rate n - rate k)⁻¹ * -rate k + rate n * (rate n - rate k)⁻¹ = 1 by
      field_simp; ring, one_smul]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,h1⟩ := hx
    obtain ⟨q,hq,h2⟩ := hy
    exact ⟨p+q, add_mem hp hq, by rw [map_add, smul_add, ← h1, ← h2]; abel⟩
  | smul c x _ hx =>
    obtain ⟨p,hp,h1⟩ := hx
    exact ⟨c • p, Submodule.smul_mem _ _ hp, by rw [map_smul, smul_comm, ← h1, smul_add]⟩

theorem legendre_power (n : ℕ) :
    legendre (X^n) + rate n • X^n = C ((n:ℝ)*(n-1)) * X^(n-2) := by
  rw [legendre_apply]
  rcases n with _ | _ | n
  · simp [rate]
  · simp [rate, Polynomial.smul_eq_C_mul]
  · simp only [derivative_X_pow, derivative_mul, derivative_sub, derivative_one, rate,
      Polynomial.smul_eq_C_mul, Nat.add_sub_cancel, derivative_C]
    rw [show n+1+1-2 = n by omega]
    push_cast
    have h2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    simp only [map_mul, map_add, map_sub, map_natCast, map_one, h2]
    ring

theorem power_mem (n : ℕ) : ∀ k < n, (X^k : ℝ[X]) ∈ below n := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact below_mono n (ih k h)
    have hr : C ((k:ℝ)*(k-1)) * X^(k-2) ∈ below k := by
      rw [← Polynomial.smul_eq_C_mul]
      rcases k with _ | k
      · simp
      · exact Submodule.smul_mem _ _ (ih _ (by omega))
    obtain ⟨q,hq,he⟩ := below_solve hr
    have h1 : Eigen (X^k - q) k := by
      have h2 := legendre_power k
      rw [← he] at h2
      unfold Eigen
      rw [map_sub, smul_sub, neg_smul, neg_smul]
      linear_combination (exp := 1) h2
    have h3 : (X^k - q) + q ∈ below (k+1) :=
      add_mem (Submodule.subset_span ⟨k, k.lt_succ_self, h1⟩) (below_mono k hq)
    rwa [sub_add_cancel] at h3

/-- A linear functional which vanishes on all eigenpolynomials is zero. -/
theorem functional_zero (φ : ℝ[X] →ₗ[ℝ] ℝ) (h : ∀ p k, Eigen p k → φ p = 0) (p : ℝ[X]) :
    φ p = 0 := by
  have hb (n : ℕ) : below n ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun q ⟨k,_,hq⟩ => LinearMap.mem_ker.mpr (h q k hq)
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul,
    LinearMap.mem_ker.mp (hb _ (power_mem (k+1) k k.lt_succ_self)), smul_zero]

end Ordered.Charts.Zonal
end
