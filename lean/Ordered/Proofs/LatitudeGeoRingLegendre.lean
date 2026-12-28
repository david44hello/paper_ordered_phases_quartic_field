-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakLegendre
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Tactic.Basify

/-! The three-term recurrence gives eigenpolynomials of the Legendre operator, and every eigenpolynomial of the same rate is a multiple of them. -/
@[expose] public section
noncomputable section
open Polynomial
namespace Ordered.Charts.Zonal

/-- Legendre polynomials by the recurrence. The second component is the next one. -/
def pairs : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1,X)
  | k+1 => ((pairs k).2,C (((k:ℝ)+2)⁻¹) *
      (C (2*(k:ℝ)+3) * X * (pairs k).2 - C ((k:ℝ)+1) * (pairs k).1))

def leg (k : ℕ) : ℝ[X] := (pairs k).1

theorem leg_zero : leg 0 = 1 := rfl
theorem leg_one : leg 1 = X := rfl

theorem leg_step (k : ℕ) : C ((k:ℝ)+2) * leg (k+2) =
    C (2*(k:ℝ)+3) * X * leg (k+1) - C ((k:ℝ)+1) * leg k := by
  change C ((k:ℝ)+2) * (C (((k:ℝ)+2)⁻¹) * _) = _
  rw [← mul_assoc,← C_mul,mul_inv_cancel₀ (by positivity),C_1,one_mul]
  rfl

theorem leg_eval (P : ℕ → ℝ → ℝ) (h0 : ∀ t, P 0 t = 1)
    (hs : ∀ t (j : ℕ), ((j:ℝ)+1) * P (j+1) t = (2*j+1)*t*P j t - j*P (j-1) t) (k : ℕ) (t : ℝ) :
    P k t = (leg k).eval t := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [h0,leg_zero]
    · have h := hs t 0
      simp only [Nat.cast_zero,zero_add,mul_zero,one_mul,zero_mul,sub_zero,h0,mul_one] at h
      simp [leg_one,h]
    · have h := hs t (k+1)
      have h2 := congrArg (eval t) (leg_step k)
      simp only [eval_mul,eval_C,eval_sub,eval_X] at h2
      rw [ih (k+1) (by omega),show k+1-1 = k by omega,ih k (by omega)] at h
      push_cast at h
      apply mul_left_cancel₀ (show (k:ℝ)+2 ≠ 0 by positivity)
      rw [h2]
      linarith

theorem leg_relations (k : ℕ) :
    derivative (leg (k+1)) = X * derivative (leg k) + C ((k:ℝ)+1) * leg k ∧
    X * derivative (leg (k+1)) - derivative (leg k) = C ((k:ℝ)+1) * leg (k+1) := by
  induction k with
  | zero => simp [leg_zero,leg_one]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    have h3 := leg_step k
    have h4 := congrArg derivative h3
    simp only [derivative_mul,derivative_sub,derivative_C,derivative_X,zero_mul,zero_add,mul_one] at h4
    have hc : C ((k:ℝ)+2) ≠ 0 := C_ne_zero.mpr (by positivity)
    have ha : derivative (leg (k+2)) = X * derivative (leg (k+1)) + C ((k:ℝ)+2) * leg (k+1) := by
      apply mul_left_cancel₀ hc
      simp only [map_add,map_mul,map_natCast,map_ofNat,map_one] at *
      linear_combination h4 + ((k:ℝ[X])+1) * h2
    constructor
    · rw [ha]
      push_cast
      rw [show (k:ℝ)+1+1 = k+2 by ring]
    · rw [show k+1+1 = k+2 by rfl,ha]
      push_cast
      rw [show (k:ℝ)+1+1 = k+2 by ring]
      simp only [map_add,map_mul,map_natCast,map_ofNat,map_one] at *
      linear_combination -h1 + X * h2 - h3

theorem leg_eigen (k : ℕ) : Eigen (leg k) k := by
  unfold Eigen
  rcases k with _ | k
  · simp [leg_zero,rate,legendre_apply]
  obtain ⟨h1,h2⟩ := leg_relations k
  have h3 : (1-X^2) * derivative (leg (k+1)) = C ((k:ℝ)+1) * (leg k - X * leg (k+1)) := by
    linear_combination h1 - X * h2
  rw [legendre_apply,h3,Polynomial.smul_eq_C_mul,rate]
  simp only [derivative_mul,derivative_C,zero_mul,zero_add,derivative_sub,derivative_X,one_mul]
  push_cast
  simp only [map_add,map_mul,map_neg,map_natCast,map_ofNat,map_one] at *
  linear_combination -((k:ℝ[X])+1) * h2

theorem legendre_coeff (p : ℝ[X]) {n : ℕ} (h : p.natDegree ≤ n) :
    (legendre p).coeff n = -(rate n) * p.coeff n := by
  have he : legendre p = derivative (derivative p) - X * (X * derivative (derivative p)) -
      2 * (X * derivative p) := by
    rw [legendre_apply,derivative_mul]
    simp
    ring
  have h1 : (derivative (derivative p)).coeff n = 0 := by
    rw [coeff_derivative,coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have h2 : (X * (X * derivative (derivative p))).coeff n = (n:ℝ)*(n-1)*p.coeff n := by
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [coeff_X_mul,coeff_X_mul,coeff_derivative,coeff_derivative]
      push_cast
      ring
  have h3 : (X * derivative p).coeff n = n*p.coeff n := by
    rcases n with _ | n
    · simp
    · rw [coeff_X_mul,coeff_derivative]
      push_cast
      ring
  rw [he,coeff_sub,coeff_sub,h1,h2,show (2:ℝ[X]) = C 2 from (map_ofNat C 2).symm,coeff_C_mul,h3,rate]
  ring

theorem eigen_degree {p : ℝ[X]} {k : ℕ} (h : Eigen p k) (h0 : p ≠ 0) : p.natDegree = k := by
  have h1 := legendre_coeff p le_rfl
  rw [show legendre p = -(rate k) • p from h,Polynomial.smul_eq_C_mul,coeff_C_mul] at h1
  have h2 : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
  have h3 : rate k = rate p.natDegree := by
    have := mul_right_cancel₀ h2 h1
    linarith
  rcases lt_trichotomy p.natDegree k with hl | hl | hl
  · exact absurd h3 (rate_lt hl).ne'
  · exact hl
  · exact absurd h3 (rate_lt hl).ne

theorem leg_ne (k : ℕ) : leg k ≠ 0 := by
  have h : (leg k).eval 1 = 1 := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | k
      · simp [leg_zero]
      · simp [leg_one]
      · have h2 := congrArg (eval 1) (leg_step k)
        simp only [eval_mul,eval_C,eval_sub,eval_X,ih (k+1) (by omega),ih k (by omega)] at h2
        apply mul_left_cancel₀ (show (k:ℝ)+2 ≠ 0 by positivity)
        linarith
  intro h0
  simp [h0] at h

/-- Uniqueness up to a factor. -/
theorem eigen_unique {p : ℝ[X]} {k : ℕ} (h : Eigen p k) : ∃ c : ℝ, p = c • leg k := by
  let c := p.coeff k / (leg k).coeff k
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra hn
  have hk := eigen_degree (leg_eigen k) (leg_ne k)
  have h1 : (leg k).coeff k ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr (leg_ne k)
    rwa [leadingCoeff,hk] at this
  have he : Eigen (p - c • leg k) k := by
    unfold Eigen
    rw [map_sub,map_smul,show legendre p = _ from h,show legendre (leg k) = _ from leg_eigen k,
      smul_sub,smul_comm]
  have hd := eigen_degree he hn
  have h2 := leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,hd,coeff_sub,Polynomial.smul_eq_C_mul,coeff_C_mul] at h2
  exact h2 (by unfold c; field_simp; ring)

end Ordered.Charts.Zonal
end
