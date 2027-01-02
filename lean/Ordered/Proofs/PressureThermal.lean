-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureTrace
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## The constant-trace input to §23

This gives an alternative to supplying (fr:all) directly. For the
eigenvalues of the transfer over L/N, it suffices to supply the thermal
bound at one step and the four power traces. All finite truncations use
the same spectrum. The countably infinite limit is included.
-/

open Finset

private theorem cross_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p q : ℕ} (hpq : p ≤ q) :
    x ^ (p + 1) * y ^ q + y ^ (p + 1) * x ^ q ≤
      x ^ p * y ^ (q + 1) + y ^ p * x ^ (q + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have h : 0 ≤ (x - y) * (x ^ r - y ^ r) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
  simp only [pow_succ, pow_add]
  linarith [mul_nonneg (mul_nonneg (pow_nonneg hx p) (pow_nonneg hy p)) h]

def powerSum (x : ℕ → ℝ) (m p : ℕ) := ∑ i ∈ range m, x i ^ p

variable {x : ℕ → ℝ}

theorem powerSum_ratio (hx : ∀ i, 0 ≤ x i) (m : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    powerSum x m (p + 1) * powerSum x m q ≤ powerSum x m p * powerSum x m (q + 1) := by
  have h := sum_le_sum (s := range m) fun i _ =>
    sum_le_sum (s := range m) fun j _ => cross_powers (hx i) (hx j) hpq
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum] at h
  unfold powerSum
  linarith

private theorem powerSum_pos (hx : ∀ i, 0 ≤ x i) (h₀ : 0 < x 0) {m : ℕ} (hm : 0 < m)
    (p : ℕ) : 0 < powerSum x m p :=
  (pow_pos h₀ p).trans_le (single_le_sum (f := fun i => x i ^ p)
    (fun i _ => pow_nonneg (hx i) _) (mem_range.mpr hm))

private theorem log_increment (hx : ∀ i, 0 ≤ x i) (h₀ : 0 < x 0) {m : ℕ} (hm : 0 < m)
    {p q : ℕ} (hpq : p ≤ q) :
    Real.log (powerSum x m (p + 1)) + Real.log (powerSum x m q) ≤
      Real.log (powerSum x m p) + Real.log (powerSum x m (q + 1)) := by
  have hp := powerSum_pos hx h₀ hm
  rw [← Real.log_mul (hp _).ne' (hp _).ne', ← Real.log_mul (hp _).ne' (hp _).ne']
  exact Real.log_le_log (mul_pos (hp _) (hp _)) (powerSum_ratio hx m hpq)

theorem finite_thermal (hx : ∀ i, 0 ≤ x i) (h₀ : 0 < x 0) {m : ℕ} (hm : 0 < m)
    {N : ℕ} (hN : 0 < N) :
    2 * Real.log (powerSum x m N) - Real.log (powerSum x m (2 * N)) ∈
      Set.Icc 0 (2 * Real.log (powerSum x m 1) - Real.log (powerSum x m 2)) := by
  constructor
  · have hp := powerSum_pos hx h₀ hm
    rw [sub_nonneg, ← Nat.cast_ofNat (n := 2) (R := ℝ), ← Real.log_pow]
    apply Real.log_le_log (hp _)
    rw [two_mul, sq]
    unfold powerSum
    rw [Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => x j ^ N) (fun j _ => pow_nonneg (hx j) _) hi)
      (pow_nonneg (hx i) _)
  · induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h₁ := log_increment hx h₀ hm (show n ≤ 2 * n by omega)
      have h₂ := log_increment hx h₀ hm (show n ≤ 2 * n + 1 by omega)
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      linarith

/-- All four traces come from powers of a common positive spectrum. -/
structure ThermalSpectrum (N : ℕ) (ZL ZT B : ℝ) where
  values : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ values i
  head_pos : 0 < values 0
  one : ℝ
  two : ℝ
  trace₁ : HasSum (fun i => values i ^ 1) one
  trace₂ : HasSum (fun i => values i ^ 2) two
  traceL : HasSum (fun i => values i ^ N) ZL
  traceT : HasSum (fun i => values i ^ (2 * N)) ZT
  reference : 2 * Real.log one - Real.log two ≤ B

private theorem tendsto_log_powerSum (hx : ∀ i, 0 ≤ x i) (h₀ : 0 < x 0)
    {p : ℕ} {v : ℝ} (h : HasSum (fun i => x i ^ p) v) :
    Tendsto (fun m => Real.log (powerSum x m p)) atTop (𝓝 (Real.log v)) := by
  have hv := (pow_pos h₀ p).trans_le (le_hasSum h 0 (fun j _ => pow_nonneg (hx j) p))
  exact h.tendsto_sum_nat.log hv.ne'

theorem ThermalSpectrum.bound {N : ℕ} {ZL ZT B : ℝ} (hN : 0 < N)
    (P : ThermalSpectrum N ZL ZT B) : 2 * Real.log ZL - Real.log ZT ∈ Set.Icc 0 B := by
  have hL := ((tendsto_log_powerSum P.nonneg P.head_pos P.traceL).const_mul 2).sub
    (tendsto_log_powerSum P.nonneg P.head_pos P.traceT)
  have h₁ := ((tendsto_log_powerSum P.nonneg P.head_pos P.trace₁).const_mul 2).sub
    (tendsto_log_powerSum P.nonneg P.head_pos P.trace₂)
  have h := (eventually_gt_atTop (0 : ℕ)).mono fun _ hm =>
    finite_thermal P.nonneg P.head_pos hm hN
  exact ⟨ge_of_tendsto hL (h.mono fun _ hi => hi.1),
    (le_of_tendsto_of_tendsto hL h₁ (h.mono fun _ hi => hi.2)).trans P.reference⟩

theorem Traces.thermal_of_spectra {D : Traces} {N : ℕ} {B : ℝ} (hN : 0 < N)
    (h : ∀ a ∈ Set.Icc (1 : ℝ) 5, ThermalSpectrum N (D.short a) (D.full a) B) :
    D.ThermalBound B := fun a ha => (h a ha).bound hN

end Ordered.Pressure
