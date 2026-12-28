-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBoundRows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Section 22. Angular L² and L⁶ bounds for cosine sums on one slice,
with coefficients of size (1+|k|)⁻¹, uniformly in the longitude cutoff.
The shells between the powers of sixteen are bounded in the supremum
and decay in L². -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace Ordered.RingLoop
open Longitude

theorem low_mono : Monotone low := by
  intro l r hl k hk
  rw [mem_low] at hk ⊢
  exact hk.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 16) hl)

theorem shell_width {k : ℤ} {l : ℕ} (hk : k ∈ low (l+1) \ low l) :
    1 / Cube.width k ≤ 1 / (16:ℝ)^l := by
  have hk' := (mem_sdiff.mp hk).2
  rw [mem_low, not_le] at hk'
  have h₁ : (16:ℝ)^l < |(k:ℝ)| := by exact_mod_cast hk'
  exact one_div_le_one_div_of_le (by positivity) (by unfold Cube.width; linarith)

theorem shell_sum (l : ℕ) : (∑ k ∈ low (l+1) \ low l, 1 / Cube.width k) ≤ 33 := by
  apply (sum_le_sum (fun k hk => shell_width hk)).trans
  rw [sum_const, nsmul_eq_mul]
  have hc := card_le_card (sdiff_subset (s := low (l+1)) (t := low l))
  rw [low, card_basic] at hc
  have hc' : ((low (l+1) \ low l).card : ℝ) ≤ 2 * (16:ℝ) ^ (l+1) + 1 := by
    exact_mod_cast hc
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  rw [pow_succ] at hc'
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := l)]

/-! ### Square integrals of trigonometric sums -/

theorem cos_period (m : ℤ) (hm : m ≠ 0) : (∫ θ in (0:ℝ)..2*π, cos (m*θ)) = 0 := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h, integral_cos, mul_zero,
    sin_zero, show (m:ℝ)*(2*π) = ((2*m : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
  simp

theorem square_sum (s : Finset ℤ) (a : ℤ → ℝ) :
    (∫ θ in (0:ℝ)..2*π, (∑ k ∈ s, a k * cos (k*θ))^2) ≤ 2*π * ∑ k ∈ s, a k^2 := by
  have hp (θ : ℝ) : (∑ k ∈ s, a k * cos (k*θ))^2 ≤
      ∑ k ∈ s, ∑ j ∈ s, a k * a j * cos (((k-j:ℤ):ℝ)*θ) := by
    have he : ∑ k ∈ s, ∑ j ∈ s, a k * a j * cos (((k-j:ℤ):ℝ)*θ) =
        (∑ k ∈ s, a k * cos (k*θ))^2 + (∑ k ∈ s, a k * sin (k*θ))^2 := by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      rw [sub_mul, cos_sub]
      ring
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 : IntervalIntegrable (fun θ => (∑ k ∈ s, a k * cos (k*θ))^2) volume 0 (2*π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 (k j : ℤ) : IntervalIntegrable (fun θ => a k * a j * cos (((k-j:ℤ):ℝ)*θ))
      volume 0 (2*π) := Continuous.intervalIntegrable (by fun_prop) _ _
  have h3 (k : ℤ) : IntervalIntegrable (fun θ => ∑ j ∈ s, a k * a j * cos (((k-j:ℤ):ℝ)*θ))
      volume 0 (2*π) := Continuous.intervalIntegrable (by fun_prop) _ _
  refine (intervalIntegral.integral_mono (by positivity) h1
    (Continuous.intervalIntegrable (by fun_prop) _ _) hp).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_finsetSum (fun k _ => h3 k), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => h2 k j), sum_eq_single_of_mem k hk]
  · simp
    ring
  · intro j _ hj
    rw [intervalIntegral.integral_const_mul, cos_period _ (sub_ne_zero.mpr hj.symm), mul_zero]

/-! ### Shells -/

def cosine (a : ℤ → ℝ) (l : ℕ) (θ : ℝ) : ℝ := ∑ k ∈ low l, a k * cos (k*θ)

variable {a c : ℤ → ℝ} {A : ℝ}

theorem cosine_continuous (a : ℤ → ℝ) (l : ℕ) : Continuous (cosine a l) := by
  unfold cosine
  fun_prop

theorem cosine_periodic (a : ℤ → ℝ) (l : ℕ) : Function.Periodic (cosine a l) (2*π) := by
  intro θ
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, cos_add_int_mul_two_pi]

theorem cosine_step (a : ℤ → ℝ) (l : ℕ) (θ : ℝ) :
    cosine a (l+1) θ - cosine a l θ = ∑ k ∈ low (l+1) \ low l, a k * cos (k*θ) :=
  (sum_sdiff_eq_sub (low_mono (Nat.le_succ l))).symm

/-- The two coefficient sets differ by their L² distance. -/
theorem cosine_distance (a c : ℤ → ℝ) (l : ℕ) :
    (∫ θ in (0:ℝ)..2*π, (cosine a l θ - cosine c l θ)^2) ≤
      2*π * ∑ k ∈ low l, (a k - c k)^2 := by
  have h := square_sum (low l) (fun k => a k - c k)
  simp only [sub_mul, sum_sub_distrib] at h
  exact h

def Small (A : ℝ) (a : ℤ → ℝ) : Prop := ∀ k, |a k| ≤ A / Cube.width k

namespace Small
variable (h : Small A a)
include h

theorem nonneg : 0 ≤ A := by
  have h0 := (abs_nonneg _).trans (h 0)
  simpa [Cube.width] using h0

theorem base (θ : ℝ) : |cosine a 0 θ| ≤ 33 * A := by
  have hA := h.nonneg
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => A) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ((h k).trans ?_)
    exact div_le_self hA (by unfold Cube.width; linarith [abs_nonneg (k:ℝ)])
  · rw [sum_const, low, card_basic, nsmul_eq_mul]
    norm_num
    linarith

theorem step (l : ℕ) (θ : ℝ) : |cosine a (l+1) θ - cosine a l θ| ≤ 33 * A := by
  rw [cosine_step]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun k => A * (1 / Cube.width k)) fun k _ => ?_).trans ?_)
  · rw [abs_mul, mul_one_div]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (h k)
  · rw [← mul_sum, mul_comm 33]
    exact mul_le_mul_of_nonneg_left (shell_sum l) h.nonneg

theorem step_square (l : ℕ) :
    (∫ θ in (0:ℝ)..2*π, (cosine a (l+1) θ - cosine a l θ)^2) ≤ 2*π*(33*A)^2 / 16^l := by
  simp_rw [cosine_step]
  refine (square_sum _ a).trans ?_
  have hA := h.nonneg
  have hs : ∑ k ∈ low (l+1) \ low l, a k^2 ≤ A^2 * 33 / 16^l := by
    refine (sum_le_sum (g := fun k => A^2 * (1/(16:ℝ)^l) * (1 / Cube.width k))
      fun k hk => ?_).trans ?_
    · have hw := Cube.width_pos k
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (h k) 2
      rw [sq_abs] at h1
      refine h1.trans ?_
      rw [div_pow, div_eq_mul_one_div, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
      rw [show 1 / Cube.width k^2 = 1/Cube.width k * (1/Cube.width k) by field_simp]
      exact mul_le_mul_of_nonneg_right (shell_width hk) (by positivity)
    · rw [← mul_sum, show A^2*33/(16:ℝ)^l = A^2*(1/(16:ℝ)^l)*33 by ring]
      exact mul_le_mul_of_nonneg_left (shell_sum l) (by positivity)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hp := pi_pos
  nlinarith [mul_nonneg hp.le (sq_nonneg A)]

theorem step_power {p : ℕ} (hp : 2 ≤ p) (l : ℕ) :
    (∫ θ in (0:ℝ)..2*π, |cosine a (l+1) θ - cosine a l θ|^p) ≤ 2*π*(33*A)^p / 16^l := by
  have hA := h.nonneg
  have hc : Continuous (fun θ => cosine a (l+1) θ - cosine a l θ) :=
    (cosine_continuous a _).sub (cosine_continuous a _)
  have hb (θ : ℝ) : |cosine a (l+1) θ - cosine a l θ|^p ≤
      (33*A)^(p-2) * (cosine a (l+1) θ - cosine a l θ)^2 := by
    rw [← sq_abs (cosine a (l+1) θ - cosine a l θ)]
    nth_rw 1 [show p = (p-2)+2 by omega]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (h.step l θ) _) (by positivity)
  refine (intervalIntegral.integral_mono (by positivity)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) hb).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.step_square l) (by positivity)).trans (le_of_eq ?_)
  have hq : (33*A)^p = (33*A)^(p-2) * (33*A)^2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hq]
  ring

end Small

theorem split_power {p : ℕ} (hp : p = 2 ∨ p = 6) (x y : ℝ) :
    |x+y|^p ≤ 4^p * |x|^p + 8 * |y|^p := by
  have h := abs_add_le x y
  rcases le_total |y| (3*|x|) with hy|hy
  · refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (show |x+y| ≤ 4 * |x| by linarith) p) ?_
    rw [mul_pow]
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans (pow_le_pow_left₀ (abs_nonneg _)
      (show |x+y| ≤ (4/3) * |y| by linarith) p) ?_
    rw [mul_pow]
    have hc : (4/3:ℝ)^p ≤ 8 := by rcases hp with rfl | rfl <;> norm_num
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))

/-- Constant for the integral over one period of the p-th power. -/
def shellSize (A : ℝ) (p : ℕ) := 2 * 4^p * (2*π*(33*A)^p)
def fullSize (A : ℝ) (p : ℕ) := 4^p * (2*π*(33*A)^p) + 8 * shellSize A p

namespace Small
variable (h : Small A a)
include h

theorem tail {p : ℕ} (hp : p = 2 ∨ p = 6) {n m : ℕ} (hn : n ≤ m) :
    (∫ θ in (0:ℝ)..2*π, |cosine a m θ - cosine a n θ|^p) ≤ shellSize A p / 16^n := by
  have hA := h.nonneg
  have hp' : 2 ≤ p := by omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction l generalizing n with
  | zero =>
    simp only [Nat.add_zero, sub_self, abs_zero, zero_pow (by omega : p ≠ 0),
      intervalIntegral.integral_zero]
    unfold shellSize
    positivity
  | succ l ih =>
    rw [show n + (l+1) = n+1+l by omega]
    have hc (i : ℕ) := cosine_continuous a i
    refine (intervalIntegral.integral_mono (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (u := fun θ =>
        4^p * |cosine a (n+1) θ - cosine a n θ|^p +
        8 * |cosine a (n+1+l) θ - cosine a (n+1) θ|^p) (by fun_prop) _ _)
      (fun θ => ?_)).trans ?_
    · have hx := split_power hp (cosine a (n+1) θ - cosine a n θ)
        (cosine a (n+1+l) θ - cosine a (n+1) θ)
      rw [show cosine a (n+1) θ - cosine a n θ + (cosine a (n+1+l) θ - cosine a (n+1) θ) =
        cosine a (n+1+l) θ - cosine a n θ by ring] at hx
      exact hx
    · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left (h.step_power hp' n)
        (by positivity : (0:ℝ) ≤ 4^p))
        (mul_le_mul_of_nonneg_left (ih (n := n+1)) (by norm_num : (0:ℝ) ≤ 8))).trans ?_
      unfold shellSize
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem full {p : ℕ} (hp : p = 2 ∨ p = 6) (n : ℕ) :
    (∫ θ in (0:ℝ)..2*π, |cosine a n θ|^p) ≤ fullSize A p := by
  have hA := h.nonneg
  have hc (i : ℕ) := cosine_continuous a i
  refine (intervalIntegral.integral_mono (by positivity)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (u := fun θ =>
      4^p * (33*A)^p + 8 * |cosine a n θ - cosine a 0 θ|^p) (by fun_prop) _ _)
    (fun θ => ?_)).trans ?_
  · have hx := split_power hp (cosine a 0 θ) (cosine a n θ - cosine a 0 θ)
    rw [add_sub_cancel] at hx
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (h.base θ) _) (by positivity)) le_rfl)
  · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    have hh := h.tail hp (Nat.zero_le n)
    rw [pow_zero, div_one] at hh
    unfold fullSize
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [smul_eq_mul]
    ring

end Small

/-- Every angular row over a half circle is bounded by one period. -/
theorem half_row_period {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2*π))
    (h : ∀ x, 0 ≤ f x) (θ : ℝ) :
    (∫ φ in (0:ℝ)..π, f (θ-φ)) ≤ ∫ x in (0:ℝ)..2*π, f x := by
  have hs : (∫ φ in (0:ℝ)..2*π, f (θ-φ)) = ∫ x in (0:ℝ)..2*π, f x := by
    rw [intervalIntegral.integral_comp_sub_left f θ, sub_zero]
    have e := hp.intervalIntegral_add_eq (θ-2*π) 0
    rwa [sub_add_cancel, zero_add] at e
  rw [← hs]
  have hi (u v : ℝ) : IntervalIntegrable (fun φ => f (θ-φ)) volume u v :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π (2*π))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg
    (by linarith [pi_pos]) fun φ _ => h _)

end Ordered.RingLoop
end
