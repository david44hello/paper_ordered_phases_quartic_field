-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairRows

/-! Interpolation of the averaged heat increments, with the explicit
orders 2, 128, 254 used in the manuscript. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
variable {I : Type} [Fintype I] {g : Model I} {a u P D V : ℝ}
  {H T A : I → I → ℝ}

def avg (w : I → ℝ) (H : I → I → ℝ) (F : I → I → ℝ) :=
  ∑ i, ∑ j, w i * w j * H i j * F i j

def jump (g : Model I) (T : I → I → ℝ) (p : ℕ) (i j : I) :=
  ∫ x, smear g.w (fun k => T i k - T j k) x ^ p ∂g.law

def spread (g : Model I) (T H : I → I → ℝ) (p : ℕ) := avg g.w H (jump g T p)

theorem interpolate {x : I → ℝ} (g : Model I) (a : ℝ) (hu : 0 < u) :
    2 * a^31 * Real.sqrt u * (∫ φ, smear g.w x φ ^ 128 ∂g.law) ≤
      a^62 * (∫ φ, smear g.w x φ ^ 2 ∂g.law) +
        u * (∫ φ, smear g.w x φ ^ 254 ∂g.law) := by
  have h (y : ℝ) : 2*a^31*Real.sqrt u * y^128 ≤ a^62 * y^2 + u*y^254 := by
    linear_combination sq_nonneg (a^31*y - Real.sqrt u * y^127) +
      y^254 * Real.sq_sqrt hu.le
  have hi := power_integrable g x
  have he := integral_mono ((hi 128).const_mul (2*a^31*Real.sqrt u))
    (((hi 2).const_mul (a^62)).add ((hi 254).const_mul u)) (fun φ => h (smear g.w x φ))
  simp only [Pi.add_apply,integral_add ((hi 2).const_mul _) ((hi 254).const_mul _),
    integral_const_mul] at he
  exact he

theorem spread_interpolate (g : Model I) (T : I → I → ℝ) (a : ℝ) (hu : 0 < u)
    (hp : ∀ i j, 0 ≤ H i j) :
    2*a^31*Real.sqrt u * spread g T H 128 ≤
      a^62 * spread g T H 2 + u * spread g T H 254 := by
  simp only [spread,avg,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have := g.volume i
  have := g.volume j
  have := hp i j
  unfold jump
  linear_combination g.w i * g.w j * H i j *
    interpolate (x := fun k => T i k - T j k) g a hu

theorem mass_eq {w : I → ℝ} (hr : ∀ i, row w (H i) = 1) (c : ℝ) :
    avg w H (fun _ _ => c) = (∑ i, w i) * c := by
  unfold avg
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  simp_rw [← mul_assoc (w _) (H i _) c,← Finset.sum_mul]
  have h := hr i
  unfold row at h
  rw [h,one_mul]

def large (P V : ℝ) := V * (Moments.constant 126 * (4*P)^127)

theorem large_bound (ha : 1 ≤ a) (hP : 0 ≤ P) (ht : Rows g T A (P * Real.sqrt a))
    (hv : ∑ i, g.w i ≤ V) (hp : ∀ i j, 0 ≤ H i j) (hr : ∀ i, row g.w (H i) = 1) :
    spread g T H 254 ≤ large P V * (a^63 * Real.sqrt a) := by
  let c := Moments.constant 126 * (4*(P * Real.sqrt a))^127
  have hc : 0 ≤ c := by unfold c; have := Moments.constant_pos 126; positivity
  have h : spread g T H 254 ≤ avg g.w H (fun _ _ => c) := by
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ht.diff i j 126)
        (mul_nonneg (mul_nonneg (g.volume i).le (g.volume j).le) (hp i j))
  rw [mass_eq hr] at h
  refine (h.trans (mul_le_mul_of_nonneg_right hv hc)).trans_eq ?_
  have he : Real.sqrt a ^ 127 = a^63 * Real.sqrt a := by
    rw [show 127 = 2 * 63 + 1 by rfl,pow_succ,pow_mul,Real.sq_sqrt (by linarith : 0 ≤ a)]
  unfold c large
  rw [← mul_assoc 4 P,mul_pow,he]
  ring

def inc (P D V : ℝ) := (D + large P V) / 2

theorem spread_bound (ha : 1 ≤ a) (hu : 0 < u) (hP : 0 ≤ P)
    (ht : Rows g T A (P * Real.sqrt a))
    (hv : ∑ i, g.w i ≤ V) (hp : ∀ i j, 0 ≤ H i j) (hr : ∀ i, row g.w (H i) = 1)
    (hsecond : spread g T H 2 ≤ D * Real.sqrt a * (a*u)) :
    spread g T H 128 ≤ inc P D V * a^32 * Real.sqrt a * Real.sqrt u := by
  have ha0 : 0 < a := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a^31*Real.sqrt u)
  refine (spread_interpolate g T a hu hp).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hsecond (by positivity))
    (mul_le_mul_of_nonneg_left (large_bound ha hP ht hv hp hr) hu.le)).trans_eq ?_)
  unfold inc
  linear_combination -(D + large P V) * a^63 * Real.sqrt a * Real.sq_sqrt hu.le

theorem base_bound (ha : 1 ≤ a) (hP : 0 ≤ P) (ht : Rows g T A (P * Real.sqrt a))
    (hv : ∑ i, g.w i ≤ V) :
    (∑ i, g.w i * (∫ x, smear g.w (T i) x ^ 128 ∂g.law)) ≤
      V * (Moments.constant 63 * P^64) * a^32 := by
  have hc := Moments.constant_pos 63
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (ht.test i 63) (g.volume i).le).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_
  have he : Real.sqrt a ^ 64 = a^32 := by
    rw [show 64 = 2 * 32 by rfl,pow_mul,Real.sq_sqrt (by linarith : 0 ≤ a)]
  rw [show 63 + 1 = 64 by rfl,mul_pow,he]; ring

end Block
end Ordered.TruePair
end
