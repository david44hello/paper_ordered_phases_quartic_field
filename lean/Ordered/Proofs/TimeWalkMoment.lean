-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TimeWalkFlow
public import Ordered.Proofs.TimeWalkDistance

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! ## Displacement estimates for the genuine time walk -/

variable {N : ℕ} [NeZero N] {ε s : ℝ}

theorem square_generator (he : 0 < ε) (x y : ZMod N) :
    generator N ε (fun z => circle ε x z ^ 2) y ≤ 2 := by
  rw [generator_apply, div_le_iff₀ (by positivity)]
  exact circle_second _ _ _

/-- Compare the heat evolution of squared distance with `d²+2s`. -/
theorem flow_square (he : 0 < ε) (hs : 0 ≤ s) (x y : ZMod N) :
    flow ε s (fun z => circle ε x z ^ 2) y ≤ circle ε x y ^ 2 + 2*s := by
  let f := fun z => circle ε x z ^ 2
  let u := fun r i => f i + 2*r - flow ε r f i
  have h₀ (i : ZMod N) : 0 ≤ u 0 i := by simp [u,flow_zero]
  have hd (r : ℝ) (i : ZMod N) :
      ∃ d, HasDerivAt (fun t => u t i) d r ∧ generator N ε (u r) i ≤ d := by
    refine ⟨2 - generator N ε (flow ε r f) i, ?_, ?_⟩
    · simpa [u] using! (((hasDerivAt_id' r).const_mul 2).const_add (f i)).sub
        (flow_evolves ε f r i)
    · have h : generator N ε (u r) i =
          generator N ε f i - generator N ε (flow ε r f) i := by
        simp only [generator_apply, u]
        ring
      rw [h]
      have hp : generator N ε f i ≤ 2 := square_generator he x i
      linarith
  exact sub_nonneg.mp (supersolution h₀ hd hs y)

theorem second_moment (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) (x : ZMod N) :
    (∑ y, ε * heat ε s x y * circle ε x y ^ 2) ≤ 2*s := by
  have h := flow_square he hs x x
  rw [flow_repr hN he, circle_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact h

/-- Cauchy--Schwarz in a probability row. -/
theorem row_mean_sq (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s)
    (x : ZMod N) (f : ZMod N → ℝ) :
    (∑ y, ε * heat ε s x y * f y) ^ 2 ≤ ∑ y, ε * heat ε s x y * f y ^ 2 := by
  let a := ∑ y, ε * heat ε s x y * f y
  have h := sum_le_sum (s := univ) fun y _ =>
    show 2 * a * (ε * heat ε s x y * f y) - a ^ 2 * (ε * heat ε s x y) ≤
      ε * heat ε s x y * f y ^ 2 by
        linarith [mul_nonneg (mul_nonneg he.le (heat_nonneg he hs x y)) (sq_nonneg (f y - a))]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, markov hN he] at h
  unfold a at h
  linarith

theorem first_moment (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) (x : ZMod N) :
    (∑ y, ε * heat ε s x y * circle ε x y) ≤ √(2*s) :=
  le_sqrt_of_sq_le ((row_mean_sq hN he hs x (circle ε x)).trans
    (second_moment hN he hs x))

theorem half_moment (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) (x : ZMod N) :
    (∑ y, ε * heat ε s x y * √(circle ε x y)) ≤ √(√(2*s)) := by
  have h := row_mean_sq hN he hs x (fun y => √(circle ε x y))
  simp_rw [sq_sqrt (circle_nonneg he _ _)] at h
  exact le_sqrt_of_sq_le (h.trans (first_moment hN he hs x))

theorem heat_le_inv (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) (x y : ZMod N) :
    heat ε s x y ≤ ε⁻¹ := by
  rw [← one_div, le_div_iff₀ he, mul_comm]
  exact (single_le_sum (f := fun j => ε * heat ε s x j)
    (fun j _ => mul_nonneg he.le (heat_nonneg he hs x j)) (mem_univ y)).trans_eq
      (markov hN he s x)

/-- Off-diagonal tail from the semigroup split. Keeping the squared
distance on the left also gives a statement at equal sites. -/
theorem split_displacement (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s)
    {B : ℝ} (hb : 0 ≤ B) (hu : ∀ x y : ZMod N, heat ε s x y ≤ B) (x y : ZMod N) :
    heat ε (s+s) x y * circle ε x y ^ 2 ≤ 8 * B * s := by
  let p := heat (N := N) ε s
  have h (z : ZMod N) : ε * p x z * p z y * circle ε x y ^ 2 ≤
      2 * B * (ε * p x z * circle ε x z ^ 2) + 2 * B * (ε * p y z * circle ε y z ^ 2) := by
    have ht := circle_triangle he x z y
    rw [circle_symm ε z y] at ht
    have hsq : circle ε x y ^ 2 ≤ 2 * (circle ε x z ^ 2 + circle ε y z ^ 2) := by
      linarith [pow_le_pow_left₀ (circle_nonneg he x y) ht 2,
        sq_nonneg (circle ε x z - circle ε y z)]
    have hx : 0 ≤ p x z := heat_nonneg he hs _ _
    have hy : 0 ≤ p y z := heat_nonneg he hs _ _
    have hu₁ : p x z ≤ B := hu x z
    have hu₂ : p y z ≤ B := hu y z
    rw [show p z y = p y z from heat_symm hN he _ _ _]
    refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ε * p x z * p y z)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hu₁
      (by positivity : 0 ≤ ε * p y z * circle ε y z ^ 2),
      mul_le_mul_of_nonneg_left hu₂ (by positivity : 0 ≤ ε * p x z * circle ε x z ^ 2)]
  rw [← semigroup hN he, sum_mul]
  apply (sum_le_sum (s := univ) fun z _ => h z).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold p
  linarith [mul_le_mul_of_nonneg_left (second_moment hN he hs x) hb,
    mul_le_mul_of_nonneg_left (second_moment hN he hs y) hb]

end Ordered.TimeWalk
