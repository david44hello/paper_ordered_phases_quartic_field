-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBoundTime
public import Ordered.Proofs.LongitudeTail

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## L² and L⁶ estimates from a geometric decomposition

For both even powers, split the first shell from the rest with a loss
of at most eight on the rest. The time average decays by a factor of
sixteen, so the resulting geometric series converges.
-/

open MeasureTheory

namespace Row

private theorem split_pow {p : ℕ} (hp : p = 2 ∨ p = 6) (x y : ℝ) :
    (x+y)^p ≤ 4^p * x^p + 8 * y^p := by
  have he : Even p := by rcases hp with rfl | rfl <;> decide
  rw [← he.pow_abs (x+y), ← he.pow_abs x, ← he.pow_abs y]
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

variable {T : Type} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]
  {τ : T → ℝ} {P A d : ℝ} {K : ℕ → T → T → ℝ}

structure Shells (τ : T → ℝ) (P A d : ℝ) (K : ℕ → T → T → ℝ) : Prop where
  amplitude : 0 ≤ A
  decay : 0 < d
  meas : ∀ n t, Measurable (K n t)
  base : ∀ t u, |K 0 t u| ≤ A
  step : ∀ n t u, |K (n+1) t u - K n t u| ≤ A * exp (-(d * 16^n * lag P (τ t) (τ u)))

def shellCost (A P d : ℝ) (p : ℕ) := 2 * 4^p * A^p * (6 / (P*d))
def fullCost (A P d : ℝ) (p : ℕ) := 4^p * A^p + 8 * shellCost A P d p
def rowConstant (A P d : ℝ) := fullCost A P d 2 + fullCost A P d 6 + shellCost A P d 2

namespace Shells

omit [IsProbabilityMeasure ν] in
theorem crude (h : Shells τ P A d K) (ht : Time ν τ P) (n : ℕ) (t u : T) :
    |K n t u| ≤ (n+1:ℝ)*A := by
  induction n with
  | zero => simpa using h.base t u
  | succ n ih =>
    have hd := h.decay
    have hl := lag_nonneg (ht.range t) (ht.range u)
    have hu := (h.step n t u).trans
      (mul_le_of_le_one_right h.amplitude (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    push_cast
    exact (abs_le.mpr (by
      rw [abs_le] at hu ih
      constructor <;> linarith))

theorem integrable (h : Shells τ P A d K) (ht : Time ν τ P) (p m n : ℕ) (t : T) :
    Integrable (fun u => (K m t u - K n t u)^p) ν := by
  refine Integrable.of_bound (((h.meas m t).sub (h.meas n t)).pow_const p).aestronglyMeasurable
    (((m+1:ℝ)*A + (n+1:ℝ)*A)^p) (Eventually.of_forall fun u => ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (h.crude ht _ _ _) (h.crude ht _ _ _))) _

theorem full_integrable (h : Shells τ P A d K) (ht : Time ν τ P) (p n : ℕ) (t : T) :
    Integrable (fun u => K n t u ^ p) ν := by
  refine Integrable.of_bound ((h.meas n t).pow_const p).aestronglyMeasurable
    (((n+1:ℝ)*A)^p) (Eventually.of_forall fun u => ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.crude ht _ _ _) _

theorem step_integral (h : Shells τ P A d K) (ht : Time ν τ P)
    {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (t : T) :
    (∫ u, (K (n+1) t u - K n t u)^p ∂ν) ≤ A^p * (6 / (P * (d * 16^n))) := by
  have ha := h.amplitude
  have hd := h.decay
  have hd' : 0 < d * 16^n := by positivity
  have hi := lag_integrable (ν := ν) ht.meas ht.range t hd'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.decay _ hd' t) (pow_nonneg ha p))
  rw [← integral_const_mul]
  refine integral_mono (h.integrable ht _ _ _ t) (hi.const_mul _) (fun u => ?_)
  apply (le_abs_self _).trans
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h.step n t u) p).trans ?_
  rw [mul_pow]
  have hl := lag_nonneg (ht.range t) (ht.range u)
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (by omega)) (pow_nonneg ha _)

theorem tail (h : Shells τ P A d K) (ht : Time ν τ P)
    {p : ℕ} (hp : p = 2 ∨ p = 6) {n m : ℕ} (hn : n ≤ m) (t : T) :
    (∫ u, (K m t u - K n t u)^p ∂ν) ≤ shellCost A P d p / 16^n := by
  have hP := ht.pos
  have hd := h.decay
  have ha := h.amplitude
  have hp' : 1 ≤ p := by omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction l generalizing n with
  | zero =>
    simp only [Nat.add_zero, sub_self, zero_pow (by omega : p ≠ 0), integral_zero]
    unfold shellCost
    positivity
  | succ l ih =>
    rw [show n + (l+1) = n+1+l by omega]
    have h₁ := (h.integrable ht p (n+1) n t).const_mul ((4:ℝ)^p)
    have h₂ := (h.integrable ht p (n+1+l) (n+1) t).const_mul (8:ℝ)
    refine (integral_mono (h.integrable ht _ _ _ t) (h₁.add h₂) (fun u => ?_)).trans ?_
    · have hx := split_pow hp (K (n+1) t u - K n t u) (K (n+1+l) t u - K (n+1) t u)
      rw [show K (n+1) t u - K n t u + (K (n+1+l) t u - K (n+1) t u) =
        K (n+1+l) t u - K n t u by ring] at hx
      exact hx
    · rw [integral_add' h₁ h₂, integral_const_mul, integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left (h.step_integral ht hp' n t)
        (by positivity : (0:ℝ) ≤ 4^p))
        (mul_le_mul_of_nonneg_left (ih (n := n+1)) (by norm_num : (0:ℝ) ≤ 8))).trans ?_
      unfold shellCost
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem full (h : Shells τ P A d K) (ht : Time ν τ P)
    {p : ℕ} (hp : p = 2 ∨ p = 6) (n : ℕ) (t : T) :
    (∫ u, K n t u ^ p ∂ν) ≤ fullCost A P d p := by
  have h₁ := integrable_const (μ := ν) ((4:ℝ)^p * A^p)
  have h₂ := (h.integrable ht p n 0 t).const_mul (8:ℝ)
  refine (integral_mono (h.full_integrable ht _ _ _) (h₁.add h₂) (fun u => ?_)).trans ?_
  · have hx := split_pow hp (K 0 t u) (K n t u - K 0 t u)
    rw [add_sub_cancel] at hx
    have hle : K 0 t u ^ p ≤ A^p := by
      apply (le_abs_self _).trans
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.base t u) _
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hle (by positivity)) le_rfl)
  · rw [integral_add' h₁ h₂, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hh := h.tail ht hp (Nat.zero_le n) t
    rw [pow_zero, div_one] at hh
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem rows {X : Interaction} {F : ℕ → GaussianSites T X}
    (h : Shells τ P A d (fun n => (F n).selfCov)) (ht : Time ν τ P)
    {n m : ℕ} (hn : n ≤ m) :
    (F m).Rows (F n) ν ((1/2:ℝ)^n) (1 + 3 * rowConstant A P d) := by
  have hP := ht.pos
  have hd := h.decay
  have ha := h.amplitude
  have hall (k : ℕ) (t : T) : Integrable (fun u => (F k).selfCov t u ^ 2) ν ∧
      Integrable (fun u => (F k).selfCov t u ^ 6) ν ∧
      (∫ u, (F k).selfCov t u ^ 2 + (F k).selfCov t u ^ 6 ∂ν) ≤ rowConstant A P d := by
    have h₂ := h.full_integrable ht 2 k t
    have h₆ := h.full_integrable ht 6 k t
    refine ⟨h₂,h₆,?_⟩
    rw [integral_add h₂ h₆]
    exact (add_le_add (h.full ht (Or.inl rfl) k t)
      (h.full ht (Or.inr rfl) k t)).trans (le_add_of_nonneg_right
        (by unfold shellCost; positivity))
  refine GaussianSites.Rows.of_L2_L6 _ _ _ (by positivity) (hall m) (hall n)
    (fun t => ⟨h.integrable ht 2 m n t,?_⟩)
  refine (h.tail ht (Or.inl rfl) hn t).trans ?_
  have he : ((1/2:ℝ)^n)^4 = 1/16^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num [div_pow]
  rw [he, mul_one_div]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (by unfold fullCost shellCost; positivity)) (by positivity)

end Shells
end Row

end Ordered.Longitude
