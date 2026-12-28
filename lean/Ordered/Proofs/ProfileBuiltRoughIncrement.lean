-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow
public import Ordered.Proofs.ProfileBuiltRoughDefect

/-! Localized increments of a random configuration from its covariance. The
covariance is the free one plus a smoothed bounded kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built.RoughPath
open Thermal

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {a v : Fin k → ℝ} {A₀ M A c : ℝ}

/-- (cr:Xi) for a covariance which is free up to a smoothed bounded kernel. -/
theorem increments (h : MarkovHeatSemigroup G.w L T A₀) (hA : A₀ ≤ c) (hc : 1 ≤ c)
    (hw : Weight G L a v M A c) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 < u)
    {E V : Fin k → Fin k → ℝ} (hE : ∀ i j, |E i j| ≤ c) (hV : ∀ i j, V i j = V j i)
    (hp : ∀ i, 0 ≤ V i i)
    (he : ∀ i j, V i j = freeResolvent T 1 i j - freeResolvent T t i j +
      (t-1)^2 * kComp G.w (freeResolvent T t) (kComp G.w E (freeResolvent T t)) i j) :
    M⁻¹ * (∑ i, ∑ j, G.w i * G.w j * v i * T u i j * (V i i + V j j - 2*V i j)) ≤
      70*c * Real.exp (u/8) * √t * min 1 √(u*t) := by
  have ht' := zero_lt_one.trans_le ht
  have hst : 1 ≤ √t := Real.one_le_sqrt.mpr ht
  let m := min 1 √(u*t)
  have hm : 0 ≤ m := le_min zero_le_one (Real.sqrt_nonneg _)
  have hq₁ : (t-1)^2 ≤ t^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hmin : min 1 (t*u) ≤ m := by
    refine le_min (min_le_left _ _) ?_
    rcases le_total 1 (t*u) with hh | hh
    · rw [min_eq_left hh]
      exact Real.one_le_sqrt.mpr (by linarith)
    · rw [min_eq_right hh]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [mul_pos ht' hu]
  have hd (i) : V i i - (∑ j, G.w j * T u i j * V j i) ≤ 23*c*√t*m := by
    obtain ⟨_,hR⟩ := defect_smoothed h ht' hu.le hE i
    have hF := defect_free h ht hu i
    have e₁ : V i i - (∑ j, G.w j * T u i j * V j i) =
        ((freeResolvent T 1 i i - freeResolvent T t i i) -
          ∑ j, G.w j * T u i j * (freeResolvent T 1 j i - freeResolvent T t j i)) +
        (t-1)^2 * (kComp G.w (freeResolvent T t) (kComp G.w E (freeResolvent T t)) i i -
          ∑ j, G.w j * T u i j *
            kComp G.w (freeResolvent T t) (kComp G.w E (freeResolvent T t)) j i) := by
      simp_rw [he,mul_add,Finset.sum_add_distrib,mul_sub,Finset.mul_sum]
      have e₂ (j) : G.w j * T u i j * ((t-1)^2 *
          kComp G.w (freeResolvent T t) (kComp G.w E (freeResolvent T t)) j i) =
          (t-1)^2 * (G.w j * T u i j *
            kComp G.w (freeResolvent T t) (kComp G.w E (freeResolvent T t)) j i) := by ring
      simp_rw [e₂]
      ring
    have hz : 0 ≤ 2*min 1 (t*u)/t * (c/t) := by positivity
    have h₁ : (t-1)^2 * (2*min 1 (t*u)/t * (c/t)) ≤ 2*c*m := by
      refine (mul_le_mul_of_nonneg_right hq₁ hz).trans ?_
      have : t^2 * (2*min 1 (t*u)/t * (c/t)) = 2*c*min 1 (t*u) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hmin (by linarith)
    have h₂ : 2*c*m ≤ 2*c*m*√t := le_mul_of_one_le_right (by positivity) hst
    have h₃ : 21*A₀*√t*m ≤ 21*c*√t*m := by gcongr
    rw [e₁]
    have h₄ := mul_le_mul_of_nonneg_left hR (sq_nonneg (t-1))
    change _ ≤ 21*A₀*√t*m at hF
    linarith
  have hD (i) : V i i ≤ 22*c*√t := by
    have hR := (defect_smoothed h ht' hu.le hE i).1
    have h₁ : (t-1)^2 * kComp G.w (freeResolvent T t) (kComp G.w E (freeResolvent T t)) i i ≤ c := by
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hR) (sq_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right hq₁ (by positivity)).trans_eq ?_
      field_simp
    have h₂ := gap h ht i i
    have h₃ : 21*A₀*√t ≤ 21*c*√t := by gcongr
    have h₄ : c ≤ c*√t := le_mul_of_one_le_right (by linarith) hst
    rw [he]
    linarith
  have hx : Real.exp (u/8) - 1 ≤ Real.exp (u/8) * m := by
    have hpos := Real.exp_pos (u/8)
    rcases le_total 1 (u*t) with hh | hh
    · have : m = 1 := min_eq_left (Real.one_le_sqrt.mpr hh)
      rw [this]
      linarith
    · have h₁ := Real.add_one_le_exp (-(u/8))
      have h₂ : Real.exp (u/8) * Real.exp (-(u/8)) = 1 := by
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      have h₃ : u ≤ m := by
        refine le_min (by nlinarith) (Real.le_sqrt_of_sq_le ?_)
        have : u ≤ 1 := by nlinarith
        nlinarith
      have h₄ : 1 - u/8 ≤ Real.exp (-(u/8)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h₄ hpos.le,mul_le_mul_of_nonneg_left h₃ hpos.le]
  have hg (i) : (∑ j, G.w j * T u i j * v j) - v i ≤ (Real.exp (u/8) * m) * v i := by
    have h₁ := weight_growth h (q := 1/8) (v := v) (fun i => by
      have := hw.slow 1 (by norm_num) i
      simp only [zpow_one] at this
      linarith) hu.le i
    rw [show 1/8*u = u/8 by ring] at h₁
    have := mul_le_mul_of_nonneg_right hx (hw.positive i).1.le
    linarith
  have hwv (i) : 0 ≤ G.w i * v i := mul_nonneg (h.hω i).le (hw.positive i).1.le
  have hB : 2*(23*c*√t*m) + (Real.exp (u/8)*m)*(22*c*√t) ≤ 70*c*Real.exp (u/8)*√t*m := by
    have h₁ : 1 ≤ Real.exp (u/8) := Real.one_le_exp (by linarith)
    have h₂ : 0 ≤ c*√t*m := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h₁ h₂]
  rw [expand h hu.le v hV]
  refine le_trans ?_ hB
  rw [inv_mul_le_iff₀ hw.mass_pos]
  have s₁ : (∑ i, G.w i * v i * (V i i - ∑ j, G.w j * T u i j * V j i)) ≤ M * (23*c*√t*m) := by
    rw [hw.mass,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hwv i)
  have s₂ : (∑ i, G.w i * ((∑ j, G.w j * T u i j * v j) - v i) * V i i) ≤
      M * ((Real.exp (u/8)*m)*(22*c*√t)) := by
    rw [hw.mass,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg i) (h.hω i).le) (hp i)
    have h₂ := mul_le_mul_of_nonneg_left (hD i)
      (mul_nonneg (hwv i) (mul_nonneg (Real.exp_pos (u/8)).le hm))
    refine h₁.trans (le_trans (le_of_eq (by ring)) (h₂.trans_eq (by ring)))
  linarith

end Ordered.Profile.Built.RoughPath
end
