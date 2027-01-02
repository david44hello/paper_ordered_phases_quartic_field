-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRoughShift

/-! The heat increment of the free covariance and of a smoothed bounded kernel,
and the expansion of weighted increments through a covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built.RoughPath
open Thermal

section Kernels
variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {T : ℝ → I → I → ℝ} {A : ℝ}

theorem dirichlet (h : MarkovHeatSemigroup w L T A) {u : ℝ} (hu : 0 ≤ u) (f g : I → ℝ) :
    (∑ i, ∑ j, w i * w j * T u i j * ((f i-f j)*(g i-g j))) =
      2 * wInner w g (fun y => f y - kAct w (T u) f y) := by
  have e₁ (p : I → ℝ) : (∑ i, ∑ j, w i * w j * T u i j * p i) = ∑ i, w i * p i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (w i * p i),← h.markov u hu i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e₂ (p : I → I → ℝ) : (∑ i, ∑ j, w i * w j * T u i j * p j i) =
      ∑ i, ∑ j, w i * w j * T u i j * p i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h.symm u hu i j]; ring
  have e₃ : 2 * wInner w g (fun y => f y - kAct w (T u) f y) =
      2 * (∑ i, w i * (f i * g i)) - 2 * ∑ i, ∑ j, w i * w j * T u i j * (g i * f j) := by
    unfold wInner kAct
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub,Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have e₄ : (∑ i, ∑ j, w i * w j * T u i j * ((f i-f j)*(g i-g j))) =
      ((∑ i, ∑ j, w i * w j * T u i j * (f i*g i)) + ∑ i, ∑ j, w i * w j * T u i j * (f j*g j)) -
        ((∑ i, ∑ j, w i * w j * T u i j * (g i*f j)) + ∑ i, ∑ j, w i * w j * T u i j * (g j*f i)) := by
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e₄,e₂ (fun i _ => f i*g i),e₂ (fun i j => g i*f j),e₁ (fun i => f i*g i),e₃]
  ring

theorem defect_pair (h : MarkovHeatSemigroup w L T A) {u : ℝ} (hu : 0 ≤ u) (f g : I → ℝ) :
    2 * wInner w g (fun y => f y - kAct w (T u) f y) ≤
      wInner w f (fun y => f y - kAct w (T u) f y) + wInner w g (fun y => g y - kAct w (T u) g y) := by
  have h₁ := dirichlet h hu f g
  have h₂ := dirichlet h hu f f
  have h₃ := dirichlet h hu g g
  have hh : 2 * (∑ i, ∑ j, w i * w j * T u i j * ((f i-f j)*(g i-g j))) ≤
      (∑ i, ∑ j, w i * w j * T u i j * ((f i-f j)*(f i-f j))) +
        ∑ i, ∑ j, w i * w j * T u i j * ((g i-g j)*(g i-g j)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hp := mul_nonneg (mul_nonneg (h.hω i).le (h.hω j).le) (h.nonneg u hu i j)
    nlinarith [mul_nonneg hp (sq_nonneg ((f i-f j)-(g i-g j)))]
  linarith

theorem commute (h : MarkovHeatSemigroup w L T A) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (i l : I) :
    (∑ j, w j * T u i j * freeResolvent T t j l) =
      ∑ j, w j * T u l j * freeResolvent T t i j := by
  have he : (∑ j, w j * T u l j * freeResolvent T t i j) =
      ∑ j, w j * T u l j * freeResolvent T t j i :=
    Finset.sum_congr rfl fun j _ => by rw [freeResolvent_symm h t i j]
  rw [he,shifted h ht hu,shifted h ht hu]
  congr 1
  unfold tailResolvent
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by
    rw [h.symm s (hu.trans (le_of_lt hs)) i l]

theorem defect_free (h : MarkovHeatSemigroup w L T A) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 < u) (i : I) :
    (freeResolvent T 1 i i - freeResolvent T t i i) -
      (∑ j, w j * T u i j * (freeResolvent T 1 j i - freeResolvent T t j i)) ≤
        21*A*√t*min 1 √(u*t) := by
  have hA := h.hA₀
  have ht' := zero_lt_one.trans_le ht
  by_cases hs : 1 ≤ u*t
  · rw [min_eq_left (Real.one_le_sqrt.mpr hs),mul_one]
    have hp : 0 ≤ ∑ j, w j * T u i j * (freeResolvent T 1 j i - freeResolvent T t j i) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (h.hω j).le (h.nonneg u hu.le i j)) (by
        rw [resolvent h one_pos ht']
        exact mul_nonneg (by linarith) (comp_nonneg h _ _ _ _))
    linarith [gap h ht i i]
  · have hs' := (not_le.mp hs).le
    rw [min_eq_right (Real.sqrt_le_one.mpr hs')]
    have hu₁ : u ≤ 1 := by nlinarith
    let f := freeResolvent T 1 i
    let g := freeResolvent T t i
    have he : (freeResolvent T 1 i i - freeResolvent T t i i) -
        (∑ j, w j * T u i j * (freeResolvent T 1 j i - freeResolvent T t j i)) =
        (t-1) * wInner w g (fun y => f y - kAct w (T u) f y) := by
      have e₁ : (∑ j, w j * T u i j * (freeResolvent T 1 j i - freeResolvent T t j i)) =
          (t-1) * ∑ l, w l * g l * kAct w (T u) f l := by
        have hk (l) : kAct w (T u) f l = ∑ j, w j * T u i j * freeResolvent T 1 j l :=
          (commute h one_pos hu.le i l).symm
        simp_rw [hk,resolvent h one_pos ht',kComp,Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        change _ = (t-1) * (w l * freeResolvent T t i l * _)
        rw [freeResolvent_symm h t l i]
        ring
      have e₂ : kComp w (freeResolvent T 1) (freeResolvent T t) i i = ∑ l, w l * g l * f l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        change _ = w l * freeResolvent T t i l * freeResolvent T 1 i l
        rw [freeResolvent_symm h t l i]
        ring
      rw [e₁,resolvent h one_pos ht',e₂,← mul_sub,← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have h₁ := (freeResolvent_row_L2_and_increment h (le_refl (1:ℝ)) i).2 u hu
    have h₂ := (freeResolvent_row_L2_and_increment h ht i).2 u hu
    have h₃ := defect_pair h hu.le f g
    have hq : 0 ≤ √u := Real.sqrt_nonneg _
    have hr : u ≤ √u := by
      have := Real.mul_self_sqrt hu.le
      have : √u ≤ 1 := Real.sqrt_le_one.mpr hu₁
      nlinarith
    have hd : u/t ≤ u := div_le_self hu.le ht
    rw [div_one] at h₁
    have h₄ : wInner w g (fun y => f y - kAct w (T u) f y) ≤ 5*A*√u := by
      have e₁ := mul_le_mul_of_nonneg_left (by linarith : u + 4*√u ≤ 5*√u) hA.le
      have e₂ := mul_le_mul_of_nonneg_left (by linarith : u/t + 4*√u ≤ 5*√u) hA.le
      linarith
    rw [he]
    have h₅ : √t * √(u*t) = t*√u := by
      rw [Real.sqrt_mul hu.le,mul_comm (√u),← mul_assoc,Real.mul_self_sqrt ht'.le]
    have h₆ : 0 ≤ A*√u := by positivity
    refine (mul_le_mul_of_nonneg_left h₄ (by linarith)).trans ?_
    rw [mul_assoc (21*A),h₅]
    nlinarith

theorem defect_smoothed (h : MarkovHeatSemigroup w L T A) {t u c : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    {E : I → I → ℝ} (hE : ∀ i j, |E i j| ≤ c) (i : I) :
    let R := kComp w (freeResolvent T t) (kComp w E (freeResolvent T t))
    |R i i| ≤ c/t/t ∧ R i i - (∑ j, w j * T u i j * R j i) ≤ 2*min 1 (t*u)/t * (c/t) := by
  intro R
  let S := fun l => kComp w E (freeResolvent T t) l i
  have hS (l) : |S l| ≤ c/t := by
    have he : S l = ∑ m, w m * freeResolvent T t i m * E l m :=
      Finset.sum_congr rfl fun m _ => by rw [freeResolvent_symm h t m i]; ring
    rw [he]
    exact row_abs h ht (fun m => hE l m) i
  have hc : 0 ≤ c/t := (abs_nonneg _).trans (hS i)
  refine ⟨row_abs h ht hS i,?_⟩
  have he : R i i - (∑ j, w j * T u i j * R j i) =
      ∑ l, w l * (freeResolvent T t i l - ∑ j, w j * T u i j * freeResolvent T t j l) * S l := by
    have e₁ : (∑ j, w j * T u i j * R j i) =
        ∑ l, w l * (∑ j, w j * T u i j * freeResolvent T t j l) * S l := by
      have hR (j) : R j i = ∑ l, w l * freeResolvent T t j l * S l := rfl
      simp_rw [hR,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e₁]
    unfold R
    rw [kComp,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [he]
  refine (Finset.sum_le_sum fun l _ => ?_).trans
    ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (defect_mass h ht hu i) hc))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (h.hω l)]
  exact mul_le_mul_of_nonneg_left (hS l) (mul_nonneg (h.hω l).le (abs_nonneg _))

/-- Expansion of the weighted increments through the covariance. -/
theorem expand (h : MarkovHeatSemigroup w L T A) {u : ℝ} (hu : 0 ≤ u) (v : I → ℝ)
    {V : I → I → ℝ} (hV : ∀ i j, V i j = V j i) :
    (∑ i, ∑ j, w i * w j * v i * T u i j * (V i i + V j j - 2*V i j)) =
      2 * (∑ i, w i * v i * (V i i - ∑ j, w j * T u i j * V j i)) +
        ∑ i, w i * ((∑ j, w j * T u i j * v j) - v i) * V i i := by
  have e₁ : (∑ i, ∑ j, w i * w j * v i * T u i j * V i i) = ∑ i, w i * v i * V i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (w i * v i * V i i),← h.markov u hu i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e₂ : (∑ i, ∑ j, w i * w j * v i * T u i j * V j j) =
      ∑ i, w i * (∑ j, w j * T u i j * v j) * V i i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [h.symm u hu i j]; ring
  have e₃ : (∑ i, ∑ j, w i * w j * v i * T u i j * V i j) =
      ∑ i, w i * v i * ∑ j, w j * T u i j * V j i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hV i j]; ring
  have e₄ : (∑ i, ∑ j, w i * w j * v i * T u i j * (V i i + V j j - 2*V i j)) =
      (∑ i, ∑ j, w i * w j * v i * T u i j * V i i) + (∑ i, ∑ j, w i * w j * v i * T u i j * V j j) -
        2 * ∑ i, ∑ j, w i * w j * v i * T u i j * V i j := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e₄,e₁,e₂,e₃]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  ring

end Kernels

end Ordered.Profile.Built.RoughPath
end
