-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolySingular

/-! The singular cube against increments of a random field, with and without the ratio of the weights at the two vertices. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

/-- One splitting: the ratio is paired with a uniform moment, one factor of the increment is kept. -/
theorem split_product {r y τ m : ℝ} (hy : 0 ≤ y) (hτ : 0 < τ) (hm : 0 < m) (q : ℕ) (hq : 2 ≤ q) :
    (r*y)^q ≤ (Real.sqrt m*τ^2/τ^q * (r^(2*q) * y^(2*q-2)) + τ^q/(Real.sqrt m*τ^2) * y^2)/2 := by
  obtain ⟨n,rfl⟩ : ∃ n, q = n+1 := ⟨q-1,by omega⟩
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  set a := Real.sqrt m*τ^2/τ^(n+1) with ha
  have ha₀ : 0 < a := by positivity
  have hb : τ^(n+1)/(Real.sqrt m*τ^2) = a⁻¹ := by rw [ha,inv_div]
  have e : 2*(n+1)-2 = 2*n := by omega
  rw [hb,e]
  have h := sq_nonneg (Real.sqrt a * (r^(n+1)*y^n) - (Real.sqrt a)⁻¹*y)
  have h₁ : Real.sqrt a^2 = a := Real.sq_sqrt ha₀.le
  have h₂ : ((Real.sqrt a)⁻¹)^2 = a⁻¹ := by rw [inv_pow,h₁]
  have h₃ : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr ha₀).ne'
  have e₁ : (Real.sqrt a * (r^(n+1)*y^n) - (Real.sqrt a)⁻¹*y)^2 =
      Real.sqrt a^2*(r^(2*(n+1))*y^(2*n)) - 2*(Real.sqrt a * (Real.sqrt a)⁻¹)*(r*y)^(n+1) +
        ((Real.sqrt a)⁻¹)^2*y^2 := by ring
  rw [e₁,h₁,h₂,h₃] at h
  linarith

theorem ratio_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : (1+r)^n ≤ 2^n*(1+r^n) := by
  refine (add_pow_le zero_le_one hr n).trans ?_
  rw [one_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le n 1)) (by positivity)

section
variable {k : ℕ} {w v : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {c t M : ℝ}

theorem mean_one (hM : M = ∑ i, w i * v i) (hM₀ : 0 < M) : ∑ i, w i * v i / M = 1 := by
  rw [← Finset.sum_div,← hM,div_self hM₀.ne']

/-- The averaged ratio of the weights. -/
theorem ratio_mean (h : MarkovHeatSemigroup w L T c) (hv : ∀ i, 0 < v i)
    (hs : ∀ m : ℕ, m ≤ 16 → Slow L (fun i => v i^m)) (hM : M = ∑ i, w i * v i) (hM₀ : 0 < M)
    {s : ℝ} (hs₀ : 0 < s) (n : ℕ) (hn : n ≤ 16) :
    ∑ i, ∑ j, w i * v i / M * (w j * T s i j) * (1+v j/v i)^n ≤ 2^(n+1)*Real.exp (s/8) := by
  have h81 : 1 ≤ Real.exp (s/8) := Real.one_le_exp (by linarith)
  have hρ : ∀ i, 0 ≤ w i * v i / M := fun i =>
    div_nonneg (mul_nonneg (h.hω i).le (hv i).le) hM₀.le
  have hi : ∀ i, ∑ j, w j * T s i j * (1+v j/v i)^n ≤ 2^(n+1)*Real.exp (s/8) := by
    intro i
    calc
      _ ≤ ∑ j, 2^n*(w j * T s i j + w j * T s i j * v j^n / v i^n) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (mul_le_mul_of_nonneg_left (ratio_pow (div_nonneg (hv j).le (hv i).le) n)
          (mul_nonneg (h.hω j).le (h.nonneg s hs₀.le i j))).trans_eq ?_
        rw [div_pow]
        ring
      _ = 2^n*(1 + Weighted.act w (T s) (fun j => v j^n) i / v i^n) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,h.markov s hs₀.le i,← Finset.sum_div]
        rfl
      _ ≤ 2^n*(1 + Real.exp (s/8)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
        rw [div_le_iff₀ (pow_pos (hv i) n)]
        exact growth h (hs n hn) i hs₀.le
      _ ≤ _ := by
        rw [pow_succ]
        have : (0:ℝ) < 2^n := by positivity
        nlinarith
  calc
    _ = ∑ i, w i * v i / M * ∑ j, w j * T s i j * (1+v j/v i)^n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, w i * v i / M * (2^(n+1)*Real.exp (s/8)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hρ i)
    _ = _ := by rw [← Finset.sum_mul,mean_one hM hM₀,one_mul]

end

theorem gain_power {s t : ℝ} (hs : 0 < s) (ht : 1 ≤ t) (q : ℕ) (hq : 0 < q) :
    (gain s t^(1/(2*q:ℝ)))^q = Real.sqrt (gain s t) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (gain_pos hs ht).1.le,Real.sqrt_eq_rpow]
  congr 1
  have : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

/-- The singular cube against increments weighted by the ratio of the two weights. -/
theorem cubic_ratio (c C : ℝ) (q : ℕ) (hq : 2 ≤ q) (hq' : 2*q ≤ 16) : ∃ d : ℝ, 0 ≤ d ∧
    ∀ {k : ℕ} {w v : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {t M : ℝ},
    MarkovHeatSemigroup w L T c → 1 ≤ t → (∀ i, 0 < v i) →
    (∀ m : ℕ, m ≤ 16 → Slow L (fun i => v i^m)) → M = ∑ i, w i * v i → 0 < M →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → Fin k → ℝ)
    (_ : ∀ i, AEStronglyMeasurable (fun z => x z i) P) (τ : ℝ) (_ : 0 < τ)
    (_ : ∀ i j, Integrable (fun z => |x z i - x z j|^(2*q-2)) P ∧
      Integrable (fun z => |x z i - x z j|^q) P ∧ Integrable (fun z => |x z i - x z j|^2) P)
    (_ : ∀ i j, (∫ z, |x z i - x z j|^(2*q-2) ∂P) ≤ C*τ^(2*q-2))
    (_ : ∀ s > 0, ∑ i, ∑ j, w i * v i / M * (w j * T s i j) * ∫ z, |x z i - x z j|^2 ∂P ≤
      C*τ^2*(Real.exp (s/8) * gain s t)),
    ∑ i, ENNReal.ofReal (w i * v i / M) * ∫⁻ z, (∑ j, ENNReal.ofReal (w j * freeResolvent T t i j^3) *
      ENNReal.ofReal ((1+v j/v i)*|x z i - x z j|))^q ∂P ≤ ENNReal.ofReal (d*τ)^q := by
  have hq₀ : (0:ℝ) < 1/(2*q:ℝ) := by positivity
  obtain ⟨d,hd,H⟩ := cubic c hq₀
  let E := max 1 (C*(2^(2*q+1)+1)/2)
  have hE : 1 ≤ E := le_max_left _ _
  refine ⟨d*E,by positivity,?_⟩
  intro k w v L T t M h ht hv hs hM hM₀ Ω _ P _ x hx τ hτ hi h₁ h₂
  have hρ : ∀ i, 0 ≤ w i * v i / M := fun i =>
    div_nonneg (mul_nonneg (h.hω i).le (hv i).le) hM₀.le
  rw [mul_assoc]
  refine H h ht P (fun i => w i * v i / M) hρ (fun i j z => (1+v j/v i)*|x z i - x z j|)
    (fun i j => (((hx i).sub (hx j)).norm).const_mul _)
    (fun i j z => mul_nonneg (add_nonneg zero_le_one (div_nonneg (hv j).le (hv i).le)) (abs_nonneg _))
    q hq (fun i j => by simp only [mul_pow]; exact (hi i j).2.1.const_mul _) (E*τ) (by positivity) ?_
  intro s hs₀
  have hg := gain_pos hs₀ ht
  set m := gain s t
  have hm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hg.1
  have h81 : 1 ≤ Real.exp (s/8) := Real.one_le_exp (by linarith)
  set A := Real.sqrt m*τ^2/τ^q
  set B := τ^q/(Real.sqrt m*τ^2)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have ha : ∀ i j, 0 ≤ w i * v i / M * (w j * T s i j) := fun i j =>
    mul_nonneg (hρ i) (mul_nonneg (h.hω j).le (h.nonneg s hs₀.le i j))
  have hk : ∃ i : Fin k, True := by
    by_contra hh
    push Not at hh
    have : IsEmpty (Fin k) := ⟨fun i => hh i⟩
    rw [hM] at hM₀
    simp at hM₀
  obtain ⟨i₀,_⟩ := hk
  have hC : 0 ≤ C := by
    have := (integral_nonneg fun z => by positivity).trans (h₁ i₀ i₀)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hp : ∀ i j, (∫ z, ((1+v j/v i)*|x z i - x z j|)^q ∂P) ≤
      (A*C*τ^(2*q-2)*(1+v j/v i)^(2*q) + B*∫ z, |x z i - x z j|^2 ∂P)/2 := by
    intro i j
    have hr : 0 ≤ (1+v j/v i)^(2*q) := pow_nonneg
      (add_nonneg zero_le_one (div_nonneg (hv j).le (hv i).le)) _
    have hj : Integrable (fun z => (A*((1+v j/v i)^(2*q)*|x z i - x z j|^(2*q-2)) +
        B*|x z i - x z j|^2)/2) P :=
      ((((hi i j).1.const_mul _).const_mul A).add ((hi i j).2.2.const_mul B)).div_const 2
    refine (integral_mono (by simp only [mul_pow]; exact (hi i j).2.1.const_mul _) hj fun z =>
      split_product (abs_nonneg _) hτ hg.1 q hq).trans ?_
    rw [integral_div,integral_add (((hi i j).1.const_mul _).const_mul A) ((hi i j).2.2.const_mul B),
      integral_const_mul,integral_const_mul,integral_const_mul]
    have := mul_le_mul_of_nonneg_left (h₁ i j) (mul_nonneg hA.le hr)
    linarith
  have hsum : ∑ i, ∑ j, w i * v i / M * (w j * T s i j) * ∫ z, ((1+v j/v i)*|x z i - x z j|)^q ∂P ≤
      (A*C*τ^(2*q-2)*(2^(2*q+1)*Real.exp (s/8)) + B*(C*τ^2*(Real.exp (s/8) * m)))/2 := by
    calc
      _ ≤ ∑ i, ∑ j, w i * v i / M * (w j * T s i j) *
          ((A*C*τ^(2*q-2)*(1+v j/v i)^(2*q) + B*∫ z, |x z i - x z j|^2 ∂P)/2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hp i j) (ha i j)
      _ = (A*C*τ^(2*q-2)*(∑ i, ∑ j, w i * v i / M * (w j * T s i j) * (1+v j/v i)^(2*q)) +
          B*∑ i, ∑ j, w i * v i / M * (w j * T s i j) * ∫ z, |x z i - x z j|^2 ∂P)/2 := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        have a := mul_le_mul_of_nonneg_left (ratio_mean h hv hs hM hM₀ hs₀ (2*q) hq')
          (by positivity : 0 ≤ A*C*τ^(2*q-2))
        have b := mul_le_mul_of_nonneg_left (h₂ s hs₀) hB.le
        linarith
  refine hsum.trans ?_
  have hmm : m = Real.sqrt m*Real.sqrt m := (Real.mul_self_sqrt hg.1.le).symm
  have e₁ : A*τ^(2*q-2) = Real.sqrt m*τ^q := by
    unfold A
    have : τ^(2*q-2)*τ^2 = τ^q*τ^q := by rw [← pow_add,← pow_add]; congr 1; omega
    field_simp
    linear_combination this
  have e₂ : B*(τ^2*m) = Real.sqrt m*τ^q := by
    unfold B
    nth_rewrite 2 [hmm]
    field_simp
  have e₃ : (A*C*τ^(2*q-2)*(2^(2*q+1)*Real.exp (s/8)) + B*(C*τ^2*(Real.exp (s/8) * m)))/2 =
      C*(2^(2*q+1)+1)/2*(Real.exp (s/8)*(Real.sqrt m*τ^q)) := by
    linear_combination (C*2^(2*q+1)*Real.exp (s/8)/2)*e₁ + (C*Real.exp (s/8)/2)*e₂
  rw [e₃,mul_pow,mul_pow,mul_pow,gain_power hs₀ ht q (by omega)]
  have h₃ : C*(2^(2*q+1)+1)/2 ≤ E^q := (le_max_right _ _).trans (le_self_pow₀ hE (by omega))
  have h₄ : Real.exp (s/8) ≤ Real.exp (s/2)^q :=
    (Real.exp_le_exp.mpr (by linarith)).trans (le_self_pow₀ (Real.one_le_exp (by linarith)) (by omega))
  have h₅ := mul_le_mul h₃ h₄ (Real.exp_pos _).le (by positivity)
  have h₆ := mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ Real.sqrt m*τ^q)
  linarith

/-- The singular cube against plain increments in the square norm of any slow weight. -/
theorem cubic_plain (c C : ℝ) : ∃ d : ℝ, 0 ≤ d ∧
    ∀ {k : ℕ} {w ρ : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {t : ℝ},
    MarkovHeatSemigroup w L T c → 1 ≤ t → (∀ i, 0 ≤ ρ i) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → Fin k → ℝ)
    (_ : ∀ i, AEStronglyMeasurable (fun z => x z i) P) (τ : ℝ) (_ : 0 < τ)
    (_ : ∀ i j, Integrable (fun z => |x z i - x z j|^2) P)
    (_ : ∀ s > 0, ∑ i, ∑ j, ρ i * (w j * T s i j) * ∫ z, |x z i - x z j|^2 ∂P ≤
      C*τ^2*(Real.exp (s/8) * gain s t)),
    ∑ i, ENNReal.ofReal (ρ i) * ∫⁻ z, (∑ j, ENNReal.ofReal (w j * freeResolvent T t i j^3) *
      ENNReal.ofReal |x z i - x z j|)^2 ∂P ≤ ENNReal.ofReal (d*τ)^2 := by
  obtain ⟨d,hd,H⟩ := cubic c (by norm_num : (0:ℝ) < 1/2)
  let E := max 1 C
  have hE : 1 ≤ E := le_max_left _ _
  refine ⟨d*E,by positivity,?_⟩
  intro k w ρ L T t h ht hρ Ω _ P _ x hx τ hτ hi h₂
  rw [mul_assoc]
  refine H h ht P ρ hρ (fun i j z => |x z i - x z j|) (fun i j => ((hx i).sub (hx j)).norm)
    (fun i j z => abs_nonneg _) 2 le_rfl hi (E*τ) (by positivity) fun s hs₀ => (h₂ s hs₀).trans ?_
  have hg := gain_pos hs₀ ht
  have e : (gain s t^(1/2:ℝ))^2 = gain s t := by
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt hg.1.le]
  rw [mul_pow,mul_pow,mul_pow,e]
  have h₃ : C ≤ E^2 := (le_max_right _ _).trans (le_self_pow₀ hE two_ne_zero)
  have h₄ : Real.exp (s/8) ≤ Real.exp (s/2)^2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (le_self_pow₀ (Real.one_le_exp (by linarith)) two_ne_zero)
  have h₅ := mul_le_mul h₃ h₄ (Real.exp_pos _).le (by positivity)
  have h₆ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg (sq_nonneg τ) hg.1.le)
  linarith

end Ordered.Profile.Built.Poly
end
