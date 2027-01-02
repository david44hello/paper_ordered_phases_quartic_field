-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackSize

/-! Pointwise bounds of the polynomial rows. Fields are measured in units of t^(1/4). Off the tame set a high power gains t^(-5). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

/-- The field in natural units. -/
def backZ (t y : ℝ) := 1 + |y| * t^(-1/4:ℝ)

/-- Constant for the moments of the rescaled field. -/
def backZc (m : ℕ → ℝ) (n : ℕ) := 1 + 2^n * (1 + |m n|)

theorem backZc_one (m : ℕ → ℝ) (n : ℕ) : 1 ≤ backZc m n :=
  le_add_of_nonneg_right (by positivity)

theorem backZ_one {t : ℝ} (ht : 1 ≤ t) (y : ℝ) : 1 ≤ backZ t y :=
  le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (zero_le_one.trans ht) _))

theorem back_rpow {t p q r : ℝ} (ht : 1 ≤ t) (h : p + q ≤ r) : t^p * t^q ≤ t^r := by
  rw [← Real.rpow_add (zero_lt_one.trans_le ht)]
  exact Real.rpow_le_rpow_of_exponent_le ht h

section BackSite
variable {k : ℕ} (S : Scale.Graph (Fin k)) {t B : ℝ}

/-- The three derivatives at one site. -/
theorem back_site (ht : 1 ≤ t) (hB : 1 ≤ B) (i : Fin k) (hl : |S.lam i| ≤ B) (hb : |S.b i| ≤ B)
    (hD : |S.D i| ≤ B * t^(1/2:ℝ)) (y : ℝ) :
    |S.deriv₁ i y| ≤ 18*B^2*t^(3/4:ℝ)*backZ t y^3 ∧
    |S.deriv₂ i y| ≤ 26*B^2*t^(1/2:ℝ)*backZ t y^2 ∧
    |Polynomial.third S i y| ≤ 24*B*t^(1/4:ℝ)*backZ t y := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  let θ := t^(1/4:ℝ)
  have hθ : 1 ≤ θ := Real.one_le_rpow ht (by norm_num)
  have e₂ : t^(1/2:ℝ) = θ^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num
  have e₃ : t^(3/4:ℝ) = θ^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num
  let Z := backZ t y
  have hZ : 1 ≤ Z := backZ_one ht y
  have hy : |y| ≤ θ*Z := by
    have h : θ * t^(-1/4:ℝ) = 1 := by
      rw [← Real.rpow_add hp]; norm_num
    have h₁ : θ*Z = θ + |y| := by
      change θ*(1+|y| * t^(-1/4:ℝ)) = _
      linear_combination |y| * h
    linarith
  rw [e₂] at hD ⊢
  rw [e₃]
  change |S.deriv₁ i y| ≤ 18*B^2*θ^3*Z^3 ∧ |S.deriv₂ i y| ≤ 26*B^2*θ^2*Z^2 ∧ _ ≤ 24*B*θ*Z
  have hB₀ : 0 ≤ B := by linarith
  have hθ₀ : 0 ≤ θ := by linarith
  have hZ₀ : 0 ≤ Z := by linarith
  have hq : |y^2| ≤ θ^2*Z^2 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq (by ring)
  have hc : |y^3| ≤ θ^3*Z^3 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hy 3).trans_eq (by ring)
  have g₁ : θ^2*Z^2 ≤ B*(θ^2*Z^2) := le_mul_of_one_le_left (by positivity) hB
  have g₂ : B*θ^2 ≤ B*(θ^2*Z^2) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ)
  refine ⟨?_,?_,?_⟩
  · have h₁ : |S.D i*y| ≤ B*(θ^3*Z^3) := by
      rw [abs_mul]
      refine (mul_le_mul hD hy (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = B*θ^3*Z := by ring
        _ ≤ B*θ^3*Z^3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hZ (by norm_num)) (by positivity)
        _ = _ := by ring
    have h₂ : |y^3 - 3*S.D i*y| ≤ 4*(B*(θ^3*Z^3)) := by
      have h₃ : θ^3*Z^3 ≤ B*(θ^3*Z^3) := le_mul_of_one_le_left (by positivity) hB
      rw [show y^3 - 3*S.D i*y = y^3 - 3*(S.D i*y) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul 3,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith
    have h₄ : |S.lam i*(y^3-3*S.D i*y)| ≤ B*(4*(B*(θ^3*Z^3))) := by
      rw [abs_mul]
      exact mul_le_mul hl h₂ (abs_nonneg _) hB₀
    have h₅ : |S.b i*y| ≤ B^2*(θ^3*Z^3) := by
      rw [abs_mul]
      refine (mul_le_mul hb hy (abs_nonneg _) hB₀).trans ?_
      have := mul_le_mul (le_self_pow₀ hθ (by norm_num : 3 ≠ 0)) (le_self_pow₀ hZ (by norm_num : 3 ≠ 0))
        hZ₀ (by positivity)
      exact mul_le_mul (le_self_pow₀ hB (by norm_num)) this (by positivity) (by positivity)
    rw [show S.deriv₁ i y = 4*(S.lam i*(y^3-3*S.D i*y)) + 2*(S.b i*y) by
      unfold Scale.Graph.deriv₁; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 4,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · have h₂ : |y^2 - S.D i| ≤ 2*(B*(θ^2*Z^2)) := (abs_sub _ _).trans (by linarith)
    have h₄ : |S.lam i*(y^2-S.D i)| ≤ B*(2*(B*(θ^2*Z^2))) := by
      rw [abs_mul]
      exact mul_le_mul hl h₂ (abs_nonneg _) hB₀
    have h₅ : B ≤ B^2*(θ^2*Z^2) := (le_self_pow₀ hB (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hθ) (one_le_pow₀ hZ)))
    rw [show S.deriv₂ i y = 12*(S.lam i*(y^2-S.D i)) + 2*S.b i by
      unfold Scale.Graph.deriv₂; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 12,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 12),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · rw [show Polynomial.third S i y = 24*(S.lam i*y) by unfold Polynomial.third; ring,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 24)]
    linarith [mul_le_mul hl hy (abs_nonneg _) hB₀]

theorem back_monomials {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p*q^3 ≤ p^4+q^4 ∧ p^2*q^2 ≤ p^4+q^4 ∧ q^2 ≤ p^4+q^4 ∧ p*q ≤ p^4+q^4 := by
  have hp₀ : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by linarith
  have h₂ : p^2*q^2 ≤ p^4+q^4 := by nlinarith [sq_nonneg (p^2-q^2),sq_nonneg (p^2),sq_nonneg (q^2)]
  have h₃ : q^2 ≤ p^4+q^4 := (pow_le_pow_right₀ hq (by norm_num : 2 ≤ 4)).trans
    (le_add_of_nonneg_left (by positivity))
  refine ⟨?_,h₂,h₃,?_⟩
  · rcases le_total p q with h | h
    · exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
        ((show q*q^3 = q^4 by ring).trans_le (le_add_of_nonneg_left (by positivity)))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ h 3) hp₀).trans
        ((show p*p^3 = p^4 by ring).trans_le (le_add_of_nonneg_right (by positivity)))
  · refine le_trans ?_ h₂
    exact mul_le_mul (le_self_pow₀ hp (by norm_num)) (le_self_pow₀ hq (by norm_num)) hq₀ (by positivity)

/-- The normalized kernel of the polynomial part. -/
def backN (t : ℝ) (i j : Fin k) := t * S.K i j + t^(1/2:ℝ) * S.K i j^2

theorem back_pair (H : Fin k → Fin k → ℝ) (ht : 1 ≤ t) (hB : 1 ≤ B) (hl : ∀ i, |S.lam i| ≤ B)
    (hb : ∀ i, |S.b i| ≤ B) (hD : ∀ i, |S.D i| ≤ B * t^(1/2:ℝ)) (x g : Fin k → ℝ) (i j : Fin k)
    (hK : 0 ≤ S.K i j) :
    |backPair S H x g i j| ≤ 1000*B^4*(backN S t i j*((backZ t (x i)^4 + backZ t (x j)^4) *
      (|backDrift S H g i| + |backDrift S H g j|))) := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have ⟨a₁,a₂,a₃⟩ := back_site S ht hB i (hl i) (hb i) (hD i) (x i)
  have ⟨b₁,b₂,b₃⟩ := back_site S ht hB j (hl j) (hb j) (hD j) (x j)
  have hp₁ := backZ_one ht (x i)
  have hq₁ := backZ_one ht (x j)
  have ⟨m₁,m₂,m₃,m₄⟩ := back_monomials hp₁ hq₁
  have hl' := hl i
  have e₁ : t^(1/4:ℝ)*t^(3/4:ℝ) = t := by rw [← Real.rpow_add hp]; norm_num
  have e₂ : t^(1/2:ℝ)*t^(1/2:ℝ) = t := by rw [← Real.rpow_add hp]; norm_num
  have e₃ : t^(1/4:ℝ)*t^(1/4:ℝ) = t^(1/2:ℝ) := by rw [← Real.rpow_add hp]; norm_num
  unfold backPair
  generalize S.deriv₁ j (x j) = d₁ at *
  generalize S.deriv₂ i (x i) = d₂ at *
  generalize S.deriv₂ j (x j) = d₃ at *
  generalize Polynomial.third S i (x i) = h₁ at *
  generalize Polynomial.third S j (x j) = h₂ at *
  generalize backDrift S H g i = u at *
  generalize backDrift S H g j = w at *
  generalize backZ t (x i) = p at *
  generalize backZ t (x j) = q at *
  unfold backN
  generalize S.K i j = K at *
  have hB₀ : 0 ≤ B := by linarith
  have hp₀ : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by linarith
  have q₁ : 0 ≤ t^(1/4:ℝ) := by positivity
  have q₂ : 0 ≤ t^(1/2:ℝ) := by positivity
  have q₃ : 0 ≤ t^(3/4:ℝ) := by positivity
  let Y := p^4+q^4
  have hY : 0 ≤ Y := by positivity
  have hB₃ : B^3 ≤ B^4 := pow_le_pow_right₀ hB (by norm_num)
  have hB₂ : B^2 ≤ B^4 := pow_le_pow_right₀ hB (by norm_num)
  have c₁ : |h₁*u*d₁| ≤ 432*(B^4*(t*(Y*|u|))) := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (24*B*t^(1/4:ℝ)*p)*|u| * (18*B^2*t^(3/4:ℝ)*q^3) := by gcongr
      _ = 432*(B^3*((t^(1/4:ℝ)*t^(3/4:ℝ))*((p*q^3)*|u|))) := by ring
      _ ≤ _ := by rw [e₁]; gcongr
  have c₂ : |d₂*d₃*w| ≤ 676*(B^4*(t*(Y*|w|))) := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (26*B^2*t^(1/2:ℝ)*p^2)*(26*B^2*t^(1/2:ℝ)*q^2)*|w| := by gcongr
      _ = 676*(B^4*((t^(1/2:ℝ)*t^(1/2:ℝ))*((p^2*q^2)*|w|))) := by ring
      _ ≤ _ := by rw [e₂]; gcongr
  have c₃ : |24*S.lam i*u*d₃| ≤ 624*(B^4*(t^(1/2:ℝ)*(Y*|u|))) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 24)]
    calc
      _ ≤ 24*B*|u| * (26*B^2*t^(1/2:ℝ)*q^2) := by gcongr
      _ = 624*(B^3*(t^(1/2:ℝ)*(q^2*|u|))) := by ring
      _ ≤ _ := by gcongr
  have c₄ : |h₁*h₂*w| ≤ 576*(B^4*(t^(1/2:ℝ)*(Y*|w|))) := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (24*B*t^(1/4:ℝ)*p)*(24*B*t^(1/4:ℝ)*q)*|w| := by gcongr
      _ = 576*(B^2*((t^(1/4:ℝ)*t^(1/4:ℝ))*((p*q)*|w|))) := by ring
      _ ≤ _ := by rw [e₃]; gcongr
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hK,abs_of_nonneg (by positivity : 0 ≤ K^2/2)]
  have r₁ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add c₁ c₂)) hK
  have r₂ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add c₃ c₄))
    (by positivity : 0 ≤ K^2/2)
  have s₁ : 0 ≤ K*(B^4*(t*(Y*|u|))) := by positivity
  have s₂ : 0 ≤ K*(B^4*(t*(Y*|w|))) := by positivity
  have s₃ : 0 ≤ K^2*(B^4*(t^(1/2:ℝ)*(Y*|u|))) := by positivity
  have s₄ : 0 ≤ K^2*(B^4*(t^(1/2:ℝ)*(Y*|w|))) := by positivity
  change _ ≤ 1000*B^4*((t*K+t^(1/2:ℝ)*K^2)*(Y*(|u|+|w|)))
  have : 1000*B^4*((t*K+t^(1/2:ℝ)*K^2)*(Y*(|u|+|w|))) = 1000*(K*(B^4*(t*(Y*|u|)))) +
    1000*(K*(B^4*(t*(Y*|w|)))) + 1000*(K^2*(B^4*(t^(1/2:ℝ)*(Y*|u|)))) +
    1000*(K^2*(B^4*(t^(1/2:ℝ)*(Y*|w|)))) := by ring
  rw [this]
  linarith

/-- On the tame set. -/
theorem back_tame (ht : 1 ≤ t) {y : ℝ} (h : Tame t y) :
    backZ t y^4 ≤ t^(1/8:ℝ) ∧ backZ t y^2 ≤ t^(1/20:ℝ) := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have h₀ : 0 ≤ backZ t y := zero_le_one.trans (backZ_one ht y)
  have h₁ : backZ t y ≤ t^(1/40:ℝ) := h
  constructor
  · refine (pow_le_pow_left₀ h₀ h₁ 4).trans ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  · refine (pow_le_pow_left₀ h₀ h₁ 2).trans ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

theorem back_wild (ht : 1 ≤ t) {y : ℝ} (h : ¬ Tame t y) : 1 ≤ t^(-5:ℝ)*backZ t y^200 := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have h₁ : t^(1/40:ℝ) ≤ backZ t y := (not_le.mp h).le
  have h₂ := pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) h₁ 200
  rw [← Real.rpow_natCast (t^(1/40:ℝ)),← Real.rpow_mul hp.le] at h₂
  calc
    1 = t^(-5:ℝ)*t^((1/40:ℝ)*((200:ℕ):ℝ)) := by rw [← Real.rpow_add hp]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hp.le _)

theorem back_wild_pair (ht : 1 ≤ t) {y y' : ℝ} (h : ¬ (Tame t y ∧ Tame t y')) (u w : ℝ) :
    (backZ t y^4 + backZ t y'^4)*(|u|+|w|) ≤
      2*t^(-5:ℝ)*((backZ t y^408+u^2)+(backZ t y'^408+w^2)) := by
  have hp := backZ_one ht y
  have hq := backZ_one ht y'
  have hT : 0 ≤ t^(-5:ℝ) := Real.rpow_nonneg (zero_le_one.trans ht) _
  obtain ⟨s,hs₁,hs₂,hs₃,hs₄⟩ : ∃ s, backZ t y ≤ s ∧ backZ t y' ≤ s ∧
      1 ≤ t^(-5:ℝ)*s^200 ∧ s^408 ≤ backZ t y^408 + backZ t y'^408 := by
    have key : 1 ≤ t^(-5:ℝ)*(max (backZ t y) (backZ t y'))^200 := by
      rcases not_and_or.mp h with h | h
      · exact (back_wild ht h).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hT)
      · exact (back_wild ht h).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hT)
    refine ⟨_,le_max_left _ _,le_max_right _ _,key,?_⟩
    rcases max_choice (backZ t y) (backZ t y') with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)
    · exact le_add_of_nonneg_left (pow_nonneg (by linarith) _)
  generalize backZ t y = p at *
  generalize backZ t y' = q at *
  have hs : 0 ≤ s := by linarith
  have h₁ : p^4+q^4 ≤ 2*s^4 := by
    linarith [pow_le_pow_left₀ (by linarith) hs₁ 4,pow_le_pow_left₀ (by linarith) hs₂ 4]
  have h₂ : s^204*(|u|+|w|) ≤ s^408+u^2+w^2 := by
    have e : s^408 = (s^204)^2 := by rw [← pow_mul]
    rw [e,← sq_abs u,← sq_abs w]
    nlinarith [sq_nonneg (s^204-|u|),sq_nonneg (s^204-|w|),sq_nonneg |u|,sq_nonneg |w|]
  have h₀ : 0 ≤ |u|+|w| := by positivity
  calc
    _ ≤ 2*s^4*(|u|+|w|) := mul_le_mul_of_nonneg_right h₁ h₀
    _ ≤ 2*s^4*(|u|+|w|)*(t^(-5:ℝ)*s^200) := le_mul_of_one_le_right (by positivity) hs₃
    _ = 2*t^(-5:ℝ)*(s^204*(|u|+|w|)) := by ring
    _ ≤ 2*t^(-5:ℝ)*(s^408+u^2+w^2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end BackSite

end Ordered.Profile.Built
end
