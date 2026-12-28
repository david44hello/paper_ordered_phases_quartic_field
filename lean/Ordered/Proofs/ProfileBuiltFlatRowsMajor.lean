-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsDelta

/-! The summands of the fourth row and of the triangle row lie below the integrable majorant, for all spacings. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat

/-- The bounds at one site, with R the distance plus the spacing. -/
structure SiteBound (C R e m d : ℝ) : Prop where
  e0 : 0 ≤ e
  m0 : 0 ≤ m
  e1 : e*R ≤ C
  m1 : m*R ≤ C
  e2 : e*R^2 ≤ C
  m2 : m*R^2 ≤ C
  gap : |e-m| ≤ C
  diag : |d| ≤ C
  holder : |e-m-d| ≤ C*√R

theorem major_anti {r R : ℝ} (hr : 0 < r) (h : r ≤ R) : major R ≤ major r := by
  have hR := hr.trans_le h
  unfold major
  split_ifs with h1 h2 h2
  · exact rpow_le_rpow_of_nonpos hr h (by norm_num)
  · exact absurd (h.trans h1) h2
  · exact (rpow_le_one_of_one_le_of_nonpos (not_le.mp h1).le (by norm_num)).trans
      (one_le_rpow_of_pos_of_le_one_of_nonpos hr h2 (by norm_num))
  · exact rpow_le_rpow_of_nonpos hr h (by norm_num)

theorem major_small {R : ℝ} (hR : 0 < R) (h : R ≤ 1) :
    1 ≤ major R ∧ R⁻¹ ≤ major R ∧ (R^2)⁻¹ ≤ major R ∧ (R^3)⁻¹*√R ≤ major R := by
  have h1 {a : ℝ} (ha : -(8/3:ℝ) ≤ a) : R^a ≤ major R := by
    unfold major
    rw [ite_eq_left h]
    exact rpow_le_rpow_of_exponent_ge hR h ha
  have e1 : R⁻¹ = R^(-1:ℝ) := (rpow_neg_one R).symm
  have e2 : (R^2)⁻¹ = R^(-2:ℝ) := by rw [rpow_neg hR.le,rpow_two]
  have e3 : (R^3)⁻¹*√R = R^(-(5/2):ℝ) := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_neg hR.le,← rpow_add hR]
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · simpa using h1 (a := 0) (by norm_num)
  · rw [e1]; exact h1 (by norm_num)
  · rw [e2]; exact h1 (by norm_num)
  · rw [e3]; exact h1 (by norm_num)

theorem major_large {R : ℝ} (h : 1 < R) : major R = (R^4)⁻¹ := by
  unfold major
  rw [ite_eq_right (not_le.mpr h),rpow_neg (by linarith)]
  norm_cast

namespace SiteBound
variable {C R e m d : ℝ}

theorem nonneg (h : SiteBound C R e m d) : 0 ≤ C := (abs_nonneg _).trans h.diag

theorem fourth_small (h : SiteBound C R e m d) (hR : 0 < R) (h1 : R ≤ 1) :
    |e^4-m^4-4*d*m^3| ≤ 15*C^4*major R := by
  have hC := h.nonneg
  obtain ⟨a0,a1,a2,a3⟩ := major_small hR h1
  have hm : m ≤ C*R⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hR]; exact h.m1
  have hm0 := h.m0
  have hi : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  let D := e-m
  have hD : |D| ≤ C := h.gap
  have hs : e^4-m^4-4*d*m^3 = 4*m^3*(e-m-d) + 6*m^2*D^2 + 4*m*D^3 + D^4 := by unfold D; ring
  have b1 : |4*m^3*(e-m-d)| ≤ 4*C^4*major R := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*m^3)]
    calc
      _ ≤ 4*(C*R⁻¹)^3*(C*√R) := by gcongr; exact h.holder
      _ = 4*C^4*((R^3)⁻¹*√R) := by rw [mul_pow,inv_pow]; ring
      _ ≤ _ := by gcongr
  have b2 : |6*m^2*D^2| ≤ 6*C^4*major R := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*m^2),abs_pow]
    calc
      _ ≤ 6*(C*R⁻¹)^2*C^2 := by gcongr
      _ = 6*C^4*(R^2)⁻¹ := by rw [mul_pow,inv_pow]; ring
      _ ≤ _ := by gcongr
  have b3 : |4*m*D^3| ≤ 4*C^4*major R := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*m),abs_pow]
    calc
      _ ≤ 4*(C*R⁻¹)*C^3 := by gcongr
      _ = 4*C^4*R⁻¹ := by ring
      _ ≤ _ := by gcongr
  have b4 : |D^4| ≤ C^4*major R := by
    rw [abs_pow]
    calc
      _ ≤ C^4*1 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  rw [hs]
  have c1 := abs_add_le (4*m^3*(e-m-d) + 6*m^2*D^2 + 4*m*D^3) (D^4)
  have c2 := abs_add_le (4*m^3*(e-m-d) + 6*m^2*D^2) (4*m*D^3)
  have c3 := abs_add_le (4*m^3*(e-m-d)) (6*m^2*D^2)
  linarith

theorem far {x : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (h1 : 1 < R) (h : x*R^2 ≤ C) :
    x ≤ C ∧ x^2 ≤ C^2*(R^4)⁻¹ := by
  have hR : 0 < R := by linarith
  have h2 : x ≤ C*(R^2)⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]; exact h
  constructor
  · exact h2.trans (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (one_le_pow₀ h1.le)))
  · calc
      _ ≤ (C*(R^2)⁻¹)^2 := by gcongr
      _ = _ := by rw [mul_pow,inv_pow]; ring

theorem fourth_large (h : SiteBound C R e m d) (h1 : 1 < R) :
    |e^4-m^4-4*d*m^3| ≤ 15*C^4*major R := by
  have hC := h.nonneg
  have hR : 0 < R := by linarith
  obtain ⟨a1,a2⟩ := far h.e0 hC h1 h.e2
  obtain ⟨b1,b2⟩ := far h.m0 hC h1 h.m2
  have he := h.e0
  have hm := h.m0
  rw [major_large h1]
  let P := (R^4)⁻¹
  have hP : 0 ≤ P := by positivity
  have c1 : e^4 ≤ C^4*P := by
    calc
      _ = e^2*e^2 := by ring
      _ ≤ (C^2*P)*C^2 := by gcongr
      _ = _ := by ring
  have c2 : m^4 ≤ C^4*P := by
    calc
      _ = m^2*m^2 := by ring
      _ ≤ (C^2*P)*C^2 := by gcongr
      _ = _ := by ring
  have c3 : |4*d*m^3| ≤ 4*(C^4*P) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ m^3),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    calc
      _ = 4*|d| * (m^2*m) := by ring
      _ ≤ 4*C*((C^2*P)*C) := by gcongr; exact h.diag
      _ = _ := by ring
  have c4 : 0 ≤ C^4*P := by positivity
  have c5 := abs_le.mp c3
  have c6 : 0 ≤ e^4 := by positivity
  have c7 : 0 ≤ m^4 := by positivity
  rw [mul_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fourth (h : SiteBound C R e m d) {r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    |e^4-m^4-4*d*m^3| ≤ 15*C^4*major r := by
  have hC := h.nonneg
  have h1 : |e^4-m^4-4*d*m^3| ≤ 15*C^4*major R := by
    rcases le_or_gt R 1 with h1 | h1
    · exact h.fourth_small (hr.trans_le hR) h1
    · exact h.fourth_large h1
  exact h1.trans (mul_le_mul_of_nonneg_left (major_anti hr hR) (by positivity))

theorem square_near {x : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (h : x*R ≤ C) : x^2 ≤ C^2*(R^2)⁻¹ := by
  have h2 : x ≤ C*R⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hR]; exact h
  calc
    _ ≤ (C*R⁻¹)^2 := by gcongr
    _ = _ := by rw [mul_pow,inv_pow]

/-- The squares and the change of the squares. -/
theorem squares (h : SiteBound C R e m d) {r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (e^2)^4 ≤ (2*C^2)^4*major r^3 ∧ (m^2)^4 ≤ (2*C^2)^4*major r^3 ∧
      |m^2-e^2|^4 ≤ (2*C^2)^4*major r^2 := by
  have hC := h.nonneg
  have hR0 := hr.trans_le hR
  have hM := major_nonneg hR0.le
  have ha := major_anti hr hR
  have hC2 : 0 ≤ C^2 := sq_nonneg C
  have hv {x : ℝ} (hx : 0 ≤ x) (h1 : x*R ≤ C) (h2 : x*R^2 ≤ C) : (x^2)^4 ≤ (2*C^2)^4*major r^3 := by
    refine (heavy (c := 2*C^2) hR0 (sq_nonneg x) (fun _ => ?_) (fun h3 => ?_)).trans (by gcongr)
    · exact (square_near hx hR0 h1).trans (by gcongr; linarith)
    · exact (far hx hC h3 h2).2.trans (by gcongr; linarith)
  refine ⟨hv h.e0 h.e1 h.e2,hv h.m0 h.m1 h.m2,?_⟩
  refine (light (c := 2*C^2) hR0 (abs_nonneg _) (fun _ => ?_) (fun h3 => ?_)).trans (by gcongr)
  · have e1 : e ≤ C*R⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hR0]; exact h.e1
    have m1 : m ≤ C*R⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hR0]; exact h.m1
    have h4 := h.e0
    have h5 := h.m0
    rw [show m^2-e^2 = -((e-m)*(e+m)) by ring,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ e+m)]
    calc
      _ ≤ C*(C*R⁻¹+C*R⁻¹) := by gcongr; exact h.gap
      _ = _ := by ring
  · have h4 := (far h.e0 hC h3 h.e2).2
    have h5 := (far h.m0 hC h3 h.m2).2
    have h6 := sq_nonneg e
    have h7 := sq_nonneg m
    have h8 : 0 ≤ C^2*(R^4)⁻¹ := by positivity
    rw [mul_assoc]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end SiteBound

/-- The triangle summand is bounded by the pair majorant of its three distances. -/
theorem triangle_bound {C R₁ R₂ R₃ e₁ e₂ e₃ m₁ m₂ m₃ d r₁ r₂ r₃ : ℝ} (h₁ : SiteBound C R₁ e₁ m₁ d)
    (h₂ : SiteBound C R₂ e₂ m₂ d) (h₃ : SiteBound C R₃ e₃ m₃ d) (p₁ : 0 < r₁) (p₂ : 0 < r₂) (p₃ : 0 < r₃)
    (q₁ : r₁ ≤ R₁) (q₂ : r₂ ≤ R₂) (q₃ : r₃ ≤ R₃) :
    |m₁^2*m₂^2*m₃^2 - e₁^2*e₂^2*e₃^2| ≤ 3*(2*C^2)^3*
      (major r₁*major r₂ + major r₁*major r₃ + major r₂*major r₃) := by
  obtain ⟨a₁,b₁,c₁⟩ := h₁.squares p₁ q₁
  obtain ⟨a₂,b₂,c₂⟩ := h₂.squares p₂ q₂
  obtain ⟨a₃,b₃,c₃⟩ := h₃.squares p₃ q₃
  have n₁ := major_nonneg p₁.le
  have n₂ := major_nonneg p₂.le
  have n₃ := major_nonneg p₃.le
  have hC : 0 ≤ 2*C^2 := by positivity
  have s (x : ℝ) := sq_nonneg x
  have t₁ := triple (abs_nonneg _) (s m₂) (s m₃) hC n₁ n₂ n₃ c₁ b₂ b₃
  have t₂ := triple (abs_nonneg _) (s e₁) (s m₃) hC n₂ n₁ n₃ c₂ a₁ b₃
  have t₃ := triple (abs_nonneg _) (s e₁) (s e₂) hC n₃ n₁ n₂ c₃ a₁ a₂
  have e : m₁^2*m₂^2*m₃^2 - e₁^2*e₂^2*e₃^2 = (m₁^2-e₁^2)*m₂^2*m₃^2 + (m₂^2-e₂^2)*e₁^2*m₃^2 +
      (m₃^2-e₃^2)*e₁^2*e₂^2 := by ring
  have u₁ : |(m₁^2-e₁^2)*m₂^2*m₃^2| = |m₁^2-e₁^2| * m₂^2*m₃^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (s m₂),abs_of_nonneg (s m₃)]
  have u₂ : |(m₂^2-e₂^2)*e₁^2*m₃^2| = |m₂^2-e₂^2| * e₁^2*m₃^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (s e₁),abs_of_nonneg (s m₃)]
  have u₃ : |(m₃^2-e₃^2)*e₁^2*e₂^2| = |m₃^2-e₃^2| * e₁^2*e₂^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (s e₁),abs_of_nonneg (s e₂)]
  rw [e]
  have v₁ := abs_add_le ((m₁^2-e₁^2)*m₂^2*m₃^2 + (m₂^2-e₂^2)*e₁^2*m₃^2) ((m₃^2-e₃^2)*e₁^2*e₂^2)
  have v₂ := abs_add_le ((m₁^2-e₁^2)*m₂^2*m₃^2) ((m₂^2-e₂^2)*e₁^2*m₃^2)
  rw [u₁,u₂] at v₂
  rw [u₃] at v₁
  linarith

/-- One constant for all spacings and all masses in a compact set. -/
theorem site_exists {κ K : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1) : ∃ C : ℝ, ∀ q ε : ℝ, κ ≤ q → |1-q| ≤ K →
    0 < ε → ∀ z : Z, SiteBound C (ε + ‖pos ε z‖) (kernel 1 ε z) (kernel q ε z) (delta q ε 0) := by
  let c1 := 2*(74*(2+κ⁻¹)*π)
  let c2 := 2*(74*∫ s in Ioi (0:ℝ), weight κ s)
  let c3 := K*∫ s in Ioi (0:ℝ), s^(-(1/2):ℝ)*exp (-κ*s)
  let c4 := (3*K*∫ s in Ioi (0:ℝ), s^(-(3/4):ℝ)*exp (-κ*s))*2
  refine ⟨max (max c1 c2) (max c3 c4),fun q ε hq hK he z => ?_⟩
  have l1 : c1 ≤ max (max c1 c2) (max c3 c4) := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : c2 ≤ max (max c1 c2) (max c3 c4) := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : c3 ≤ max (max c1 c2) (max c3 c4) := (le_max_left _ _).trans (le_max_right _ _)
  have l4 : c4 ≤ max (max c1 c2) (max c3 c4) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨kernel_nonneg 1 he z,kernel_nonneg q he z,(kernel_near hk he hk1 z).trans l1,
    (kernel_near hk he hq z).trans l1,(kernel_far hk he hk1 z).trans l2,
    (kernel_far hk he hq z).trans l2,(delta_bound hk hk1 hq hK he z).trans l3,
    (delta_bound hk hk1 hq hK he 0).trans l3,?_⟩
  have h := delta_holder hk hk1 hq hK he z
  rw [abs_sub_comm] at h
  refine h.trans ?_
  have hK0 := (abs_nonneg _).trans hK
  have hi : 0 ≤ 3*K*∫ s in Ioi (0:ℝ), s^(-(3/4):ℝ)*exp (-κ*s) :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (rpow_nonneg (show (0:ℝ) < s from hs).le _) (exp_pos _).le)
  have h1 : (4*‖pos ε z‖^2)^(1/4:ℝ) ≤ 2*√(ε + ‖pos ε z‖) := by
    have h2 : 4*‖pos ε z‖^2 ≤ (2*√(ε + ‖pos ε z‖))^(4:ℕ) := by
      have h3 : √(ε + ‖pos ε z‖)^2 = ε + ‖pos ε z‖ := sq_sqrt (by positivity)
      calc
        _ ≤ 16*(ε + ‖pos ε z‖)^2 := by nlinarith [norm_nonneg (pos ε z),mul_nonneg he.le (norm_nonneg (pos ε z))]
        _ = 16*(√(ε + ‖pos ε z‖)^2)^2 := by rw [h3]
        _ = _ := by ring
    calc
      _ ≤ ((2*√(ε + ‖pos ε z‖))^(4:ℕ))^(1/4:ℝ) := by gcongr
      _ = _ := by rw [← rpow_natCast,← rpow_mul (by positivity)]; norm_num
  calc
    _ ≤ (3*K*∫ s in Ioi (0:ℝ), s^(-(3/4):ℝ)*exp (-κ*s))*(2*√(ε + ‖pos ε z‖)) := by gcongr
    _ = c4*√(ε + ‖pos ε z‖) := by unfold c4; ring
    _ ≤ _ := by gcongr

end Ordered.Profile.Built.Flat
end
