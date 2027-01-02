-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeCovariance

/-! The sum of the nonzero images of one oscillator. It decays faster than the fourth power of the frequency and is Lipschitz in the displacement with the same decay. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Profile.Built.SlicesScalar
open Longitude

/-- The images without the nearest one. -/
def rest (e ω T t : ℝ) := loop (eta e ω) (amplitude e ω) T t - line e ω t

section Bounds
variable {e ω T : ℝ} {N : ℕ} (he : 0 < e) (hω : 1 ≤ ω) (hN : 16 ≤ N) (hT : N*e = T) (h16 : 16 ≤ T)
include he hω hN hT h16

def decay (e ω T : ℝ) := exp (-(eta e ω*T/4))

theorem decay_le : decay e ω T ≤ ((1+ω)^4)⁻¹ := by
  have hs := step_sinh e ω
  have hc := step_cosh e ω
  have h1 : 1+e*ω ≤ exp (step e ω) := by
    have h2 : 1 ≤ √(1+(e*ω/2)^2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg (e*ω/2)])
    have h3 : e*(2*ω*1) ≤ e*(2*ω*√(1+(e*ω/2)^2)) := by gcongr
    rw [← cosh_add_sinh]
    nlinarith [sq_nonneg (e*ω)]
  have hy : (1:ℝ) ≤ N/16 := (one_le_div (by norm_num)).mpr (by exact_mod_cast hN)
  have h4 : 1+ω ≤ exp (step e ω*(N/16)) := by
    calc 1+ω ≤ 1+(N/16)*(e*ω) := by
          have : (N/16:ℝ)*(e*ω) = T/16*ω := by rw [← hT]; ring
          rw [this]
          nlinarith
      _ ≤ (1+e*ω)^((N:ℝ)/16) := one_add_mul_self_le_rpow_one_add (by nlinarith) hy
      _ ≤ exp (step e ω)^((N:ℝ)/16) := rpow_le_rpow (by positivity) h1 (by positivity)
      _ = _ := (exp_mul _ _).symm
  have h5 : decay e ω T = (exp (step e ω*(N/16))^4)⁻¹ := by
    rw [decay,exp_neg,← exp_natCast_mul]
    congr 2
    rw [eta,← hT]
    push_cast
    field_simp
    ring
  rw [h5]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h4 4)

theorem decay_facts : 0 < decay e ω T ∧ decay e ω T ≤ 1/16 ∧ decay e ω T*ω^4 ≤ 1 := by
  have h := decay_le he hω hN hT h16
  have h1 : (2:ℝ)^4 ≤ (1+ω)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h2 : ω^4 ≤ (1+ω)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h3 : (0:ℝ) < (1+ω)^4 := by positivity
  refine ⟨exp_pos _,h.trans ?_,?_⟩
  · rw [inv_le_comm₀ h3 (by norm_num)]
    norm_num at h1 ⊢
    exact h1
  · calc _ ≤ ((1+ω)^4)⁻¹*(1+ω)^4 := mul_le_mul h h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ h3.ne'

theorem rest_eq {t : ℝ} (ht : 0 ≤ t) : rest e ω T t =
    (exp (-(eta e ω*(T-t))) + exp (-(eta e ω*(T+t))))/(amplitude e ω*(1-exp (-(T*eta e ω)))) := by
  have hA := amplitude_pos e (by linarith : 0 < ω)
  have hη := eta_pos he (by linarith : 0 < ω)
  have hD : 0 < 1-exp (-(T*eta e ω)) := sub_pos.mpr (exp_lt_one_iff.mpr (by
    have : 0 < T*eta e ω := mul_pos (by linarith) hη
    linarith))
  unfold rest loop line profile
  rw [abs_of_nonneg ht]
  have e1 : exp (-(eta e ω*(T+t))) = exp (-(eta e ω*t))*exp (-(T*eta e ω)) := by
    rw [← exp_add]; congr 1; ring
  rw [e1]
  generalize exp (-(T*eta e ω)) = E at hD ⊢
  generalize exp (-(eta e ω*t)) = F
  generalize exp (-(eta e ω*(T-t))) = H
  have hD' := hD.ne'
  have hA' := hA.ne'
  field_simp
  ring

/-- The denominator is at least one. -/
theorem denominator : 1 ≤ amplitude e ω*(1-exp (-(T*eta e ω))) := by
  obtain ⟨h1,h2,-⟩ := decay_facts he hω hN hT h16
  have hA := amplitude_le e (by linarith : 0 ≤ ω)
  have e1 : exp (-(T*eta e ω)) = decay e ω T^4 := by
    rw [decay,← exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : decay e ω T^4 ≤ 1/2 := (pow_le_pow_left₀ h1.le h2 4).trans (by norm_num)
  rw [e1]
  nlinarith

theorem rest_zero : 0 ≤ rest e ω T 0 ∧ rest e ω T 0 ≤ 2/ω^4 ∧
    (ω^2-1)*rest e ω T 0 ≤ 2/ω^4 := by
  obtain ⟨h1,h2,h3⟩ := decay_facts he hω hN hT h16
  have hd := denominator he hω hN hT h16
  have e1 : exp (-(eta e ω*T)) = decay e ω T^4 := by
    rw [decay,← exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : rest e ω T 0 = 2*decay e ω T^4/(amplitude e ω*(1-exp (-(T*eta e ω)))) := by
    rw [rest_eq he hω hN hT h16 le_rfl,sub_zero,add_zero,e1]; ring
  set z := decay e ω T
  have h4 : 0 ≤ rest e ω T 0 := by rw [e2]; positivity
  have h5 : rest e ω T 0 ≤ 2*z^4 := by rw [e2]; exact div_le_self (by positivity) hd
  have hω4 : 0 < ω^4 := by positivity
  have h6 : z ≤ 1/ω^4 := (le_div_iff₀ hω4).mpr h3
  have h7 : z^4 ≤ z*1 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_one₀ h1.le (h2.trans (by norm_num))) h1.le
  have h8 : ω^2*z ≤ 1 := by
    have : ω^2 ≤ ω^4 := pow_le_pow_right₀ hω (by norm_num)
    nlinarith
  refine ⟨h4,?_,?_⟩
  · calc _ ≤ 2*z^4 := h5
      _ ≤ 2*(1/ω^4) := by linarith
      _ = _ := by ring
  · calc _ ≤ ω^2*rest e ω T 0 := mul_le_mul_of_nonneg_right (by linarith) h4
      _ ≤ ω^2*(2*z^4) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2*(ω^2*z)*z^3 := by ring
      _ ≤ 2*1*z := by
        have h9 : z^3 ≤ z*1 := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ h1.le (h2.trans (by norm_num))) h1.le
        rw [mul_one] at h9
        gcongr
      _ ≤ 2*(1/ω^4) := by linarith
      _ = _ := by ring

theorem rest_step {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ T/2) :
    |rest e ω T t - rest e ω T 0| ≤ t/ω^4 := by
  obtain ⟨h1,h2,h3⟩ := decay_facts he hω hN hT h16
  have hd := denominator he hω hN hT h16
  have hη := eta_pos he (by linarith : 0 < ω)
  set η := eta e ω with hηd
  have e2 : rest e ω T t - rest e ω T 0 = exp (-(η*T))*(exp (η*t)+exp (-(η*t))-2)/
      (amplitude e ω*(1-exp (-(T*η)))) := by
    rw [rest_eq he hω hN hT h16 ht,rest_eq he hω hN hT h16 le_rfl,← sub_div,← hηd]
    congr 1
    rw [sub_zero,add_zero,show -(η*(T-t)) = -(η*T)+η*t by ring,
      show -(η*(T+t)) = -(η*T)+-(η*t) by ring,exp_add,exp_add]
    ring
  have h4 : 0 ≤ exp (η*t)+exp (-(η*t))-2 := by
    linarith [add_one_le_exp (η*t),add_one_le_exp (-(η*t))]
  have h5 : exp (η*t)+exp (-(η*t))-2 ≤ η*t*exp (η*t) := by
    have k1 : exp (-(η*t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have k2 := add_one_le_exp (-(η*t))
    have k3 : exp (-(η*t))*exp (η*t) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (η*t)]
  have h6 : exp (η*t) ≤ exp (η*T/2) := exp_le_exp.mpr (by nlinarith)
  have h7 : exp (-(η*T))*exp (η*T/2) = decay e ω T*decay e ω T := by
    rw [decay,← exp_add,← exp_add,← hηd]; congr 1; ring
  have h8 : η*decay e ω T ≤ 1 := by
    have k1 := add_one_le_exp (η*T/4)
    have k2 : decay e ω T*exp (η*T/4) = 1 := by rw [decay,← hηd,← exp_add]; simp
    have k3 : η ≤ η*T/4 := by nlinarith
    calc _ ≤ exp (η*T/4)*decay e ω T := mul_le_mul_of_nonneg_right (by linarith) h1.le
      _ = 1 := by rw [mul_comm]; exact k2
  have hω4 : 0 < ω^4 := by positivity
  have h9 : decay e ω T ≤ 1/ω^4 := (le_div_iff₀ hω4).mpr h3
  rw [e2,abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) hd).trans ?_
  calc _ ≤ exp (-(η*T))*(η*t*exp (η*T/2)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    _ = t*((η*decay e ω T)*decay e ω T) := by
        rw [show exp (-(η*T))*(η*t*exp (η*T/2)) = η*t*(exp (-(η*T))*exp (η*T/2)) by ring,h7]; ring
    _ ≤ t*(1*(1/ω^4)) := by gcongr
    _ = _ := by ring

end Bounds

end Ordered.Profile.Built.SlicesScalar
end
