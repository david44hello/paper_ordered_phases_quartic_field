-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeCovariance

/-! The sum of all time images except the central one on a single spatial mode. Its increment in time is bounded by its value at half a period, and at time zero it decays with the fourth power of the frequency. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Longitude

def evenMode (e T w t : ℝ) :=
  2 * exp (-(eta e w * T)) * cosh (eta e w * t) / (amplitude e w * (1 - exp (-(eta e w * T))))

theorem evenMode_even (e T w t : ℝ) : evenMode e T w (-t) = evenMode e T w t := by
  unfold evenMode
  rw [mul_neg,cosh_neg]

theorem evenMode_abs (e T w t : ℝ) : evenMode e T w |t| = evenMode e T w t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact evenMode_even ..

section
variable {e T w : ℝ} (he : 0 < e) (hT : 0 < T) (hw : 0 < w)
include he hT hw

theorem evenMode_den : 0 < amplitude e w * (1 - exp (-(eta e w * T))) :=
  mul_pos (amplitude_pos e hw) (sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (eta_pos he hw) hT))))

theorem evenMode_nonneg (t : ℝ) : 0 ≤ evenMode e T w t :=
  div_nonneg (mul_nonneg (by positivity) (cosh_pos _).le) (evenMode_den he hT hw).le

theorem evenMode_sum_nonneg {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ T) :
    HasSum (fun j : ℤ => if j = 0 then 0 else line e w (t + j*T)) (evenMode e T w t) := by
  have h := (hasSum_images (amplitude e w) (eta_pos he hw) hT ⟨h0,ht⟩).sub
    (hasSum_ite_eq (0:ℤ) (line e w t))
  convert h using 1
  · funext j
    by_cases hj : j = 0
    · subst hj; simp [line]
    · simp [hj,line]
  · have hA := (amplitude_pos e hw).ne'
    have hE := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (eta_pos he hw) hT)))).ne'
    unfold evenMode loop line profile
    rw [abs_of_nonneg h0,cosh_eq,mul_comm T,show -(eta e w * (T-t)) = -(eta e w*T) + eta e w*t by ring,
      exp_add]
    field_simp
    ring

theorem evenMode_sum {t : ℝ} (ht : |t| ≤ T) :
    HasSum (fun j : ℤ => if j = 0 then 0 else line e w (t + j*T)) (evenMode e T w t) := by
  rcases le_total 0 t with h0 | h0
  · exact evenMode_sum_nonneg he hT hw h0 (by rwa [abs_of_nonneg h0] at ht)
  · have h := evenMode_sum_nonneg he hT hw (neg_nonneg.mpr h0) (by rwa [abs_of_nonpos h0] at ht)
    rw [evenMode_even,← (Equiv.neg ℤ).hasSum_iff] at h
    refine h.congr_fun fun j => ?_
    simp only [Function.comp_apply,Equiv.neg_apply,neg_eq_zero]
    split_ifs with hj
    · rfl
    · rw [← line_even e w (t + j*T)]
      congr 1
      push_cast
      ring

end

theorem evenMode_step {e w : ℝ} {N : ℕ} (he : 0 < e) (hN : 2 ≤ N) (hw : 0 < w) {k k' : ℤ}
    (hk : 2*|k| ≤ N) (hk' : |k'| = ((N/2 : ℕ) : ℤ)) :
    |evenMode e (N*e) w (k*e) - evenMode e (N*e) w 0| ≤
      8/(N*e) * |(k:ℝ)*e| * evenMode e (N*e) w (k'*e) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : 0 < N*e := by positivity
  have hD := evenMode_den he hT hw
  have hv := eta_pos he hw
  rw [← evenMode_abs e _ w (k*e),← evenMode_abs e _ w (k'*e)]
  have ht : |(k:ℝ)*e| = (|k|:ℤ)*e := by rw [abs_mul,abs_of_pos he,Int.cast_abs]
  have ht' : |(k':ℝ)*e| = ((N/2:ℕ):ℝ)*e := by
    rw [abs_mul,abs_of_pos he,← Int.cast_abs,hk',Int.cast_natCast]
  rw [ht,ht']
  let t := ((|k|:ℤ):ℝ)*e
  let u := ((N/2:ℕ):ℝ)*e
  let v := eta e w
  have ht0 : 0 ≤ t := mul_nonneg (by exact_mod_cast abs_nonneg k) he.le
  have hku : ((|k|:ℤ):ℝ) ≤ ((N/2:ℕ):ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr (by omega : |k| ≤ ((N/2:ℕ):ℤ))
    rwa [Int.cast_natCast] at h
  have htu : t ≤ u := mul_le_mul_of_nonneg_right hku he.le
  have hu : N*e - e ≤ 2*u := by
    have h : (N:ℝ) - 1 ≤ 2*((N/2:ℕ):ℝ) := by
      have h1 : N ≤ 2*(N/2)+1 := by omega
      have h2 : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast h1
      linarith
    calc
      _ = ((N:ℝ)-1)*e := by ring
      _ ≤ 2*((N/2:ℕ):ℝ)*e := mul_le_mul_of_nonneg_right h he.le
      _ = _ := by ring
  have key : cosh (v*t) - 1 ≤ 8/(N*e)*t*cosh (v*u) := by
    have hc := cosh_pos (v*u)
    rcases le_or_gt (N*e) (4*t) with h | h
    · have h1 : cosh (v*t) ≤ cosh (v*u) := by
        rw [cosh_le_cosh,abs_of_nonneg (by positivity),abs_of_nonneg (mul_nonneg hv.le (ht0.trans htu))]
        exact mul_le_mul_of_nonneg_left htu hv.le
      have h2 : 1 ≤ 8/(N*e)*t := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hT]
        linarith
      nlinarith
    · rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      have hk1 : (1:ℝ) ≤ ((|k|:ℤ):ℝ) := by
        have : 0 < |k| := by
          have := pos_of_mul_pos_left h0 he.le
          exact_mod_cast this
        exact_mod_cast this
      have het : e ≤ t := le_mul_of_one_le_left he.le hk1
      have hgap : N*e/8 ≤ u - t := by linarith
      have h1 : cosh (v*t) - 1 ≤ v*t*exp (v*t)/2 := by
        have h2 := add_one_le_exp (-(v*t))
        have h3 : exp (-(v*t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos hv h0])
        have h4 := mul_le_mul_of_nonneg_right h2 (exp_pos (v*t)).le
        rw [← exp_add,neg_add_cancel,exp_zero] at h4
        rw [cosh_eq]
        linarith
      have h5 : exp (v*u)/2 ≤ cosh (v*u) := by
        rw [cosh_eq]; linarith [exp_pos (-(v*u))]
      have h6 : v ≤ 8/(N*e)*exp (v*(u-t)) := by
        have h7 := add_one_le_exp (v*(N*e/8))
        have h8 : exp (v*(N*e/8)) ≤ exp (v*(u-t)) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgap hv.le)
        rw [div_mul_eq_mul_div,le_div_iff₀ hT]
        linarith
      have h9 : exp (v*(u-t)) * exp (v*t) = exp (v*u) := by rw [← exp_add]; congr 1; ring
      calc
        _ ≤ v*t*exp (v*t)/2 := h1
        _ ≤ (8/(N*e)*exp (v*(u-t)))*t*exp (v*t)/2 := by gcongr
        _ = 8/(N*e)*t*((exp (v*(u-t))*exp (v*t))/2) := by ring
        _ ≤ _ := by rw [h9]; exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hd : evenMode e (N*e) w t - evenMode e (N*e) w 0 =
      2*exp (-(v*(N*e)))*(cosh (v*t)-1)/(amplitude e w*(1-exp (-(v*(N*e))))) := by
    unfold evenMode
    rw [mul_zero,cosh_zero]
    ring
  change |evenMode e (N*e) w t - evenMode e (N*e) w 0| ≤ 8/(N*e)*t*evenMode e (N*e) w u
  have h1 := one_le_cosh (v*t)
  rw [hd,abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) hD.le)]
  unfold evenMode
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hD.le
  calc
    _ ≤ 2*exp (-(v*(N*e)))*(8/(N*e)*t*cosh (v*u)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

theorem evenMode_binomial {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    1 + N*x + (N:ℝ)*(N-1)/2*x^2 ≤ (1+x)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith)
    refine le_trans ?_ h
    have h2 : 0 ≤ (N:ℝ)*(N-1)/2*x^3 := by
      rcases N with _ | N
      · simp
      · push_cast
        rw [add_sub_cancel_right]
        positivity
    push_cast
    nlinarith

theorem evenMode_zero {e w : ℝ} {N : ℕ} (he : 0 < e) (hN : 2 ≤ N) (hw : 1 ≤ w) (hT : 1 ≤ N*e) :
    w^4 * evenMode e (N*e) w 0 ≤ 512 := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hw0 : 0 < w := by linarith
  let x := e*w/2
  have hx : 0 < x := by positivity
  let s := (1+x)^N
  have hs := evenMode_binomial hx.le N
  have hNx : N*x = N*e*w/2 := by simp only [x]; ring
  have hs1 : 1 + N*x ≤ s := by
    refine le_trans ?_ hs
    have : 0 ≤ (N:ℝ)*(N-1)/2*x^2 := by
      have : (0:ℝ) ≤ N-1 := by linarith
      positivity
    linarith
  have hs2 : (N*x)^2/4 ≤ s := by
    refine le_trans ?_ hs
    have h1 : (N*x)^2/4 ≤ (N:ℝ)*(N-1)/2*x^2 := by
      have h2 : (N:ℝ)^2/4 ≤ (N:ℝ)*(N-1)/2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
      calc
        _ = (N:ℝ)^2/4*x^2 := by ring
        _ ≤ _ := h3
    have : 0 ≤ N*x := by positivity
    linarith
  have hE : s^2 ≤ exp (eta e w*(N*e)) := by
    have h1 : eta e w*(N*e) = ((2*N:ℕ):ℝ)*arsinh x := by
      rw [show eta e w*(N*e) = N*(eta e w*e) by ring,eta_mul he,step]
      push_cast
      ring
    rw [h1,exp_natCast_mul,exp_arsinh,← pow_mul,mul_comm N 2]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h2 : 1 ≤ √(1+x^2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
    linarith
  let E := exp (-(eta e w*(N*e)))
  have hE0 : 0 < E := exp_pos _
  have hp : 0 < N*x := by positivity
  have hs0 : 0 < s := by linarith
  have hE1 : E*s^2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hE hE0.le
    rwa [← exp_add,neg_add_cancel,exp_zero] at h
  have hw1 : 1 ≤ N*e*w := one_le_mul_of_one_le_of_one_le hT hw
  have hhalf : E ≤ 1/2 := by
    have h1 : 2 ≤ s^2 := by nlinarith
    nlinarith
  have hfour : E*w^4 ≤ 256 := by
    have h1 : (w/4)^2 ≤ s := by
      refine le_trans ?_ hs2
      rw [hNx]
      have h2 : w ≤ N*e*w := le_mul_of_one_le_left hw0.le hT
      nlinarith
    have h3 : (w/4)^4 ≤ s^2 := by
      calc
        _ = ((w/4)^2)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
    have h4 := (mul_le_mul_of_nonneg_left h3 hE0.le).trans hE1
    linarith [show E*(w/4)^4 = E*w^4/256 by ring]
  have hA : 2 ≤ amplitude e w := by linarith [amplitude_le e hw0.le]
  have hD : 1 ≤ amplitude e w*(1-E) := by nlinarith
  unfold evenMode
  rw [mul_zero,cosh_zero,mul_one,← mul_div_assoc,div_le_iff₀ (by change 0 < amplitude e w*(1-E); linarith)]
  change w^4*(2*E) ≤ 512*(amplitude e w*(1-E))
  linarith

end Ordered.Longitude
end
