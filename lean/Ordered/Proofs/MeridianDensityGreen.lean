-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityPropagation
public import Ordered.Proofs.MeridianDensityFourier
public import Ordered.Proofs.PressureReflection

/-! Section 22. The scalar periodic Green kernel of meridional reflection. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Scalar image sum, including exactly the normalization of Pressure.green. -/
def resolvent (a : ℝ) (z : ℂ) := (prefactor a : ℂ) * images a z

theorem resolvent_green {ι : Type} (a : ℝ) (z w : ι → ℂ) (i j : ι) :
    green a z w i j = w i * conj (w j) * resolvent a (z i + conj (z j)) := by
  simp only [green, Matrix.smul_apply, Matrix.of_apply, Complex.star_def, Complex.real_smul,
    resolvent]
  ring

variable {a : ℝ}

theorem wave_sub_period (k : ℤ) (t : ℝ) :
    wave k (↑(2 * π - t : ℝ)) = wave (-k) t := by
  unfold wave
  push_cast
  rw [show (2 * (π:ℂ) - t) * k * Complex.I =
    k * (2 * π * Complex.I) + (t:ℂ) * (-k) * Complex.I by ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem pole_ne (ha : 0 < a) (k : ℤ) : (a:ℂ) - k * Complex.I ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  exact ha.ne' h'

theorem forward_integral (ha : 0 < a) (k : ℤ) :
    (∫ t in (0:ℝ)..2*π, wave k t * Complex.exp (-(a:ℂ) * t)) =
      (1 - (Real.exp (-2*π*a) : ℂ)) / ((a:ℂ) - k * Complex.I) := by
  let c := -((a:ℂ) - k * Complex.I)
  have hc : c ≠ 0 := neg_ne_zero.mpr (pole_ne ha k)
  have e (t : ℝ) : wave k t * Complex.exp (-(a:ℂ) * t) = Complex.exp (c * t) := by
    rw [wave, ← Complex.exp_add]
    congr 1
    unfold c
    ring
  simp_rw [e]
  rw [integral_exp_mul_complex hc]
  have hp : Complex.exp (c * (↑(2 * π : ℝ))) = (Real.exp (-2 * π * a) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    rw [show c * (2 * (π:ℂ)) = -2 * π * a + k * (2 * π * Complex.I) by
      unfold c; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hp, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  unfold c
  rw [div_neg,← neg_div,neg_sub]

theorem reflected_integral (ha : 0 < a) (k : ℤ) :
    (∫ t in (0:ℝ)..2*π, wave k t * Complex.exp (-(a:ℂ) * (2*π - t))) =
      (1 - (Real.exp (-2*π*a) : ℂ)) / ((a:ℂ) + k * Complex.I) := by
  have e (t : ℝ) :
      wave k t * Complex.exp (-(a:ℂ) * (2*π - t)) =
        wave (-k) (↑(2*π-t:ℝ)) * Complex.exp (-(a:ℂ) * (↑(2*π-t:ℝ))) := by
    rw [wave_sub_period,neg_neg]
    push_cast
    rfl
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => wave (-k) t * Complex.exp (-(a:ℂ) * t)), sub_self,sub_zero,
    forward_integral ha, Int.cast_neg, neg_mul (k:ℂ), sub_neg_eq_add]

theorem images_integral (ha : 0 < a) (k : ℤ) :
    (∫ t in (0:ℝ)..2*π, wave k t * resolvent a t) =
      (((a:ℂ)^2 + (k:ℂ)^2)⁻¹) := by
  have h₁ : Continuous (fun t : ℝ => wave k t * Complex.exp (-(a:ℂ) * t)) := by
    unfold wave; fun_prop
  have h₂ : Continuous (fun t : ℝ => wave k t * Complex.exp (-(a:ℂ) * (2*π - t))) := by
    unfold wave; fun_prop
  simp only [resolvent,images,mul_left_comm (wave k _) (prefactor a : ℂ), mul_add (wave k _)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    forward_integral ha, reflected_integral ha]
  have hp : 1 - Real.exp (-2*π*a) ≠ 0 := ne_of_gt (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ha])))
  have hp' : 1 - (Real.exp (-2*π*a) : ℂ) ≠ 0 := by exact_mod_cast hp
  have hp₁ := pole_ne ha k
  have hp₂ : (a:ℂ) + k * Complex.I ≠ 0 := by
    simpa only [Int.cast_neg,neg_mul,sub_neg_eq_add] using pole_ne ha (-k)
  have hz : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he : (a:ℂ)^2 + (k:ℂ)^2 = (a - k * Complex.I) * (a + k * Complex.I) := by
    rw [mul_comm (_ - _) (_ + _), ← sq_sub_sq, mul_pow,Complex.I_sq]
    ring
  rw [he, prefactor, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  generalize 1 - (Real.exp (-2*π*a) : ℂ) = r at hp' ⊢
  field_simp [hp', hp₁, hp₂,hz]
  ring

/-- The resolvent of -∂² + a² on the circle has the usual Fourier
coefficients. The factor 1/(2π) belongs to normalized Fourier analysis. -/
theorem resolvent_coeff (ha : 0 < a) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t => resolvent a t) k =
      (2*π)⁻¹ • ((a:ℂ)^2 + (k:ℂ)^2)⁻¹ := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div]
  change (2*π)⁻¹ • (∫ t in (0:ℝ)..2*π,
    AddCircle.fourier (-k) (t : Angular.Angle) • resolvent a t) = _
  simp_rw [wave_on_circle, smul_eq_mul, images_integral ha, Int.cast_neg, neg_sq]

theorem resolvent_cont (a : ℝ) : Continuous (fun t : ℝ => resolvent a t) := by
  unfold resolvent images
  fun_prop

theorem resolvent_nonneg (ha : 0 < a) (t : ℝ) :
    ‖resolvent a t‖ = (resolvent a t).re := by
  let r := prefactor a * (Real.exp (-a*t) + Real.exp (-a*(2*π-t)))
  have hr : 0 ≤ r := mul_nonneg (prefactor_pos ha).le (by positivity)
  have e : resolvent a t = (r:ℂ) := by
    unfold r resolvent images
    push_cast
    rfl
  rw [e, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem resolvent_mass (ha : 0 < a) :
    (∫ t in Ioc (0:ℝ) (2*π), ‖resolvent a t‖) = (a^2)⁻¹ := by
  have h := images_integral ha 0
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
  simp only [wave, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
  have hi : IntegrableOn (fun t : ℝ => resolvent a t) (Ioc 0 (2*π)) :=
    (resolvent_cont a).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp_rw [resolvent_nonneg ha]
  refine (integral_re hi).trans ?_
  change (∫ t in Ioc (0:ℝ) (2*π), resolvent a t).re = _
  rw [h,← Complex.ofReal_pow, ← Complex.ofReal_inv,Complex.ofReal_re]

end Ordered.MeridianDensity
end
