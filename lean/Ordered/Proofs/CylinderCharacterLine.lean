-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCharacter
public import Ordered.Proofs.CylinderModes

/-! Calculate the transform of the line Green function by splitting at time zero. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Spectrum

variable {ω ξ t : ℝ} {f g : ℝ → ℝ}

open Singular

theorem line_int (hω : 0 < ω) : Integrable (lineGreenKernel ω) :=
  (integrable_and_integral_exp_mul_abs (-ω) (neg_neg_of_pos hω)).1.div_const _

theorem line_coef (hω : 0 < ω) (ξ : ℝ) :
    ((ω:ℂ)^2 + (ξ:ℂ)^2) * coef (lineGreenKernel ω) ξ = 1 := by
  let F : ℝ → ℂ := fun t => (lineGreenKernel ω t:ℂ) * wave ξ t
  let a : ℂ := ω + ξ * Complex.I
  let b : ℂ := -ω + ξ * Complex.I
  have ha : 0 < a.re := by simpa [a] using hω
  have hb : b.re < 0 := by simpa [b] using hω
  have hl : EqOn F (fun t => Complex.exp (a * t) / (2*ω)) (Iic (0:ℝ)) := by
    intro t ht
    simp only [F,wave,a,lineGreenKernel,abs_of_nonpos (show t ≤ 0 from ht),
      Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    rw [div_mul_eq_mul_div,← Complex.exp_add]
    congr 2
    ring
  have hr : EqOn F (fun t => Complex.exp (b * t) / (2*ω)) (Ioi (0:ℝ)) := by
    intro t ht
    simp only [F,wave,b,lineGreenKernel,abs_of_pos (show 0 < t from ht),
      Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    rw [div_mul_eq_mul_div,← Complex.exp_add]
    congr 2
    ring
  have he : coef (lineGreenKernel ω) ξ = 1/a/(2*ω) + (-1)/b/(2*ω) := by
    change (∫ t, F t) = _
    have hi : Integrable F := prod_int (line_int hω) ξ
    rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi,compl_Iic,
      setIntegral_congr_fun measurableSet_Iic hl,setIntegral_congr_fun measurableSet_Ioi hr,
      integral_div,integral_div,integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hb]
    simp
  have ha' : a ≠ 0 := fun h => by rw [h,Complex.zero_re] at ha; exact (lt_irrefl _ ha)
  have hb' : b ≠ 0 := fun h => by rw [h,Complex.zero_re] at hb; exact (lt_irrefl _ hb)
  have ho : (ω:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hm : (ω:ℂ)^2 + (ξ:ℂ)^2 = -(a*b) := by
    unfold a b
    linear_combination (ξ:ℂ)^2 * Complex.I_sq
  rw [he,hm]
  field_simp
  unfold a b
  ring

theorem shifted (hω : 0 < ω) (ξ t a : ℝ) :
    ((ω:ℂ)^2 + (ξ:ℂ)^2) * coef (fun s => lineGreenKernel ω (s-t) * a) ξ =
      (a:ℂ) * wave ξ t := by
  have he : coef (fun s => lineGreenKernel ω (s-t) * a) ξ =
      coef (lineGreenKernel ω) ξ * ((a:ℂ) * wave ξ t) := by
    unfold coef
    rw [← integral_mul_const,← integral_sub_right_eq_self
      (fun s => (lineGreenKernel ω s:ℂ) * wave ξ s * ((a:ℂ) * wave ξ t)) t]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have hw : wave ξ s = wave ξ (s-t) * wave ξ t := by
      rw [wave,wave,wave,← Complex.exp_add,Complex.ofReal_sub]
      congr 1
      ring
    dsimp only
    rw [hw,Complex.ofReal_mul]
    ring
  rw [he,← mul_assoc,line_coef hω,one_mul]

end Ordered.FiniteParts.Flux.Spectrum
end
