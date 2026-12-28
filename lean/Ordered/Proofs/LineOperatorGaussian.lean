-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorMartingale
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Ordered.Proofs.SlabTransferEdge

/-! Section 22. One normalized Gaussian coordinate in the symmetric
or antisymmetric endpoint basis. A correlation r changes the two variances
from one to 1+r and 1-r, respectively. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Oscillator
open ProbabilityTheory Real
open scoped NNReal

def standard := gaussianReal 0 1
def shifted (a : ℝ) := gaussianReal 0 (1+a).toNNReal

instance : IsProbabilityMeasure standard := by unfold standard; infer_instance
instance (a : ℝ) : IsProbabilityMeasure (shifted a) := by unfold shifted; infer_instance

/-- Density of a normal of variance 1+a relative to a standard normal. -/
def ratio (a x : ℝ) := exp (-(log (1+a))/2 + a*x^2/(2*(1+a)))

theorem ratio_meas (a : ℝ) : Measurable (ratio a) := by unfold ratio; fun_prop
theorem ratio_pos (a x : ℝ) : 0 < ratio a x := exp_pos _

def logMoment (p a : ℝ) := ((1-p)*log (1+a) - log (1-(p-1)*a))/2

private theorem pdf_exp {s : ℝ} (hs : 0 < s) (x : ℝ) :
    gaussianPDFReal 0 s.toNNReal x =
      exp (-log (2*π)/2 - log s/2 - x^2/(2*s)) := by
  have h : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  apply Real.log_injOn_pos (gaussianPDFReal_pos _ _ _ h) (exp_pos _)
  rw [gaussianPDFReal, Real.coe_toNNReal _ hs.le, sub_zero, log_exp,
    log_mul (by positivity) (exp_pos _).ne', log_inv, log_sqrt (by positivity),
    log_mul (by positivity) hs.ne', log_exp]
  ring

/-- Raising the likelihood to a real power only changes the Gaussian
variance and a scalar factor, for all powers for which the variance exists. -/
private theorem power_pdf {a p : ℝ} (ha : 0 < 1+a) (hp : 0 < 1-(p-1)*a) (x : ℝ) :
    gaussianPDFReal 0 1 x * ratio a x ^ p = exp (logMoment p a) *
      gaussianPDFReal 0 ((1+a)/(1-(p-1)*a)).toNNReal x := by
  have h := pdf_exp (show (0:ℝ) < 1 by norm_num) x
  rw [Real.toNNReal_one,log_one] at h
  rw [h, pdf_exp (div_pos ha hp),ratio,← Real.exp_mul,← Real.exp_add,← Real.exp_add,
    log_div ha.ne' hp.ne',logMoment]
  congr 1
  field_simp
  ring

theorem density_eq {a : ℝ} (ha : 0 < 1+a) :
    shifted a = density standard (ratio a) := by
  have h : (1+a).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  rw [shifted,standard,density,gaussianReal_of_var_ne_zero _ h,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (ratio_meas a).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  have he := power_pdf ha (show 0 < 1-((1:ℝ)-1)*a by simp) x
  simp [logMoment] at he
  simp only [Pi.mul_apply,gaussianPDF,← he,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem moment {a p : ℝ} (ha : 0 < 1+a) (hp : 0 < 1-(p-1)*a) :
    Integrable (fun x => ratio a x ^ p) standard ∧
      (∫ x, ratio a x ^ p ∂standard) = exp (logMoment p a) := by
  have h : ((1+a)/(1-(p-1)*a)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos ha hp)).ne'
  rw [standard,gaussianReal_of_var_ne_zero _ one_ne_zero]
  have hu := measurable_gaussianPDF 0 1
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hu hf,
    integral_withDensity_eq_integral_toReal_smul hu hf]
  simp only [toReal_gaussianPDF,smul_eq_mul,power_pdf ha hp]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ h,mul_one]
  exact ⟨(integrable_gaussianPDFReal _ _).const_mul _,rfl⟩

/-- The two-coordinate moment in the paper, after orthogonal
diagonalization into the normalized sum and difference. -/
theorem pair_moment {r p : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hp : 1 ≤ p)
    (hpr : (p-1)*r < 1) :
    (∫ z : ℝ × ℝ, (ratio r z.1 * ratio (-r) z.2) ^ p ∂standard.prod standard) =
      (1-r^2) ^ ((1-p)/2) * (1-(p-1)^2*r^2) ^ (-(1:ℝ)/2) := by
  have h₁ : 0 < 1+r := by linarith
  have h₂ : 0 < 1+ -r := by linarith
  have h₃ : 0 < 1-(p-1)*r := by linarith
  have h₄ : 0 < 1-(p-1)* -r := by nlinarith
  simp_rw [Real.mul_rpow (ratio_pos _ _).le (ratio_pos _ _).le]
  rw [integral_prod_mul (fun x => ratio r x ^ p) (fun x => ratio (-r) x ^ p),
    (moment h₁ h₃).2,(moment h₂ h₄).2,
    show 1-r^2 = (1+r)*(1+ -r) by ring,
    show 1-(p-1)^2*r^2 = (1-(p-1)*r)*(1-(p-1)* -r) by ring,
    Real.rpow_def_of_pos (mul_pos h₁ h₂),Real.rpow_def_of_pos (mul_pos h₃ h₄),
    ← exp_add,← exp_add,log_mul h₁.ne' h₂.ne',log_mul h₃.ne' h₄.ne']
  unfold logMoment
  congr 1
  ring

private theorem log_lower {a c : ℝ} (hc : c < 1) (ha : -c ≤ a) :
    -log (1+a) ≤ -a + a^2 / (1-c) := by
  have h₀ : 0 < 1+a := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [log_inv] at h
  refine h.trans ?_
  calc
    _ = -a + a^2 / (1+a) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

def cost (p c : ℝ) := ((p-1)/(1-c) + (p-1)^2/(1-(p-1)*c))/2

theorem logMoment_le {a p c : ℝ} (hp : 1 < p) (hc : c < 1)
    (hpc : (p-1)*c < 1) (ha : |a| ≤ c) :
    logMoment p a ≤ cost p c * a^2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  have he := mul_le_mul_of_nonneg_left (log_lower hc h₁) (sub_nonneg.mpr hp.le)
  have hf := log_lower (a := -((p-1)*a)) hpc
    (neg_le_neg (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp.le)))
  rw [← sub_eq_add_neg] at hf
  unfold logMoment cost
  linear_combination he / 2 + hf / 2

/-- A summable family of signed variance shifts. For oscillator pairs,
these are the two signs of the same exponential correlation. -/
structure Spectrum where
  a : ℕ → ℝ
  c : ℝ
  lt : c < 1
  cap : ∀ k, |a k| ≤ c
  summable : Summable (fun k => a k ^ 2)

namespace Spectrum
variable (s : Spectrum)

def power := 2 + (1-s.c)/2

theorem two_lt : 2 < s.power := by unfold power; linarith [s.lt]

theorem margin : (s.power-1)*s.c < 1 := by
  unfold power
  nlinarith [s.lt, sq_nonneg (1-s.c)]

theorem variance (k : ℕ) : 0 < 1 + s.a k := by
  linarith [(abs_le.mp (s.cap k)).1,s.lt]

theorem admissible (k : ℕ) : 0 < 1 - (s.power-1)*s.a k := by
  have hp : 0 ≤ s.power-1 := by linarith [s.two_lt]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (s.cap k)).2 hp, s.margin]

def budget := exp (cost s.power s.c * ∑' k, s.a k ^ 2)

theorem product_le (n : ℕ) :
    (∏ k : Fin n, exp (logMoment s.power (s.a k.val))) ≤ s.budget := by
  have h₁ : 1 < s.power := by linarith [s.two_lt]
  have h₂ : 0 ≤ cost s.power s.c := by
    unfold cost
    exact div_nonneg (add_nonneg (div_nonneg (by linarith) (by linarith [s.lt]))
      (div_nonneg (sq_nonneg _) (by linarith [s.margin]))) (by norm_num)
  rw [← Real.exp_sum,budget,Real.exp_le_exp]
  refine (Finset.sum_le_sum (fun k _ => logMoment_le h₁ s.lt s.margin (s.cap k.val))).trans ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => s.a k ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (s.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)) h₂

end Spectrum
end Oscillator
end Ordered.LineOperator
end
