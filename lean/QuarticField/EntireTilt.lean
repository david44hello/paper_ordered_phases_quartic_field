-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Mass
public import QuarticField.Normal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mass
open Real ProbabilityTheory
variable {I : Type} [Fintype I] (p : Family I)

/-- Center by the mean energy at the base mass zero. This gives the
same quotient and a denominator at least one everywhere on the real axis. -/
def center (x : I → ℝ) := expected p 0 - energy p x

def den (t : ℝ) := exp (log (Z p t) - log (Z p 0) + t * expected p 0)

def denominator := complexMGF (center p) (prob p 0).toMeasure

def numerator (F : (I → ℝ) → ℝ) :=
  complexMGF (center p) ((prob p 0).toMeasure.withDensity (fun x => ENNReal.ofReal (F x)))

theorem den_pos (t : ℝ) : 0 < den p t := exp_pos _

theorem lower (t : ℝ) : 1 ≤ den p t := by
  rw [den, one_le_exp_iff]
  unfold expected
  linarith only [log_increment p 0 t]

theorem upper (t : ℝ) : den p t ≤ exp (t*(expected p 0 - expected p t)) := by
  rw [den, exp_le_exp]
  unfold expected
  linarith only [log_increment p t 0]

theorem factor (t : ℝ) (x : I → ℝ) :
    exp (t*center p x) = den p t * ratio p 0 t x := by
  rw [← exp_log (ratio_pos p 0 t x), den, ← exp_add, log_ratio]
  unfold center
  congr 1
  ring

theorem exponential_integrable (t : ℝ) :
    Integrable (fun x => exp (t*center p x)) (prob p 0).toMeasure := by
  simp_rw [factor]
  exact (ratio_integrable p 0 t).const_mul _

theorem denominator_real (t : ℝ) : denominator p t = (den p t : ℂ) := by
  rw [denominator, complexMGF_ofReal, mgf]
  simp_rw [factor, integral_const_mul, int_one, mul_one]

theorem denominator_entire : Differentiable ℂ (denominator p) := by
  have h : integrableExpSet (center p) (prob p 0).toMeasure = Set.univ :=
    Set.eq_univ_of_forall (exponential_integrable p)
  exact fun z => (analyticAt_complexMGF (z := z) (X := center p) (μ := (prob p 0).toMeasure)
    (by rw [h, interior_univ]; trivial)).differentiableAt

theorem denominator_bound (z : ℂ) : ‖denominator p z‖ ≤ den p z.re := by
  refine norm_complexMGF_le_mgf.trans_eq ?_
  rw [mgf]
  simp_rw [factor, integral_const_mul, int_one, mul_one]

variable {F : (I → ℝ) → ℝ} {B : ℝ}

theorem numerator_entire (hf : Measurable F) (hb : ∀ x, F x ∈ Set.Icc (0:ℝ) B) :
    Differentiable ℂ (numerator p F) := by
  let μ := (prob p 0).toMeasure.withDensity (fun x => ENNReal.ofReal (F x))
  have h : integrableExpSet (center p) μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x => exp (t*center p x)) μ
    unfold μ
    rw [integrable_withDensity_iff_integrable_smul'
      hf.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hb _).1, smul_eq_mul]
    exact (exponential_integrable p t).bdd_mul hf.aestronglyMeasurable
      (c := B) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)
  exact fun z => (analyticAt_complexMGF (z := z) (X := center p) (μ := μ)
    (by rw [h,interior_univ]; trivial)).differentiableAt

theorem weighted_mgf (hf : Measurable F) (hn : ∀ x, 0 ≤ F x) (t : ℝ) :
    mgf (center p) ((prob p 0).toMeasure.withDensity (fun x => ENNReal.ofReal (F x))) t =
      den p t * ∫ x, F x ∂(prob p t).toMeasure := by
  rw [mgf, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (by simp),
    ← int_ratio p 0 t, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hn x), smul_eq_mul, factor]; ring)

theorem numerator_bound (hf : Measurable F) (hb : ∀ x, F x ∈ Set.Icc (0:ℝ) B) (z : ℂ) :
    ‖numerator p F z‖ ≤ den p z.re * B := by
  refine norm_complexMGF_le_mgf.trans ?_
  rw [weighted_mgf p hf (fun x => (hb x).1)]
  have h : (∫ x, F x ∂(prob p z.re).toMeasure) ≤ B := by
    have hz := integral_mono_of_nonneg (μ := (prob p z.re).toMeasure)
      (f := F) (ae_of_all _ fun x => (hb x).1) (integrable_const B)
      (ae_of_all _ fun x => (hb x).2)
    simpa using hz
  exact mul_le_mul_of_nonneg_left h (den_pos _ _).le

theorem quotient (hf : Measurable F) (hn : ∀ x, 0 ≤ F x) (t : ℝ) :
    numerator p F t / denominator p t = ((∫ x, F x ∂(prob p t).toMeasure : ℝ) : ℂ) := by
  rw [denominator_real, numerator, complexMGF_ofReal, weighted_mgf p hf hn, Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (den_pos p t).ne')]

end Mass

end QuarticField
end
