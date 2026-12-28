-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityGreen

/-! Section 22. Absolute convergence and analytic continuation of the image formula. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real

/-- A scalar eigenbranch in the time-frequency representation. The weight
includes the time phase, two ring factors and any Fourier normalization. -/
structure Branch where
  a : ℝ → ℝ
  w : ℝ → ℂ
  ma : Measurable a
  mw : Measurable w
  r : ℝ
  pos : 0 < r
  lower : ∀ ξ, r ≤ a ξ
  envelope : Integrable (fun ξ => ‖w ξ‖ * (a ξ ^ 2)⁻¹)

/-- The frequency lower bound in Section 22 gives the L¹ envelope. -/
def Branch.ofBounds (a : ℝ → ℝ) (w : ℝ → ℂ) (ma : Measurable a) (mw : Measurable w)
    {r C : ℝ} (hr : 0 < r)
    (ha : ∀ ξ, r * Real.sqrt (1 + ξ^2) ≤ a ξ) (hw : ∀ ξ, ‖w ξ‖ ≤ C) : Branch where
  a := a
  w := w
  ma := ma
  mw := mw
  r := r
  pos := hr
  lower ξ := (le_mul_of_one_le_right hr.le
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ξ)))).trans (ha ξ)
  envelope := by
    refine (integrable_inv_one_add_sq.const_mul (C * (r^2)⁻¹)).mono'
      (mw.norm.mul ((ma.pow_const 2).inv)).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),mul_assoc, ← mul_inv]
    have h : r ^ 2 * (1 + ξ ^ 2) ≤ a ξ ^ 2 := by
      simpa only [mul_pow,Real.sq_sqrt (show 0 ≤ 1 + ξ ^ 2 by positivity)] using
        pow_le_pow_left₀ (by positivity) (ha ξ) 2
    exact mul_le_mul (hw ξ) (inv_anti₀ (by positivity) h) (by positivity) ((norm_nonneg _).trans (hw ξ))

/-- The scalar transform is evaluated in the open slab 0 < Re z < 2π. -/
def slab := {z : ℂ | 0 < z.re ∧ z.re < 2 * π}

theorem slab_open : IsOpen slab :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem exp_est {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) :
    Real.exp (-x * δ) ≤ (2/δ) ^ 2 * (x^2)⁻¹ := by
  have h : (x*δ/2)^2 ≤ Real.exp (x*δ) := by
    have h₁ : x * δ / 2 ≤ Real.exp (x * δ / 2) := by
      linarith [Real.add_one_le_exp (x*δ/2)]
    refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq ?_
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [neg_mul, Real.exp_neg]
  have h' := inv_anti₀ (by positivity) h
  refine h'.trans_eq ?_
  field_simp

namespace Branch
variable (F : Branch)

theorem positive (ξ : ℝ) : 0 < F.a ξ := F.pos.trans_le (F.lower ξ)

theorem pref_ineq {a r : ℝ} (hr : 0 < r) (hl : r ≤ a) :
    prefactor (a) ≤ prefactor r ∧
      a * prefactor (a) ≤ r * prefactor r := by
  have hx := hr.trans_le hl
  have h₁ : 0 < 1 - Real.exp (-2*π*r) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos hr]))
  have h₂ : 1 - Real.exp (-2*π*r) ≤ 1 - Real.exp (-2*π*a) := by
    apply sub_le_sub_left
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hl (by have := Real.pi_pos; nlinarith)
  have h₃ := h₁.trans_le h₂
  constructor
  · apply inv_anti₀ (by positivity : 0 < 2 * r * (1 - Real.exp (-2*π*r)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) h₂ h₁.le
      (by positivity)
  · unfold prefactor
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * a * r by positivity) using 1 <;> ring

theorem pref_le (ξ : ℝ) :
    prefactor (F.a ξ) ≤ prefactor F.r ∧
      F.a ξ * prefactor (F.a ξ) ≤ F.r * prefactor F.r :=
  pref_ineq F.pos (F.lower ξ)

def term (z : ℂ) (ξ : ℝ) :=
  F.w ξ * (prefactor (F.a ξ) : ℂ) * Complex.exp (-(F.a ξ : ℂ) * z)

def derivTerm (z : ℂ) (ξ : ℝ) :=
  F.term z ξ * (-(F.a ξ : ℂ))

theorem measurable_term (z : ℂ) : Measurable (F.term z) := by
  have hma := F.ma
  have hmw := F.mw
  unfold term prefactor
  fun_prop

theorem measurable_derivTerm (z : ℂ) : Measurable (F.derivTerm z) :=
  (F.measurable_term z).mul F.ma.complex_ofReal.neg

theorem term_deriv (z : ℂ) (ξ : ℝ) : HasDerivAt (fun z => F.term z ξ) (F.derivTerm z ξ) z := by
  have h := ((hasDerivAt_id' z).const_mul (-(F.a ξ : ℂ))).cexp
  simpa only [term,derivTerm,mul_one,mul_assoc] using
    h.const_mul (F.w ξ * (prefactor (F.a ξ) : ℂ))

theorem estimates_of_lower {a r : ℝ} {w : ℂ} (h0 : 0 < r) (hl : r ≤ a) {z : ℂ} {δ : ℝ} (hd : 0 < δ) (hz : δ ≤ z.re) :
    ‖w * (prefactor a : ℂ) * Complex.exp (-(a:ℂ) * z)‖ ≤ ‖w‖ * (a ^ 2)⁻¹ * (prefactor r * (2/δ) ^ 2) ∧
    ‖w * (prefactor a : ℂ) * Complex.exp (-(a:ℂ) * z) * (-(a:ℂ))‖ ≤ ‖w‖ * (a ^ 2)⁻¹ * (r * prefactor r * (2/δ) ^ 2) := by
  have hx := h0.trans_le hl
  have hp := prefactor_pos hx
  have hr := prefactor_pos h0
  have he : ‖Complex.exp (-(a : ℂ) * z)‖ ≤ (2/δ)^2 * (a ^ 2)⁻¹ := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re,Complex.ofReal_re,
      Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz
      (neg_nonpos.mpr hx.le))).trans (exp_est hx hd)
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hx, abs_of_pos hp]
  constructor
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (pref_ineq h0 hl).1 (norm_nonneg (w)))
      he (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [mul_right_comm _ _ (a),mul_assoc ‖w‖,mul_comm (prefactor _)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pref_ineq h0 hl).2 (norm_nonneg (w)))
      he (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem estimates {z : ℂ} {δ : ℝ} (hd : 0 < δ) (hz : δ ≤ z.re) (ξ : ℝ) :
    ‖F.term z ξ‖ ≤ ‖F.w ξ‖ * (F.a ξ ^ 2)⁻¹ * (prefactor F.r * (2/δ) ^ 2) ∧
    ‖F.derivTerm z ξ‖ ≤ ‖F.w ξ‖ * (F.a ξ ^ 2)⁻¹ * (F.r * prefactor F.r * (2/δ) ^ 2) :=
  estimates_of_lower F.pos (F.lower ξ) hd hz

theorem term_int {z : ℂ} (hz : 0 < z.re) : Integrable (F.term z) :=
  (F.envelope.mul_const _).mono' (F.measurable_term z).aestronglyMeasurable
    (ae_of_all _ fun ξ => (F.estimates hz le_rfl ξ).1)

def laplace (z : ℂ) := ∫ ξ, F.term z ξ

theorem laplace_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ F.laplace z := by
  let δ := z.re / 2
  have hd := half_pos hz
  have hs : {x : ℂ | δ < x.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F.term)
    (F' := F.derivTerm) hs (Eventually.of_forall fun t => (F.measurable_term t).aestronglyMeasurable)
    (F.term_int hz) (F.measurable_derivTerm z).aestronglyMeasurable
    (ae_of_all _ fun ξ t ht => (F.estimates hd (le_of_lt ht) ξ).2)
    (F.envelope.mul_const (F.r * prefactor F.r * (2/δ)^2))
    (ae_of_all _ fun ξ t _ => F.term_deriv t ξ)
  exact h.2.differentiableAt

def image (z : ℂ) := ∫ ξ, F.w ξ * resolvent (F.a ξ) z

theorem image_split {z : ℂ} (hz : z ∈ slab) :
    F.image z = F.laplace z + F.laplace (2 * π - z) := by
  have hp : 0 < ((2:ℂ) * π - z).re := by
    simpa using sub_pos.mpr hz.2
  rw [image,laplace,laplace,← integral_add (F.term_int hz.1) (F.term_int hp)]
  exact integral_congr_ae (ae_of_all _ fun ξ => by unfold term resolvent images; ring)

theorem image_analytic : AnalyticOnNhd ℂ F.image slab := by
  apply DifferentiableOn.analyticOnNhd _ slab_open
  refine DifferentiableOn.congr
    (f := fun z : ℂ => F.laplace z + F.laplace (2 * π - z)) ?_ (fun z hz => F.image_split hz)
  intro z hz
  have hp : 0 < ((2:ℂ) * π - z).re := by
    simpa using sub_pos.mpr hz.2
  exact ((F.laplace_diff hz.1).add
    ((F.laplace_diff hp).comp z (differentiableAt_const _ |>.sub differentiableAt_id))).differentiableWithinAt

def integrand (k : ℤ) (p : ℝ × ℝ) :=
  wave (-k) p.1 * (F.w p.2 * resolvent (F.a p.2) p.1)

theorem absolute (k : ℤ) : Integrable (F.integrand k)
    ((volume.restrict (Ioc (0:ℝ) (2*π))).prod volume) := by
  have hm : Measurable (F.integrand k) := by
    have ha := F.ma
    have hw := F.mw
    unfold integrand wave resolvent prefactor images
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun ξ => ?_
    have hc : Continuous (fun t => F.integrand k (t,ξ)) := by
      simp only [integrand,wave,resolvent,images]
      fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine F.envelope.congr (ae_of_all _ fun ξ => ?_)
    simp only [integrand,norm_mul,wave_norm,one_mul,integral_const_mul,
      resolvent_mass (F.positive ξ)]

theorem image_integrable : IntegrableOn (fun t : ℝ => F.image t) (Ioc 0 (2*π)) := by
  have h := (F.absolute 0).integral_prod_left
  simpa only [integrand,neg_zero,wave,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,
    one_mul,image,IntegrableOn] using h

/-- Fourier inversion reduces to the rational frequency integral, with no
uniform estimate at the endpoints of the angular interval required. -/
theorem image_coeff (k : ℤ) :
    (∫ t in Ioc (0:ℝ) (2*π), wave (-k) t * F.image t) =
      ∫ ξ, F.w ξ * (((F.a ξ : ℂ)^2 + (k:ℂ)^2)⁻¹) := by
  simp only [image,← integral_const_mul]
  refine (integral_prod _ (F.absolute k)).symm.trans
    ((integral_prod_symm _ (F.absolute k)).trans ?_)
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  simp only [integrand,mul_left_comm (wave (-k) _) (F.w ξ),intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,images_integral (F.positive ξ),
    Int.cast_neg,neg_sq]

end Branch

end Ordered.MeridianDensity
end
