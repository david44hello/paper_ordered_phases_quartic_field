-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame

/-! The Gaussian change of variables on a finite graph with explicit conductances. The off-diagonal
terms give new conductances, the diagonal terms give the potential, and the normalization is a constant. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField

variable {k : ℕ} {w f : Fin k → ℝ} {J : Fin k → Fin k → ℝ}

/-- The potential created by the change of field. -/
def ringPotential (w f : Fin k → ℝ) (J : Fin k → Fin k → ℝ) (i : Fin k) : ℝ :=
  (w i * f i + ∑ j, J i j * (f i - Real.sqrt (f i * f j))) / (w i * f i^3)

theorem ring_quadratic_change (hw : ∀ i, 0 < w i) (hs : ∀ i j, J j i = J i j)
    (hf : ∀ i, 0 < f i) (x : Fin k → ℝ) :
    quadratic w J (fun i => Real.sqrt (f i) * x i) =
      quadratic (fun i => w i * f i^3) (fun i j => Real.sqrt (f i * f j) * J i j) x +
        ∑ i, w i * ((ringPotential w f J i - 1)/2 * f i^2 * (Real.sqrt (f i) * x i)^2) := by
  let A := ∑ i, ∑ j, Real.sqrt (f i * f j) * J i j * (x i - x j)^2
  let D := ∑ i, ∑ j, J i j * (f i - Real.sqrt (f i * f j)) * x i^2
  have e1 (i j : Fin k) : J i j * (Real.sqrt (f i) * x i - Real.sqrt (f j) * x j)^2 =
      Real.sqrt (f i * f j) * J i j * (x i - x j)^2 +
        J i j * (f i - Real.sqrt (f i * f j)) * x i^2 +
        J i j * (f j - Real.sqrt (f i * f j)) * x j^2 := by
    rw [Real.sqrt_mul (hf i).le]
    linear_combination J i j * x i^2 * Real.sq_sqrt (hf i).le +
      J i j * x j^2 * Real.sq_sqrt (hf j).le
  have e2 : ∑ i, ∑ j, J i j * (f j - Real.sqrt (f i * f j)) * x j^2 = D := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs i j,mul_comm (f j) (f i)]
  have e3 : ∑ i, ∑ j, J i j * (Real.sqrt (f i) * x i - Real.sqrt (f j) * x j)^2 = A + D + D := by
    simp only [e1,Finset.sum_add_distrib]
    rw [e2]
  have e4 (i : Fin k) : w i * ((ringPotential w f J i - 1)/2 * f i^2 * (Real.sqrt (f i) * x i)^2) =
      w i * (Real.sqrt (f i) * x i)^2 / 2 - w i * f i^3 * x i^2 / 2 +
        (∑ j, J i j * (f i - Real.sqrt (f i * f j)) * x i^2) / 2 := by
    have h1 := (hw i).ne'
    have h2 := (hf i).ne'
    rw [← Finset.sum_mul,mul_pow,Real.sq_sqrt (hf i).le]
    unfold ringPotential
    field_simp
    ring
  have e5 : ∑ i, w i * ((ringPotential w f J i - 1)/2 * f i^2 * (Real.sqrt (f i) * x i)^2) =
      (∑ i, w i * (Real.sqrt (f i) * x i)^2) / 2 - (∑ i, w i * f i^3 * x i^2) / 2 + D/2 := by
    simp only [e4,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
    rfl
  rw [e5]
  unfold quadratic
  rw [e3]
  change _ = ((∑ i, w i * f i^3 * x i^2) + A/2)/2 + _
  ring

theorem ring_quadratic_continuous (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) :
    Continuous (quadratic w J) := by
  unfold quadratic
  fun_prop

theorem ring_weight_integrable (hw : ∀ i, 0 < w i) (hJ : ∀ i j, 0 ≤ J i j) :
    Integrable (fun x : Fin k → ℝ => Real.exp (-quadratic w J x)) := by
  have hi : Integrable (fun x : Fin k → ℝ => ∏ i, Real.exp (-(w i/2) * x i^2)) :=
    Integrable.fintype_prod (f := fun i (t : ℝ) => Real.exp (-(w i/2) * t^2))
      (fun i => integrable_exp_neg_mul_sq (half_pos (hw i)))
  refine hi.mono' (Real.continuous_exp.comp (ring_quadratic_continuous w J).neg).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ ∑ i, ∑ j, J i j * (x i - x j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hJ i j) (sq_nonneg _)
  have he : ∑ i, -(w i/2) * x i^2 = -((∑ i, w i * x i^2)/2) := by
    rw [Finset.sum_div,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  unfold quadratic
  linarith

theorem ring_weight_pos (hw : ∀ i, 0 < w i) (hJ : ∀ i j, 0 ≤ J i j) :
    0 < ∫ x : Fin k → ℝ, Real.exp (-quadratic w J x) :=
  integral_exp_pos (ring_weight_integrable hw hJ)

/-- Integrals against a probability measure proportional to the Gaussian density. -/
theorem ring_free_integral {μ : Measure (Fin k → ℝ)} [IsProbabilityMeasure μ] {z : ℝ≥0∞}
    (h : μ = z • volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-quadratic w J x))))
    (g : (Fin k → ℝ) → ℝ) :
    (∫ x, g x ∂μ) = (∫ x, Real.exp (-quadratic w J x))⁻¹ *
      ∫ x, Real.exp (-quadratic w J x) * g x := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-quadratic w J x))) :=
    (Real.continuous_exp.comp (ring_quadratic_continuous w J).neg).measurable.ennreal_ofReal
  have key (u : (Fin k → ℝ) → ℝ) :
      (∫ x, u x ∂μ) = z.toReal * ∫ x, Real.exp (-quadratic w J x) * u x := by
    rw [h,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),smul_eq_mul]
    refine congrArg (z.toReal * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
    change (ENNReal.ofReal _).toReal • u x = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  have one := key (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at one
  rw [key,eq_inv_of_mul_eq_one_left one.symm]

/-- The normalized Gaussian of given volumes and conductances. -/
def ringGauss (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) : Measure (Fin k → ℝ) :=
  ENNReal.ofReal (∫ x : Fin k → ℝ, Real.exp (-quadratic w J x))⁻¹ •
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-quadratic w J x)))

theorem ringGauss_prob (hw : ∀ i, 0 < w i) (hJ : ∀ i j, 0 ≤ J i j) :
    IsProbabilityMeasure (ringGauss w J) := by
  have hp := ring_weight_pos hw hJ
  constructor
  rw [ringGauss,smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (ring_weight_integrable hw hJ)
      (ae_of_all _ fun _ => (Real.exp_pos _).le),smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

def ringGaussGrid (hw : ∀ i, 0 < w i) (J : Fin k → Fin k → ℝ) : Collars.Grid (Fin k) where
  μ := ringGauss w J
  w := w
  weight i := (hw i).le
  C i j := ∫ x, x i * x j ∂ringGauss w J
  sym i j := by simp only [mul_comm]

theorem ringGaussGrid_free (hw : ∀ i, 0 < w i) (hs : ∀ i j, J j i = J i j)
    (hJ : ∀ i j, 0 ≤ J i j) : Free (ringGaussGrid hw J) J where
  prob := ringGauss_prob hw hJ
  positive := hw
  symm := hs
  nonneg := hJ
  density := ⟨_,rfl⟩
  cov _ _ := rfl

/-- A free ring graph can be changed by every positive factor. -/
theorem ring_change {R lam : ℝ} (Q : Ring R lam) {J : Fin Q.n → Fin Q.n → ℝ} (h : Free Q.G J)
    {f : Fin Q.n → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ Z : Q.Conformal, (∀ i, Z.f i = f i) ∧
      Free Z.G (fun i j => Real.sqrt (Z.f i * Z.f j) * J i j) := by
  have hw' (i : Fin Q.n) : 0 < Q.G.w i * f i^3 := mul_pos (h.positive i) (pow_pos (hf i) 3)
  let w' := fun i => Q.G.w i * f i^3
  let J' := fun i j => Real.sqrt (f i * f j) * J i j
  have hs' (i j : Fin Q.n) : J' j i = J' i j := by
    change Real.sqrt (f j * f i) * J j i = _
    rw [mul_comm (f j),h.symm i j]
  have hJ' (i j : Fin Q.n) : 0 ≤ J' i j := mul_nonneg (Real.sqrt_nonneg _) (h.nonneg i j)
  let V := ringPotential Q.G.w f J
  let κ := ∑ i, Q.G.w i * ((V i - 1)/2 * f i^2 * (Q.F i).γ)
  let a₀ := ∫ x : Fin Q.n → ℝ, Real.exp (-quadratic Q.G.w J x)
  let a₁ := ∫ x : Fin Q.n → ℝ, Real.exp (-quadratic w' J' x)
  have h₀ : 0 < a₀ := ring_weight_pos h.positive h.nonneg
  have h₁ : 0 < a₁ := ring_weight_pos hw' hJ'
  obtain ⟨c,hc,hv⟩ := ScaleEvolution.Conformal.scaled_volume hf
  obtain ⟨z,hz⟩ := h.density
  have _ := h.prob
  have _ := ringGauss_prob hw' hJ'
  have hfree (g : (Fin Q.n → ℝ) → ℝ) (hg : Measurable g) :
      (∫ y, g y ∂Q.G.μ) = ∫ x, Real.exp ((Real.log (a₁ / (a₀*c)) - κ) -
        ∑ i, Q.G.w i * (((V i-1)/2) * f i^2 *
          wick2 (Q.F i).γ (Real.sqrt (f i) * x i))) *
          g (fun i => Real.sqrt (f i) * x i) ∂ringGauss w' J' := by
    rw [ring_free_integral hz,ring_free_integral (μ := ringGauss w' J') rfl]
    have hm : Measurable (fun y => Real.exp (-quadratic Q.G.w J y) * g y) :=
      (Real.continuous_exp.comp (ring_quadratic_continuous _ _).neg).measurable.mul hg
    have he := hv _ hm
    have hp (x : Fin Q.n → ℝ) : Real.exp (-quadratic w' J' x) *
        (Real.exp ((Real.log (a₁ / (a₀*c)) - κ) - ∑ i, Q.G.w i * (((V i-1)/2) * f i^2 *
          wick2 (Q.F i).γ (Real.sqrt (f i) * x i))) * g (fun i => Real.sqrt (f i) * x i)) =
        a₁ / (a₀*c) * (Real.exp (-quadratic Q.G.w J (Charts.Mesh.liftField f x)) *
          g (Charts.Mesh.liftField f x)) := by
      have hsum : ∑ i, Q.G.w i * (((V i-1)/2) * f i^2 *
          wick2 (Q.F i).γ (Real.sqrt (f i) * x i)) =
          ∑ i, Q.G.w i * ((V i - 1)/2 * f i^2 * (Real.sqrt (f i) * x i)^2) - κ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold wick2; ring
      have hq := ring_quadratic_change h.positive h.symm hf x
      change quadratic Q.G.w J (Charts.Mesh.liftField f x) = quadratic w' J' x + _ at hq
      rw [hsum,hq,← mul_assoc,← mul_assoc,← Real.exp_add]
      refine congrArg (· * g (Charts.Mesh.liftField f x)) ?_
      conv_rhs => rw [← Real.exp_log (div_pos h₁ (mul_pos h₀ hc))]
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hp]
    rw [integral_const_mul]
    change a₀⁻¹ * _ = a₁⁻¹ * (a₁/(a₀*c) * ∫ x, Real.exp (-quadratic Q.G.w J (Charts.Mesh.liftField f x)) *
      g (Charts.Mesh.liftField f x))
    rw [he]
    field_simp
  exact ⟨{ G := ringGaussGrid hw' J'
           probability := ringGauss_prob hw' hJ'
           f := f
           V := V
           norm := Real.log (a₁ / (a₀*c)) - κ
           positive := hf
           volume := fun _ => rfl
           free := hfree },fun _ => rfl,ringGaussGrid_free hw' hs' hJ'⟩

end Ordered.Profile.Built
end
