-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityInversion

/-! Section 22. Identifying the reflected image sum and the shifted line covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace Rings

/-- The line covariance at frequency k for arbitrary pair of ring coordinates. -/
def covariance (P : Rings E) (x y : E) (t : ℝ) (k : ℤ) :=
  ∑ i, entry (P.basis k) x y i * line (P.omega k i) t

def coeff (P : Rings E) (x y : E) (t : ℝ) (k : ℤ) :=
  (2 * π)⁻¹ • P.covariance x y t k

namespace TimeSpectrum
variable {P : Rings E} (Q : TimeSpectrum P) (x y : E) (t : ℝ)

theorem angular_integral (k : ℤ) (ξ : ℝ) :
    (∫ r in period, wave (-k) r * Q.imageTerm x y t r ξ) =
      ∑ i, entry (P.basis k) x y i * (phase t ξ * inverse (P.omega k i) ξ) := by
  have hi (j : Index E) : IntegrableOn (fun r : ℝ =>
      wave (-k) r * (Q.amplitude x y t ξ j * resolvent (Q.root ξ j) r)) period := by
    apply wave_mul_int
    exact ((continuous_const.mul (resolvent_cont _))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [imageTerm,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  trans phase t ξ * ∑ j, entry (Q.e ξ) (P.T x) (P.T y) j * Q.kernel k ξ j
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [period,mul_left_comm (wave (-k) _) (Q.amplitude _ _ _ _ _),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_const_mul,images_integral (Q.root_pos ξ j),
      Int.cast_neg,neg_sq]
    rw [amplitude,kernel,mul_assoc]
  · rw [Q.matrix_identity,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem time_integral (k : ℤ) :
    (∫ ξ, ∑ i, entry (P.basis k) x y i * (phase t ξ * inverse (P.omega k i) ξ)) =
      P.covariance x y t k := by
  have hphase : Measurable (phase t) := by unfold phase freq; fun_prop
  have hi (i : Index E) : Integrable (fun ξ =>
      entry (P.basis k) x y i * (phase t ξ * inverse (P.omega k i) ξ)) := by
    apply Integrable.const_mul
    exact (inverse_integrable (zero_lt_one.trans_le (P.one_le _ _))).bdd_mul
      hphase.aestronglyMeasurable (ae_of_all _ fun _ => (phase_norm _ _).le)
  rw [integral_finsetSum _ (fun i _ => hi i),covariance]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,inverse_time (zero_lt_one.trans_le (P.one_le _ _))]

/-- Exact equality of coefficients, even at equal times. -/
theorem image_coefficient (k : ℤ) :
    (∫ r in period, wave (-k) r * Q.image x y t r) = (2*π) • P.coeff x y t k := by
  let f := fun p : ℝ × ℝ => wave (-k) p.1 * Q.imageTerm x y t p.1 p.2
  have hm : Measurable (fun p : ℝ × ℝ => wave (-k) p.1) := by unfold wave; fun_prop
  have hi : Integrable f ((volume.restrict period).prod volume) :=
    (Q.image_absolute x y t).bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun _ => (wave_norm _ _).le)
  rw [coeff,smul_inv_smul₀ Real.two_pi_pos.ne']
  refine Eq.trans ?_ ((integral_prod f hi).symm.trans ((integral_prod_symm f hi).trans ?_))
  · simp only [image,f,integral_const_mul]
  · simp only [f,Q.angular_integral]
    exact time_integral x y t k

end TimeSpectrum

theorem line_decay (P : Rings E) (t : ℝ) (k : ℤ) (i : Index E) :
    ‖line (P.omega k i) t‖ ≤ Real.exp (-(|t| / P.radius) * |(k:ℝ)|) := by
  have h₁ := P.one_le k i
  have hp := zero_lt_one.trans_le h₁
  rw [line,norm_mul,norm_inv,Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos (by positivity),abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le
    (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2 * P.omega k i))).trans ?_
  rw [Real.exp_le_exp,← neg_div,div_mul_eq_mul_div,mul_div_assoc,mul_comm (-P.omega k i),
    mul_neg,← neg_mul]
  exact mul_le_mul_of_nonpos_left (P.frequency k i) (neg_nonpos.mpr (abs_nonneg _))

theorem coeff_decay (P : Rings E) (x y : E) {t : ℝ} (ht : t ≠ 0) :
    Decay (P.coeff x y t) (|t| / P.radius)
      ((∑ _ : Index E, ‖x‖ * ‖y‖) * (2*π)⁻¹) := by
  refine ⟨div_pos (abs_pos.mpr ht) P.positive,by positivity,fun k => ?_⟩
  rw [coeff,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm,
    ← mul_assoc _ _ (2*π)⁻¹]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [covariance,Finset.mul_sum]
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul,mul_comm]
  exact mul_le_mul (P.line_decay t k i) (entry_bound _ _ _ _) (norm_nonneg _)
    (Real.exp_pos _).le

namespace TimeSpectrum

/-- Identification at every point of the common strip, not only almost
everywhere. The time separation t can have either sign. -/
theorem shifted {P : Rings E} (Q : TimeSpectrum P) (x y : E) (t : ℝ) {z : ℂ}
    (hz : z ∈ slab) (gap : |z.im| < |t| / P.radius) :
    Q.image x y t z = series (P.coeff x y t) z := by
  have ht : t ≠ 0 := by
    intro ht
    simp only [ht,abs_zero,zero_div] at gap
    exact (abs_nonneg _).not_gt gap
  exact (P.coeff_decay x y ht).identify (Q.image_analytic x y t)
    (Q.image_int x y t) (Q.image_coefficient x y t) hz gap

end TimeSpectrum

end Rings

namespace Rings.TimeSpectrum
variable {P : Rings E} (Q : TimeSpectrum P) (x y : E)

theorem time_factor (t : ℝ) (z : ℂ) (ξ : ℝ) :
    Q.imageTerm x y t z ξ = phase t ξ * Q.imageTerm x y 0 z ξ := by
  unfold imageTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : phase 0 ξ = 1 := by simp [phase]
  rw [amplitude,amplitude,he,one_mul,mul_assoc]

theorem time_continuous {z : ℂ} (hz : z ∈ slab) :
    Continuous (fun t => Q.image x y t z) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hi := Q.imageTerm_int x y 0 hz
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s => Q.imageTerm x y s z) (f := Q.imageTerm x y t z)
    (fun ξ => ‖Q.imageTerm x y 0 z ξ‖)
    (Eventually.of_forall fun s => (Q.imageTerm_int x y s hz).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun ξ => ?_) hi.norm
    (ae_of_all _ fun ξ => ?_)
  · rw [Q.time_factor x y s, norm_mul,phase_norm,one_mul]
  · have hc : Continuous (fun s => phase s ξ * Q.imageTerm x y 0 z ξ) := by
      unfold phase; fun_prop
    rw [Q.time_factor x y t]
    exact (hc.tendsto t).congr' (Eventually.of_forall fun s => (Q.time_factor x y s z ξ).symm)

/-- Equal times use an untwisted limit. The angular series at zero
separation need not converge absolutely. -/
theorem equal_time {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    Tendsto (fun t => series (P.coeff x y t) θ) (𝓝[>] 0) (𝓝 (Q.image x y 0 θ)) := by
  have hz := real_mem_slab hθ
  refine (((Q.time_continuous x y hz).tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Q.shifted x y t hz (by
    rw [Complex.ofReal_im,abs_zero]
    exact div_pos (abs_pos.mpr (ne_of_gt ht)) P.positive)

end Rings.TimeSpectrum

end Ordered.MeridianDensity
end
