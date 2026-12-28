-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityMeasurable
public import Ordered.Proofs.MeridianDensityIdentify

/-! Section 22. Holomorphic time inversion without measurable eigenvectors. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

namespace Rings.TimeSpectrum

variable {P : Rings E} (Q : TimeSpectrum P) (x y : E) (t : ℝ)

def amplitude (ξ : ℝ) (j : Index E) :=
  phase t ξ * entry (Q.e ξ) (P.T x) (P.T y) j

def half (z : ℂ) (ξ : ℝ) :=
  ∑ j, Q.amplitude x y t ξ j * (prefactor (Q.root ξ j) : ℂ) *
    Complex.exp (-(Q.root ξ j : ℂ) * z)

def dHalf (z : ℂ) (ξ : ℝ) :=
  ∑ j, Q.amplitude x y t ξ j * (prefactor (Q.root ξ j) : ℂ) *
    Complex.exp (-(Q.root ξ j : ℂ) * z) * (-(Q.root ξ j : ℂ))

theorem root_meas {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) :
    Measurable (fun ξ => ∑ j, Q.amplitude x y t ξ j * g (Q.root ξ j)) := by
  have h : ContinuousOn (fun s : ℝ => g (Real.sqrt s)) (Ici (P.scale^2)) :=
    hg.comp Real.continuous_sqrt.continuousOn
      (fun s hs => Real.sqrt_pos.mpr ((sq_pos_of_pos P.scale_pos).trans_le hs))
  have hp : Measurable (phase t) := by unfold phase freq; fun_prop
  simp only [amplitude,mul_assoc,← Finset.mul_sum]
  exact hp.mul (Q.spectral_meas (P.T x) (P.T y) h)

theorem continuous_prefactor : ContinuousOn prefactor (Ioi 0) := by
  unfold prefactor
  apply ContinuousOn.inv₀ (by fun_prop)
  intro r hr
  have hp : 0 < r := hr
  exact (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by nlinarith [mul_pos Real.pi_pos hp])))).ne'

theorem half_meas (z : ℂ) : Measurable (Q.half x y t z) := by
  have h : ContinuousOn (fun a : ℝ => (prefactor a : ℂ) * Complex.exp (-(a:ℂ)*z)) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn continuous_prefactor).mul (by fun_prop)
  unfold half
  simpa only [mul_assoc] using Q.root_meas x y t h

theorem dHalf_meas (z : ℂ) : Measurable (Q.dHalf x y t z) := by
  have h : ContinuousOn (fun a : ℝ =>
      (prefactor a : ℂ) * Complex.exp (-(a:ℂ)*z) * (-(a:ℂ))) (Ioi 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn continuous_prefactor).mul
      (by fun_prop)).mul (by fun_prop)
  unfold dHalf
  simpa only [mul_assoc] using Q.root_meas x y t h

theorem half_deriv (z : ℂ) (ξ : ℝ) :
    HasDerivAt (fun z => Q.half x y t z ξ) (Q.dHalf x y t z ξ) z := by
  unfold half dHalf
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_id' z).const_mul (-(Q.root ξ i : ℂ))).cexp
  simpa only [mul_one,mul_assoc] using
    h.const_mul (Q.amplitude x y t ξ i * (prefactor (Q.root ξ i) : ℂ))

def majorant (P : Rings E) (x y : E) (ξ : ℝ) :=
  (‖P.T x‖ * ‖P.T y‖ * (P.scale^2)⁻¹) * (1 + ξ^2)⁻¹

theorem majorant_int (P : Rings E) : Integrable (majorant P x y) :=
  integrable_inv_one_add_sq.const_mul _

theorem dominated (ξ : ℝ) (j : Index E) :
    ‖Q.amplitude x y t ξ j‖ * (Q.root ξ j ^ 2)⁻¹ ≤ majorant P x y ξ := by
  have h : P.scale^2 * (1+ξ^2) ≤ Q.root ξ j ^ 2 := by
    simpa only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1 + ξ^2)]
      using pow_le_pow_left₀ (mul_nonneg P.scale_pos.le (Real.sqrt_nonneg _)) (Q.root_lower ξ j) 2
  have hr := P.scale_pos
  rw [amplitude,norm_mul,phase_norm,one_mul,majorant,mul_assoc (_ * _) _ _,← mul_inv]
  exact mul_le_mul (entry_bound _ _ _ _) (inv_anti₀ (by positivity) h) (by positivity) (by positivity)

theorem first_bound (ξ : ℝ) (j : Index E) : P.scale ≤ Q.root ξ j :=
  (le_mul_of_one_le_right P.scale_pos.le
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ξ)))).trans (Q.root_lower _ _)

theorem half_int {z : ℂ} (hz : 0 < z.re) : Integrable (Q.half x y t z) := by
  let C := prefactor P.scale * (2 / z.re)^2
  have hC : 0 ≤ C := mul_nonneg (prefactor_pos P.scale_pos).le (sq_nonneg _)
  have hi : Integrable (fun ξ => ∑ _ : Index E, majorant P x y ξ * C) :=
    integrable_finsetSum _ fun _ _ => (majorant_int x y P).mul_const C
  refine hi.mono' (Q.half_meas x y t z).aestronglyMeasurable (ae_of_all _ fun ξ =>
    norm_sum_le_of_le _ (fun j _ => ?_))
  exact (Branch.estimates_of_lower P.scale_pos (Q.first_bound ξ j) hz (le_refl _) ).1.trans
    (mul_le_mul_of_nonneg_right (Q.dominated x y t ξ j) hC)

def laplace (z : ℂ) := ∫ ξ, Q.half x y t z ξ

theorem laplace_diff {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (Q.laplace x y t) z := by
  let δ := z.re / 2
  let C := P.scale * prefactor P.scale * (2 / δ)^2
  have hC : 0 ≤ C := mul_nonneg (mul_pos P.scale_pos (prefactor_pos P.scale_pos)).le
    (sq_nonneg _)
  have hi : Integrable (fun ξ => ∑ _ : Index E, majorant P x y ξ * C) :=
    integrable_finsetSum _ fun _ _ => (majorant_int x y P).mul_const C
  have hs : {s : ℂ | δ < s.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  have hb : ∀ᵐ ξ ∂volume, ∀ s ∈ {s : ℂ | δ < s.re}, ‖Q.dHalf x y t s ξ‖ ≤
      ∑ _ : Index E, majorant P x y ξ * C := by
    refine ae_of_all _ fun ξ s hs => norm_sum_le_of_le _ (fun j _ => ?_)
    exact (Branch.estimates_of_lower P.scale_pos (Q.first_bound ξ j) (half_pos hz)
      (le_of_lt hs)).2.trans (mul_le_mul_of_nonneg_right (Q.dominated x y t ξ j) hC)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Q.half x y t)
    (F' := Q.dHalf x y t) hs
    (Eventually.of_forall fun s => (Q.half_meas x y t s).aestronglyMeasurable)
    (Q.half_int x y t hz) (Q.dHalf_meas x y t z).aestronglyMeasurable hb hi
    (ae_of_all _ fun ξ s _ => Q.half_deriv x y t s ξ)
  exact h.2.differentiableAt

def imageTerm (z : ℂ) (ξ : ℝ) :=
  ∑ j, Q.amplitude x y t ξ j * resolvent (Q.root ξ j) z

def image (z : ℂ) := ∫ ξ, Q.imageTerm x y t z ξ

theorem imageTerm_split (z : ℂ) (ξ : ℝ) :
    Q.imageTerm x y t z ξ = Q.half x y t z ξ + Q.half x y t (2 * π - z) ξ := by
  rw [imageTerm,half,half,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold resolvent images; ring

theorem imageTerm_int {z : ℂ} (hz : z ∈ slab) : Integrable (Q.imageTerm x y t z) := by
  have hp : 0 < ((2:ℂ)*π-z).re := by simpa using sub_pos.mpr hz.2
  exact ((Q.half_int x y t hz.1).add (Q.half_int x y t hp)).congr
    (ae_of_all _ fun ξ => (Q.imageTerm_split x y t z ξ).symm)

theorem image_analytic : AnalyticOnNhd ℂ (Q.image x y t) slab := by
  apply DifferentiableOn.analyticOnNhd _ slab_open
  refine DifferentiableOn.congr (f := fun z : ℂ =>
    Q.laplace x y t z + Q.laplace x y t (2 * π - z)) ?_ ?_
  · intro z hz
    have hp : 0 < ((2:ℂ)*π-z).re := by simpa using sub_pos.mpr hz.2
    exact ((Q.laplace_diff x y t hz.1).add ((Q.laplace_diff x y t hp).comp z
      (differentiableAt_const _ |>.sub differentiableAt_id))).differentiableWithinAt
  · intro z hz
    have hp : 0 < ((2:ℂ)*π-z).re := by simpa using sub_pos.mpr hz.2
    rw [image,laplace,laplace,← integral_add (Q.half_int x y t hz.1) (Q.half_int x y t hp)]
    exact integral_congr_ae (ae_of_all _ fun ξ => Q.imageTerm_split x y t z ξ)

theorem measurable_period :
    Measurable (fun p : ℝ × ℝ => Q.imageTerm x y t p.1 p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun r : ℝ => Q.imageTerm x y t r)
  · intro ξ
    unfold imageTerm
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (resolvent_cont _)
  · intro r
    rw [show Q.imageTerm x y t r = Q.half x y t r + Q.half x y t (2*π-r)
      from funext (Q.imageTerm_split x y t r)]
    exact (Q.half_meas x y t r).add (Q.half_meas x y t (2*π-r))

theorem imageTerm_cont (ξ : ℝ) : Continuous (fun r : ℝ => Q.imageTerm x y t r ξ) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (resolvent_cont _)

theorem imageTerm_mass (ξ : ℝ) :
    (∫ r in period, ‖Q.imageTerm x y t r ξ‖) ≤ ∑ _ : Index E, majorant P x y ξ := by
  have hi : IntegrableOn (fun r : ℝ => ‖Q.imageTerm x y t r ξ‖) period :=
    (Q.imageTerm_cont x y t ξ).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let f := fun j (r : ℝ) => ‖Q.amplitude x y t ξ j * resolvent (Q.root ξ j) r‖
  have hf (j) : IntegrableOn (f j) period :=
    (continuous_const.mul (resolvent_cont _)).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (integral_mono hi (integrable_finsetSum _ (fun j _ => hf j))
    (fun r => norm_sum_le _ _)).trans ?_
  rw [integral_finsetSum _ (fun j _ => hf j)]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [f,norm_mul,integral_const_mul,period,resolvent_mass (Q.root_pos ξ j)]
  exact Q.dominated x y t ξ j

theorem image_absolute :
    Integrable (fun p : ℝ × ℝ => Q.imageTerm x y t p.1 p.2)
      ((volume.restrict period).prod volume) := by
  have hm := (Q.measurable_period x y t).aestronglyMeasurable
    (μ := (volume.restrict period).prod volume)
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun ξ =>
    (Q.imageTerm_cont x y t ξ).integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  refine (integrable_finsetSum (Finset.univ : Finset (Index E))
    (fun _ _ => majorant_int x y P)).mono'
      (Q.measurable_period x y t).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
  exact ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact Q.imageTerm_mass x y t ξ

theorem image_int : IntegrableOn (fun r : ℝ => Q.image x y t r) period :=
  (Q.image_absolute x y t).integral_prod_left

end Rings.TimeSpectrum

end Ordered.MeridianDensity
end
