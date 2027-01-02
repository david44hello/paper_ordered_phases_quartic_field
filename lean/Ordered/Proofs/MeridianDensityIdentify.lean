-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityImage

/-! Section 22. Fourier identification on the common strip. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev period := Ioc (0:ℝ) (2*π)

theorem test_int {f : ℝ → ℂ} (hf : IntegrableOn f period)
    (g : C(Angular.Angle,ℂ)) : IntegrableOn (fun t : ℝ => g (t : Angular.Angle) * f t) period :=
  hf.bdd_mul (g.continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable
    (ae_of_all _ fun t => g.norm_coe_le_norm (t : Angular.Angle))

def pairCLM {f : ℝ → ℂ} (hf : IntegrableOn f period) : C(Angular.Angle,ℂ) →L[ℂ] ℂ :=
  let l : C(Angular.Angle,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ t in period, g (t : Angular.Angle) * f t
      map_add' := fun g h => by
        simp only [add_apply,add_mul,integral_add (test_int hf g) (test_int hf h)]
      map_smul' := fun c g => by
        simp only [smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
          RingHom.id_apply] }
  l.mkContinuous (∫ t in period, ‖f t‖) (by
    intro g
    rw [mul_comm _ ‖g‖, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _))

/-- Real-axis uniqueness also for kernels singular at the seams. Only L¹
on the full interval and interior continuity are used. -/
theorem real_unique {f : ℝ → ℂ} (hf : IntegrableOn f period)
    (hc : ContinuousOn f (Ioo 0 (2*π)))
    (hz : ∀ k : ℤ, (∫ t in period, wave (-k) t * f t) = 0) :
    EqOn f 0 (Ioo 0 (2*π)) := by
  have he : Submodule.span ℂ (range (@AddCircle.fourier (2*π))) ≤ (pairCLM hf).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change (∫ t in period, AddCircle.fourier k (t : Angular.Angle) * f t) = 0
    simp_rw [wave_on_circle]
    simpa only [neg_neg] using hz (-k)
  have he' := Submodule.topologicalClosure_minimal _ he (pairCLM hf).isClosed_ker
  rw [AddCircle.span_fourier_closure_eq_top] at he'
  have hm := hf.locallyIntegrableOn.mono_set Ioo_subset_Ioc_self
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo hc continuousOn_const
  change ∀ᵐ t ∂volume.restrict (Ioo 0 (2*π)), f t = 0
  rw [ae_restrict_iff' measurableSet_Ioo]
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hm
  intro g hg hs hu
  have h0 (t) (ht : t ∉ Ioo (0:ℝ) (2*π)) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hu h))
  let G : C(Angular.Angle,ℂ) :=
    ⟨AddCircle.liftIoc (2*π) 0 (fun t => (g t : ℂ)),
      AddCircle.liftIoc_zero_continuous
        (by simp only [h0 0 (by simp), h0 (2*π) (by simp)])
        hg.continuous.ofReal.continuousOn⟩
  have hG : (∫ t in period, G (t : Angular.Angle) * f t) = 0 :=
    he' (show G ∈ (⊤ : Submodule ℂ C(Angular.Angle,ℂ)) from trivial)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := period)
    (f := fun t => g t • f t) (fun t ht => by
      rw [h0 t (fun h => ht (Ioo_subset_Ioc_self h)), zero_smul])]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_) hG
  intro t ht
  change g t • f t = AddCircle.liftIoc (2*π) 0 (fun x => (g x : ℂ)) (t : Angular.Angle) * f t
  rw [AddCircle.liftIoc_coe_apply (by simpa [period] using ht),Complex.real_smul]

variable {c : ℤ → ℂ} {a C : ℝ}

theorem Decay.coefficient (h : Decay c a C) (k : ℤ) :
    (∫ t in period, wave (-k) t * series c t) = (2*π) • c k := by
  let f := fun x : Angular.Angle => ∑' j, AddCircle.fourier j x • c j
  have e : AddCircle.fourierCoeff f k = c k :=
    congrFun (AddCircle.fourierCoeff_tsum_fourier_smul h.summable) k
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at e
  rw [← e, ← mul_smul, mul_one_div_cancel Real.two_pi_pos.ne', one_smul]
  simp only [f, wave_on_circle, smul_eq_mul, series,period]

theorem real_mem_slab {x : ℝ} (h : x ∈ Ioo 0 (2*π)) : (x:ℂ) ∈ slab := by
  simpa [slab] using h

theorem common_connected (d : ℝ) : IsPreconnected (slab ∩ strip d) := by
  have hv : Convex ℝ slab := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  have hs : Convex ℝ (strip d) := by
    rw [show strip d = {z : ℂ | -d < z.im} ∩ {z : ℂ | z.im < d} by
      ext z; exact abs_lt (a := z.im) (b := d)]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  exact (hv.inter hs).isPreconnected

theorem common_identity {f g : ℂ → ℂ} {d : ℝ} (hd : 0 < d)
    (hf : AnalyticOnNhd ℂ f slab) (hg : AnalyticOnNhd ℂ g (strip d))
    (hreal : ∀ t ∈ Ioo 0 (2*π), f t = g t) :
    EqOn f g (slab ∩ strip d) := by
  have hπ : π ∈ Ioo 0 (2*π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  refine (hf.mono inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    (hg.mono inter_subset_right) (common_connected d)
    ⟨real_mem_slab hπ,real_in_strip hd π⟩ ?_
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] π) (𝓝[≠] (π:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t h
    exact fun e => h (Complex.ofReal_injective e)
  have hnear : ∀ᶠ t in 𝓝[≠] π, t ∈ Ioo 0 (2*π) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hπ)
  exact ht.frequently ((hnear.mono hreal).frequently)

theorem wave_mul_int {f : ℝ → ℂ} (hf : IntegrableOn f period) (k : ℤ) :
    IntegrableOn (fun t : ℝ => wave k t * f t) period := by
  simpa only [wave_on_circle] using test_int hf (AddCircle.fourier k)

/-- Real Fourier identification and its analytic continuation. The image
integral needs only L¹ regularity on the closed real period. -/
theorem Decay.identify (h : Decay c a C) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f slab)
    (hi : IntegrableOn (fun t : ℝ => f t) period)
    (hc : ∀ k : ℤ, (∫ t in period, wave (-k) t * f t) = (2*π) • c k)
    {z : ℂ} (hz : z ∈ slab) (hb : |z.im| < a) :
    f z = series c z := by
  have hs : IntegrableOn (fun t : ℝ => series c t) period :=
    h.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc' : ContinuousOn (fun t : ℝ => f t) (Ioo 0 (2*π)) :=
    hf.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ => real_mem_slab)
  have eq : EqOn ((fun t : ℝ => f t) - fun t : ℝ => series c t) 0 (Ioo 0 (2*π)) := by
    refine real_unique (hi.sub hs) (hc'.sub h.continuous.continuousOn) ?_
    intro k
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub (wave_mul_int hi _) (wave_mul_int hs _),hc,h.coefficient,sub_self]
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  exact common_identity ((abs_nonneg _).trans_lt hd) hf (h.analytic hd')
    (fun t ht => sub_eq_zero.mp (eq ht)) ⟨hz,hd⟩

end Ordered.MeridianDensity
end
