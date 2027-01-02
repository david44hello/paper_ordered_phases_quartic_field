-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatEmbedding

/-!
# Integrating positive-time kernel convergence
First use the L¹
bound coming from conservation of mass. Then use the uniform L^(8/3)
bound of Thermal for strong L² convergence without a time cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology Ordered.Thermal
open scoped ENNReal

namespace Ordered.Charts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace Strong

variable {u : ℕ → X → ℝ} {v : X → ℝ}

theorem one_integral (hu : Strong μ 1 u v) :
    Tendsto (fun n => ∫ x, ‖u n x - v x‖ ∂μ) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hu.norm
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hi := memLp_one_iff_integrable.mp ((hu.mem n).sub hu.limit)
  simp only [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact (integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable).symm

theorem two_one [IsFiniteMeasure μ] (hu : Strong μ 2 u v) : Strong μ 1 u v := by
  have ho : Strong μ 2 (fun _ _ => 1) (fun _ => 1) :=
    (Converges.const μ 1).bounded_strong (M := 1) (by simp)
  simpa only [mul_one] using hu.prod ho

/-- Interpolate a uniform bound above the target exponent with
convergence in measure. The limit need not be known a priori to be L². -/
theorem two_of_higher [IsFiniteMeasure μ] (h : Converges μ u v)
    {p K : ℝ≥0∞} (hp : 2 ≤ p) (he : 0 < 1/(2:ℝ) - 1/p.toReal)
    (hK : K ≠ ∞) (hb : ∀ n, eLpNorm (u n) p μ ≤ K) :
    Strong μ 2 u v := by
  let r := 1/(2:ℝ) - 1/p.toReal
  have h0 : 0 < r := he
  have hu (n : ℕ) (s : Set X) : eLpNorm (u n) 2 (μ.restrict s) ≤ K * (μ s)^r := by
    have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (h.meas n).aestronglyMeasurable.restrict
      (μ := μ.restrict s)
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at hh
    exact hh.trans (mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hb n)) le_rfl)
  have hUI : UniformIntegrable u 2 μ := by
    constructor
    · have ht : Tendsto (fun ε : ℝ≥0∞ => K * ε^r) (𝓝 0) (𝓝 0) := by
        have hs := ENNReal.Tendsto.const_mul (a := K)
          ((ENNReal.continuous_rpow_const (y := r)).tendsto 0) (Or.inr hK)
        simpa only [ENNReal.zero_rpow_of_pos h0, mul_zero] using hs
      refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε =>
        iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_)
      exact (hu n s).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs h0.le))
    · have hh (n : ℕ) : eLpNorm (u n) 2 μ ≤ K * (μ univ)^r := by simpa using hu n univ
      exact (iSup_le hh).trans_lt (ENNReal.mul_lt_top hK.lt_top
        (ENNReal.rpow_lt_top_of_nonneg h0.le (measure_ne_top _ _)))
  have hv := hUI.memLp_of_tendstoInMeasure h.lim (by norm_num)
  exact ⟨h.meas, fun n => hUI.memLp (by norm_num) n, hv,
    tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num)
      (fun n => (h.meas n).aestronglyMeasurable) hv hUI.unifIntegrable h.lim⟩

end Strong

namespace Heat

variable [IsFiniteMeasure μ]

theorem integrated_L1 {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    (k : ℕ → X × Y → ℝ) (K : X × Y → ℝ)
    (hm : ∀ n, Measurable (k n)) (hm' : Measurable K)
    {D : Y → ℝ} (hd : Integrable D ν)
    (hs : ∀ᵐ t ∂ν, Strong μ 1 (fun n x => k n (x,t)) (fun x => K (x,t)))
    (hb : ∀ n, ∀ᵐ t ∂ν, (∫ x, ‖k n (x,t)‖ ∂μ) ≤ D t) :
    Strong (μ.prod ν) 1 k K := by
  have hl : ∀ᵐ t ∂ν, (∫ x, ‖K (x,t)‖ ∂μ) ≤ D t := by
    filter_upwards [hs, ae_all_iff.mpr hb] with t ht hb'
    have hi := memLp_one_iff_integrable.mp ht.limit
    have he := (ht.one_integral).add_const (D t)
    rw [zero_add] at he
    apply le_of_tendsto_of_tendsto tendsto_const_nhds he
    refine Eventually.of_forall fun n => ?_
    have hn := memLp_one_iff_integrable.mp (ht.mem n)
    refine le_trans ?_ (add_le_add le_rfl (hb' n))
    erw [← integral_add (hn.sub hi).norm hn.norm]
    apply integral_mono hi.norm ((hn.sub hi).norm.add hn.norm)
    intro x
    simp only [Pi.add_apply, Pi.sub_apply]
    simpa only [norm_sub_rev (K (x,t))] using norm_le_norm_sub_add (K (x,t)) (k n (x,t))
  have int_aux (f : X × Y → ℝ) (hf : Measurable f)
      (hi : ∀ᵐ t ∂ν, Integrable (fun x => f (x,t)) μ)
      (hb : ∀ᵐ t ∂ν, (∫ x, ‖f (x,t)‖ ∂μ) ≤ D t) : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨hi, ?_⟩
    refine hd.mono' hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hb] with t ht
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hK := int_aux K hm' (hs.mono fun _ ht => memLp_one_iff_integrable.mp ht.limit) hl
  have hk (n : ℕ) := int_aux (k n) (hm n)
    (hs.mono fun _ ht => memLp_one_iff_integrable.mp (ht.mem n)) (hb n)
  have hlim : Tendsto (fun n => ∫ t, ∫ x, ‖k n (x,t) - K (x,t)‖ ∂μ ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero Y ℝ (μ := ν)]
    apply tendsto_integral_of_dominated_convergence (fun t => D t + D t) _ (hd.add hd)
    · intro n
      filter_upwards [hb n,hl,hs] with t hn1 hl1 ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hi := memLp_one_iff_integrable.mp (ht.mem n)
      have hi' := memLp_one_iff_integrable.mp ht.limit
      refine le_trans ?_ (add_le_add hn1 hl1)
      erw [← integral_add hi.norm hi'.norm]
      exact integral_mono (hi.sub hi').norm (hi.norm.add hi'.norm) (fun _ => norm_sub_le ..)
    · exact hs.mono fun _ ht => ht.one_integral
    · exact fun n => ((hk n).sub hK).norm.integral_prod_right.aestronglyMeasurable
  refine ⟨hm, fun n => memLp_one_iff_integrable.mpr (hk n),
    memLp_one_iff_integrable.mpr hK, ?_⟩
  have ht := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hi := (hk n).sub hK
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi, integral_prod_symm _ hi.norm]
  rfl

end Heat

namespace Heat

def resolventCut (p : ℝ → X → ℝ) (η : ℝ) (x : X) :=
  ∫ t in Ioi η, exp (-1*t) * p t x

/-- Integrate the kernel difference against mass-one damping, even at
η=0. The uniform L¹ bound is only for the approximating kernels. -/
theorem laplace_L1 [IsFiniteMeasure μ]
    (k : ℕ → ℝ → X → ℝ) (K : ℝ → X → ℝ)
    (hm : ∀ n, Measurable (fun p : X × ℝ => k n p.2 p.1))
    (hm' : Measurable (fun p : X × ℝ => K p.2 p.1))
    (hs : ∀ t > 0, Strong μ 2 (fun n => k n t) (K t))
    {B : ℝ} (hb : ∀ n, ∀ t > 0, (∫ x, ‖k n t x‖ ∂μ) ≤ B)
    {η : ℝ} (hη : 0 ≤ η) :
    Strong μ 1 (fun n => resolventCut (k n) η) (resolventCut K η) := by
  let ν := (volume : Measure ℝ).restrict (Ioi η)
  let W := fun (f : ℝ → X → ℝ) (p : X × ℝ) => exp (-1*p.2) * f p.2 p.1
  have hW (f : ℝ → X → ℝ) (h : Measurable (fun p : X × ℝ => f p.2 p.1)) :
      Measurable (W f) := Measurable.mul (by fun_prop) h
  have hi : Integrable (fun t => exp (-1*t) * B) ν :=
    (integrableOn_exp_neg_mul_Ioi zero_lt_one η).mul_const B
  have hlim : ∀ᵐ t ∂ν, Strong μ 1 (fun n x => W (k n) (x,t)) (fun x => W K (x,t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := η))] with t ht
    have h1 := (hs t (hη.trans_lt ht)).two_one
    exact h1.weight (Converges.const μ (exp (-1*t))) (M := |exp (-1*t)|)
      (fun _ => ae_of_all _ fun _ => le_rfl)
  have hbound (n : ℕ) : ∀ᵐ t ∂ν, (∫ x, ‖W (k n) (x,t)‖ ∂μ) ≤ exp (-1*t)*B := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := η))] with t ht
    simp only [W, norm_mul, Real.norm_of_nonneg (exp_pos _).le, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb n t (hη.trans_lt ht)) (exp_pos _).le
  exact (integrated_L1 (fun n => W (k n)) (W K) (fun n => hW _ (hm n)) (hW _ hm')
    hi hlim hbound).rows

end Heat

end Ordered.Charts
