-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCapVolume

/-! Continuous averages over shrinking chord balls, with a second parameter tending to zero. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Cap

variable {R r : ℝ} {x : Sphere3 R} {p : Cyl R}

theorem conformal_cont : Continuous (conformal (R := R)) := by
  unfold conformal pFactor
  fun_prop

theorem conformal_pos (p : Cyl R) : 0 < conformal p := pow_pos (exp_pos _) _

theorem disk_finite (hR : 0 < R) (x : Sphere3 R) (r : ℝ) :
    cylMeasure R (disk x r) < ∞ := by
  have hs : disk x r ⊆ Icc (-r) r ×ˢ (univ : Set (Sphere3 R)) := by
    intro q hq
    exact ⟨abs_le.mp ((abs_time_le_cylDist hR q.1 x q.2).trans hq),mem_univ _⟩
  apply lt_of_le_of_lt (measure_mono hs)
  rw [cylMeasure,Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top (measure_lt_top _ _)

theorem conformal_int (hR : 0 < R) (x : Sphere3 R) (r : ℝ) :
    IntegrableOn conformal (disk x r) (cylMeasure R) := by
  have hf : IsFiniteMeasure ((cylMeasure R).restrict (disk x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact disk_finite hR x r⟩
  refine Integrable.of_bound conformal_cont.measurable.aestronglyMeasurable
    (exp (r/R)^3) ?_
  filter_upwards [ae_restrict_mem (measure_disk x r)] with p hp
  rw [Real.norm_of_nonneg (conformal_pos p).le]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
    (div_le_div_of_nonneg_right ((le_abs_self p.1).trans
      ((abs_time_le_cylDist hR p.1 x p.2).trans hp)) hR.le)) _

variable {f : ℝ × Cyl R → ℝ}

theorem bound (hR : 0 < R) (hf : ContinuousAt f (0,0,x))
    (hm : ∀ r, Measurable (fun q => f (r,q))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntegrableOn (fun q => f (r,q)) (disk x r) (cylMeasure R) ∧
      |(∫ q in disk x r, f (r,q) ∂cylMeasure R) - f (0,0,x) * mass x r| ≤ ε * mass x r := by
  let g (y : ℝ × Cyl R) := f y / conformal y.2
  have hc : ContinuousAt g (0,0,x) :=
    hf.div (conformal_cont.comp continuous_snd).continuousAt (conformal_pos _).ne'
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hrδ
  have hr : 0 < r := hr
  let c := f (0,0,x)
  have hv := conformal_int hR x r
  have hd : ∀ᵐ q ∂(cylMeasure R).restrict (disk x r),
      ‖f (r,q) - c * conformal q‖ ≤ ε * conformal q := by
    filter_upwards [ae_restrict_mem (measure_disk x r)] with q hq
    have he := h (x := (r,q)) (by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hr]
      exact (max_le le_rfl (near hR hq)).trans_lt hrδ)
    rw [Real.dist_eq,show g (0,0,x) = c by simp [g,c,conformal,pFactor]] at he
    rw [Real.norm_eq_abs,← div_le_iff₀ (conformal_pos q),← abs_of_pos (conformal_pos q),
      ← abs_div,abs_of_pos (conformal_pos q),sub_div,mul_div_cancel_right₀ _ (conformal_pos q).ne']
    exact he.le
  have hi : IntegrableOn (fun q => f (r,q) - c * conformal q) (disk x r) (cylMeasure R) :=
    (hv.const_mul ε).mono' ((hm r).sub (measurable_const.mul
      conformal_cont.measurable)).aestronglyMeasurable hd
  have hfi : IntegrableOn (fun q => f (r,q)) (disk x r) (cylMeasure R) :=
    (hi.add (hv.const_mul c)).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  refine ⟨hfi,?_⟩
  have he := norm_integral_le_of_norm_le (hv.const_mul ε) hd
  rw [integral_sub hfi (hv.const_mul c),integral_const_mul,integral_const_mul,Real.norm_eq_abs] at he
  exact he

theorem average (hR : 0 < R) (hf : ContinuousAt f (0,0,x))
    (hm : ∀ r, Measurable (fun q => f (r,q))) :
    Tendsto (fun r => (∫ q in disk x r, f (r,q) ∂cylMeasure R) / r^3)
      (𝓝[>] (0:ℝ)) (𝓝 (f (0,0,x)*constant)) := by
  have hu := scaled hR x
  have hd := hu.const_mul (f (0,0,x))
  refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have hb : 0 < constant+1 := by unfold constant; positivity
  have h0 : Tendsto (fun r => ‖f (0,0,x)*(mass x r/r^3) - f (0,0,x)*constant‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/2/(constant+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [self_mem_nhdsWithin, bound hR hf hm hδ,
    hu.eventually (gt_mem_nhds (show constant < constant+1 by linarith)),
    h0.eventually (gt_mem_nhds (half_pos hε))] with r hr hh h1 h2
  have hr : 0 < r := hr
  rw [dist_zero_right,norm_norm]
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (f (0,0,x)*(mass x r/r^3)) _) ?_
  have h3 : ‖(∫ q in disk x r, f (r,q) ∂cylMeasure R)/r^3 - f (0,0,x)*(mass x r/r^3)‖ < ε/2 := by
    rw [← mul_div_assoc,← sub_div,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ r^3),
      Real.norm_eq_abs]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hh.2 (by positivity : 0 ≤ r^3)) ?_
    rw [mul_div_assoc]
    exact (mul_lt_mul_of_pos_left h1 hδ).trans_eq (div_mul_cancel₀ _ hb.ne')
  exact (add_lt_add h3 h2).trans_eq (add_halves ε)

end Ordered.FiniteParts.Flux.Cap
end
