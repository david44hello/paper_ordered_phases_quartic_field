-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Fields
public import Ordered.Proofs.SurfaceMesh
public import Ordered.Proofs.Main
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Returning from the translated chart and bounding genuine KL divergence
between probability measures, including finiteness. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open InformationTheory

variable {P Q : State} {n s : ℕ} {r a : ℝ} {U : Set Space}

section Entropy

variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem ac_of_bound {c : ℝ≥0∞} (h : μ ≤ c • ν) : μ ≪ ν := by
  intro A ha
  exact (h A).trans_eq (by rw [smul_apply,smul_eq_mul,ha,mul_zero]) |>.antisymm bot_le

theorem llr_upper (h : μ ≤ ENNReal.ofReal (Real.exp a) • ν) :
    ∀ᵐ x ∂μ, llr μ ν x ≤ a := by
  have ha := ac_of_bound h
  have hu : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal (Real.exp a) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
      (g := fun _ => ENNReal.ofReal (Real.exp a)) fun A _ _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le A).trans (h A)
  filter_upwards [ha.ae_le hu,exp_llr_of_ac μ ν ha] with x hx he
  rw [← Real.exp_le_exp,he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- Symmetric domination bounds the absolute log likelihood ratio
and in particular makes the relative entropy finite. -/
theorem entropy_bound (h : μ ≤ ENNReal.ofReal (Real.exp a) • ν)
    (h' : ν ≤ ENNReal.ofReal (Real.exp a) • μ) :
    klDiv μ ν ≤ ENNReal.ofReal a := by
  have ha := ac_of_bound h
  have hu := llr_upper h
  have hi : Integrable (llr μ ν) μ := by
    apply Integrable.of_bound
      (μ.measurable_rnDeriv ν).ennreal_toReal.log.aestronglyMeasurable a
    filter_upwards [hu,ha.ae_le (llr_upper h'),neg_llr ha] with x hx hy he
    change -llr μ ν x = llr ν μ x at he
    rw [Real.norm_eq_abs,abs_le]
    change -a ≤ llr μ ν x ∧ llr μ ν x ≤ a
    exact ⟨by linarith,hx⟩
  have hh := integral_mono_ae hi (integrable_const a) hu
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top ha hi),toReal_klDiv_of_measure_eq ha (by simp)]
  exact ENNReal.ofReal_le_ofReal hh

end Entropy

theorem shift_back (v : Site) (S : State) (A : Set Field) (ha : MeasurableSet A) :
    (S.map (translateField (vec v))).toMeasure (translateField (-vec v) ⁻¹' A) =
      S.toMeasure A := by
  have h (X : Field) : translateField (-vec v) (translateField (vec v) X) = X := by
    funext f
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f (x + -vec v + -(-vec v)) = f x
    rw [neg_neg,add_assoc,neg_add_cancel,add_zero]
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_translateField _)
    ((measurable_translateField _) ha)]
  exact congrArg S.toMeasure (by ext X; simp only [mem_preimage,h])

/-- Recover an arbitrary original region in a translated chart. -/
theorem chart_bound (v : Site) (hu : ∀ x ∈ U, x - vec v ∈ inner s)
    {c : ℝ≥0∞} (h : marginal (P.map (translateField (vec v))) (inner s) ≤
      c • marginal (Q.map (translateField (vec v))) (inner s)) :
    marginal P U ≤ c • marginal Q U := by
  have hm : Measurable[regionSigma (inner s),regionSigma U] (translateField (-vec v)) := by
    apply measurable_comap_iff.mpr
    let _ : MeasurableSpace Field := regionSigma (inner s)
    apply Measurable.of_eval
    intro f
    have hf : translateTest (-vec v) f.val ∈ regionTests (inner s) := by
      intro x hx
      have hh : x + -(-vec v) ∈ tsupport f.val :=
        tsupport_comp_subset_preimage f.val (continuous_id.add continuous_const) hx
      rw [neg_neg] at hh
      simpa only [add_sub_cancel_right] using hu _ (f.property hh)
    let g : ↥(regionTests (inner s)) := ⟨_,hf⟩
    exact (measurable_pi_apply (X := fun _ => ℝ) g).comp
      (comap_measurable (observe (inner s)))
  refine Measure.le_iff.mpr fun A ha => ?_
  have he : MeasurableSet[regionSigma U] (observe U ⁻¹' A) := ⟨A,ha,rfl⟩
  obtain ⟨D,hD,hE⟩ := hm he
  have hh := h D
  rw [smul_apply,smul_eq_mul,marginal,marginal,
    Measure.map_apply (measurable_observe _) hD,Measure.map_apply (measurable_observe _) hD,
    hE,shift_back v P _ (regionSigma_le _ _ he),shift_back v Q _ (regionSigma_le _ _ he)] at hh
  rwa [smul_apply,smul_eq_mul,marginal,marginal,
    Measure.map_apply (measurable_observe _) ha,Measure.map_apply (measurable_observe _) ha]

theorem ball_offset (u : E) (hr : 1 ≤ r) (hs : 8*r ≤ (side s : ℝ)) :
    ∃ v : Site, ∀ x ∈ ball u r, x - vec v ∈ inner s := by
  let v : Site := fun i => round (coord u i)
  have hv : ‖coord u - vec v‖ ≤ 1/2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact abs_sub_round _
  refine ⟨v,fun x hx => ?_⟩
  have hx' : dist (coord.symm x) u < r := hx
  rw [dist_eq_norm] at hx'
  have hx'' := (Comparison.norm_coord_le _).trans_lt hx'
  rw [map_sub,ContinuousLinearEquiv.apply_symm_apply] at hx''
  rw [inner,Metric.mem_ball,dist_zero_right]
  have ht := norm_add_le (x - coord u) (coord u - vec v)
  rw [sub_add_sub_cancel] at ht
  linarith

end Ordered.Surface
end
