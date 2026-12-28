-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionObservation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! From one scalar Wiener law to all graph coordinates. First invert
Brownian time, then take the value at one for the terminal field and
subsequent increments for its independent observation noise. Continuity
at zero of the original paths gives the strong law at infinity. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Wiener

abbrev Sample := C(ℝ≥0, ℝ)
def eval (t : ℝ≥0) (x : Sample) := x t
def rev (t : ℝ≥0) (x : Sample) := (t:ℝ) * x (1/t)
def noise (t : ℝ) (x : Sample) := rev (1+t.toNNReal) x - rev 1 x

variable {P : Measure Sample} [IsProbabilityMeasure P]

lemma meas_rev (t : ℝ≥0) : Measurable (rev t) :=
  measurable_const.mul (continuous_eval_const _).measurable

lemma noise_cont (x : Sample) : Continuous (fun t => noise t x) := by
  unfold noise rev
  have h : Continuous (fun t : ℝ => 1 + t.toNNReal) :=
    continuous_const.add continuous_real_toNNReal
  exact ((NNReal.continuous_coe.comp h).mul (x.continuous.comp
    (continuous_const.div₀ h (fun t => by positivity)))).sub continuous_const

lemma noise_limit {x : Sample} (hx : x 0 = 0) :
    Tendsto (fun t => noise t x / t) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => 1 + t.toNNReal) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one) Real.tendsto_toNNReal_atTop
  have hy : Tendsto (fun t : ℝ => x (1 / (1 + t.toNNReal))) atTop (𝓝 0) := by
    have h := (x.continuous.tendsto 0).comp hp.inv_tendsto_atTop
    rw [hx] at h
    simpa only [one_div] using! h
  have hc : Tendsto (fun t : ℝ => (1+t)/t) atTop (𝓝 1) := by
    have h' := (tendsto_id (α := ℝ)).inv_tendsto_atTop.add_const (1:ℝ)
    rw [zero_add] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change t⁻¹ + 1 = (1+t)/t
    field_simp
  have hd := (hc.mul hy).sub
    ((tendsto_const_nhds (x := rev 1 x)).div_atTop (tendsto_id (α := ℝ)))
  rw [mul_zero, sub_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [noise, rev, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ ht.le, id_eq]
  ring

omit [IsProbabilityMeasure P] in
lemma rev_law (h : IsBrownianReal eval P) : IsPreBrownianReal rev P :=
  h.toIsPreBrownianReal.inv

omit [IsProbabilityMeasure P] in
lemma noise_law (h : IsBrownianReal eval P) :
    IsPreBrownianReal (fun t : ℝ≥0 => noise t) P := by
  unfold noise
  simpa only [Real.toNNReal_coe] using (rev_law h).shift 1

omit [IsProbabilityMeasure P] in
lemma rev_joint (h : IsBrownianReal eval P) {J : Type} [Fintype J] (t : J → ℝ≥0) :
    HasGaussianLaw (fun x j => rev (t j) x) P := by
  let L : (↥(Finset.univ : Finset J) → ℝ) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      ⟨j, Finset.mem_univ j⟩
  exact (((rev_law h).isGaussianProcess.comp_right t).hasGaussianLaw Finset.univ).map_fun L

def product (I : Type) [Fintype I] (P : Measure Sample) := Measure.pi fun _ : I => P

instance product_probability : IsProbabilityMeasure (product I P) := by
  unfold product
  infer_instance

lemma project (i : I) : (product I P).map (Function.eval i) = P := by
  simp [product,Measure.pi_map_eval]

lemma one_coord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {f : Sample → F}
    (hm : Measurable f) (hf : HasGaussianLaw f P) (i : I) :
    HasGaussianLaw (fun x : I → Sample => f (x i)) (product I P) := by
  refine ⟨(hm.comp (measurable_pi_apply i)).aemeasurable,?_⟩
  change IsGaussian ((product I P).map (f ∘ Function.eval i))
  rw [← Measure.map_map hm (measurable_pi_apply i), project]
  exact hf.isGaussian_map

lemma joint (h : IsBrownianReal eval P) {J : Type} [Fintype J] (t : J → ℝ≥0) :
    HasGaussianLaw (fun (x : I → Sample) i j => rev (t j) (x i)) (product I P) := by
  have hm : Measurable (fun x j => rev (t j) x) := Measurable.of_eval fun _ => meas_rev _
  exact iIndepFun.hasGaussianLaw (fun i => one_coord hm (rev_joint h t) i)
    (iIndepFun_pi (μ := fun _ : I => P) (X := fun _ => fun x j => rev (t j) x)
      fun _ => hm.aemeasurable)

lemma lift_integral {f : Sample → ℝ} (hf : Measurable f) (i : I) :
    (∫ x, f (x i) ∂product I P) = ∫ x, f x ∂P := by
  have h := integral_map (μ := product I P) (show Measurable (Function.eval i : (I → Sample) → Sample) from measurable_pi_apply i
    ).aemeasurable hf.aestronglyMeasurable
  rw [project] at h
  exact h.symm

lemma lift_pair {f g : Sample → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : (∫ x, f x ∂P) = 0) (i j : I) :
    (∫ x, f (x i) * g (x j) ∂product I P) = (∫ x, f x * g x ∂P) * e i j := by
  by_cases hij : i = j
  · subst j
    have hm : Measurable (fun x => f x * g x) := hf.mul hg
    simpa [e] using lift_integral (P := P) hm i
  · have hi : iIndepFun (fun i (x : I → Sample) => x i) (product I P) :=
      iIndepFun_pi (μ := fun _ => P) (X := fun _ => id) (fun _ => aemeasurable_id)
    have he := (hi.indepFun hij).comp hf hg
    have hv := he.integral_fun_mul_eq_mul_integral
      ((hf.comp (measurable_pi_apply i)).aestronglyMeasurable)
      ((hg.comp (measurable_pi_apply j)).aestronglyMeasurable)
    simp only [Function.comp_def] at hv
    rw [hv, lift_integral hf, hf0]
    simp [e,Ne.symm hij]

end Wiener
end Ordered.ScaleEvolution
end
