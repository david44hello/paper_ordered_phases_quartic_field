-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionStop
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Free observation paths in weighted orthonormal coordinates. A Brownian
strong law on the raw coordinates gives the actual endpoint. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

lemma gaussian_small [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
    {U : Set E} (hu : U ∈ 𝓝 (0 : E)) : 0 < μ U := by
  let θ := Real.pi / 4
  let T : E × E → E := fun z => (ContinuousLinearMap.rotation θ z).2
  have hT : Continuous T := continuous_snd.comp (ContinuousLinearMap.rotation θ).continuous
  have he : (μ.prod μ).map T = μ := by
    change (μ.prod μ).map (Prod.snd ∘ ContinuousLinearMap.rotation θ) = _
    rw [← Measure.map_map measurable_snd (ContinuousLinearMap.rotation θ).continuous.measurable,
      IsGaussian.map_rotation_eq_self (μ := μ) hc, Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨x,hx⟩ := Measure.nonempty_support (μ := μ) (by exact NeZero.ne _)
  have hz : T (x,x) = 0 := by
    simp [T, ContinuousLinearMap.rotation_apply, θ, Real.sin_pi_div_four, Real.cos_pi_div_four]
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hu
  have hh : T ⁻¹' Metric.ball 0 r ∈ 𝓝 (x,x) :=
    hT.continuousAt.preimage_mem_nhds (by rw [hz]; exact Metric.ball_mem_nhds _ hr)
  obtain ⟨u,hu',v,hv,hs⟩ := mem_nhds_prod_iff.mp hh
  refine lt_of_lt_of_le ?_ (measure_mono hU)
  rw [← he,Measure.map_apply hT.measurable Metric.isOpen_ball.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx _ hu').ne'
    ((Measure.mem_support_iff_forall _).mp hx _ hv).ne'

namespace Modes

variable (M : Modes E I)

/-- Map orthonormal coordinates into the graph's site space. -/
def synth : (I → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ∑ i, y i • M.b i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, smul_smul]
  }

def observe (t : ℝ) (y w : I → ℝ) (i : I) := M.r t i * (t * y i + w i)

def obsMap (t : ℝ) : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => M.observe t z.1 z.2
    map_add' := by intros; ext; simp [observe]; ring
    map_smul' := by intros; ext; simp [observe]; ring
  }

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma observe_limit (y : I → ℝ) (W : ℝ → I → ℝ)
    (hw : ∀ i, Tendsto (fun t => W t i / t) atTop (𝓝 0)) :
    Tendsto (fun t => M.observe t y (W t)) atTop (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := ((tendsto_const_nhds (x := M.mass i)).add_atTop tendsto_id).inv_tendsto_atTop
  have hs : Tendsto (fun t => M.r t i * t) atTop (𝓝 1) := by
    have h' : Tendsto (fun t : ℝ => 1 - (M.mass i + t)⁻¹ * M.mass i) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (h.mul_const (M.mass i))
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold r
    have hp := add_pos (M.pos i) ht
    field_simp
    ring
  have ht := hs.mul ((hw i).const_add (y i))
  rw [one_mul, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold observe
  field_simp

end Modes

/-- Raw terminal field and independent Brownian coordinates. The centered
joint laws, covariances and Brownian strong law are imposed before
forming the observation, never on the evolved field. -/
structure Input (M : Modes E I) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  Y : Ω → I → ℝ
  W : ℝ → Ω → I → ℝ
  my : Measurable Y
  mw : ∀ t, Measurable (W t)
  cw : ∀ x, ContinuousOn (fun t => W t x) (Ici 0)
  slln : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun t => W t x i / t) atTop (𝓝 0)
  normal : ∀ J : Type, ∀ [Fintype J], ∀ t : J → ℝ, (∀ j, 0 ≤ t j) →
    HasGaussianLaw (fun x => (Y x, fun j => W (t j) x)) μ
  meanY : (∫ x, Y x ∂μ) = 0
  meanW : ∀ t ≥ 0, (∫ x, W t x ∂μ) = 0
  yy : ∀ i j, (∫ x, Y x i * Y x j ∂μ) = M.r 0 i * e i j
  yw : ∀ t ≥ 0, ∀ i j, (∫ x, Y x i * W t x j ∂μ) = 0
  ww : ∀ s ≥ 0, ∀ t ≥ s, ∀ i j, (∫ x, W s x i * W t x j ∂μ) = s * e i j

namespace Input
variable {Ω : Type} [MeasurableSpace Ω] {M : Modes E I} {μ : Measure Ω}
  (B : Input M μ) {q : ℝ}

def coord (t : ℝ) (x : Ω) := M.observe t (B.Y x) (B.W t x)
def Φ (x : Ω) := M.synth (B.Y x)
def X (t : ℝ) (x : Ω) := M.synth (B.coord t x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma coord_meas (t : ℝ) : Measurable (B.coord t) :=
  (M.obsMap t).continuous.measurable.comp (B.my.prodMk (B.mw t))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma coord_cont (x : Ω) (hq : 0 ≤ q) : ContinuousOn (fun t => B.coord t x) (Ici q) := by
  intro t ht
  have ht' := hq.trans ht
  refine continuousWithinAt_pi.mpr fun i => ?_
  exact ((M.r_deriv ht' i).continuousAt.continuousWithinAt).mul
    ((continuousWithinAt_id.mul continuousWithinAt_const).add
      (continuousWithinAt_pi.mp ((B.cw x).mono (Ici_subset_Ici.mpr hq) t ht) i))

lemma endpoint : ∀ᵐ x ∂μ, Tendsto (fun t => B.X t x) atTop (𝓝 (B.Φ x)) := by
  filter_upwards [B.slln] with x hx
  exact (M.synth.continuous.tendsto _).comp (M.observe_limit (B.Y x) (fun t => B.W t x) hx)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma joint {t : ℝ} (ht : 0 ≤ t) : HasGaussianLaw (fun x => (B.Y x, B.W t x)) μ :=
  (B.normal Unit (fun _ => t) (fun _ => ht)).map_fun
    ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => I → ℝ) ()).comp
        (ContinuousLinearMap.snd ℝ _ _)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma mean {t : ℝ} (ht : 0 ≤ t) : (∫ x, B.coord t x ∂μ) = 0 := by
  have h := B.joint ht
  change (∫ x, M.obsMap t (B.Y x, B.W t x) ∂μ) = _
  rw [(M.obsMap t).integral_comp_comm h.integrable, integral_pair h.fst.integrable h.snd.integrable,
    B.meanY, B.meanW t ht]
  exact map_zero _

variable [MeasurableSpace E] [BorelSpace E]

def paths (hq : 0 ≤ q) : Paths E Ω q where
  X := B.X
  meas t := M.synth.continuous.measurable.comp (B.coord_meas t)
  cont x := M.synth.continuous.comp_continuousOn (B.coord_cont x hq)

omit [MeasurableSpace E] [BorelSpace E] in
lemma support (hq : 0 ≤ q) (U : Set E) (hU : U ∈ 𝓝 (0:E)) :
    μ (B.X q ⁻¹' U) ≠ 0 := by
  let ν := μ.map (B.coord q)
  have : IsGaussian ν := ((B.joint hq).map_fun (M.obsMap q)).isGaussian_map
  have hz : (∫ x, x ∂ν) = 0 := by
    change (∫ x, id x ∂μ.map (B.coord q)) = 0
    rw [integral_map (B.coord_meas q).aemeasurable measurable_id.aestronglyMeasurable]
    exact B.mean hq
  have hu : M.synth ⁻¹' U ∈ 𝓝 (0 : I → ℝ) :=
    M.synth.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  have h := gaussian_small ν hz (Metric.ball_mem_nhds _ hr)
  unfold ν at h
  rw [Measure.map_apply (B.coord_meas q) Metric.isOpen_ball.measurableSet] at h
  exact (h.trans_le (measure_mono (preimage_mono hs))).ne'

end Input
end Ordered.ScaleEvolution
end
