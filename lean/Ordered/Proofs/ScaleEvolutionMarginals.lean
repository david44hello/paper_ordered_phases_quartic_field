-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionConstruction

/-! Identification of the high and low Gaussian kernels and both tilted
marginals. In particular the initial marginal has the ordinary cutoff,
independently of any later exit. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def independentNormal (d : I → ℝ) : Measure (I → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (d i).toNNReal

lemma diagonal_law [IsProbabilityMeasure μ] {U : Ω → I → ℝ}
    (hg : HasGaussianLaw U μ) (hm : (∫ x, U x ∂μ) = 0)
    (d : I → ℝ) (hd : ∀ i j, (∫ x, U x i * U x j ∂μ) = d i * e i j) :
    μ.map U = independentNormal d := by
  let L := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  let f := fun (i : I) x => U x i
  have h (i) : HasGaussianLaw (f i) μ := hg.map_fun (L i)
  have h0 (i) : (∫ x, f i x ∂μ) = 0 := by
    change (∫ x, L i (U x) ∂μ) = 0
    rw [(L i).integral_comp_comm hg.integrable, hm, map_zero]
  have hc (i j) : cov[f i, f j; μ] = d i * e i j := by
    rw [covariance_eq_sub (h i).memLp_two (h j).memLp_two,h0,zero_mul,sub_zero]
    exact hd i j
  have hi := HasGaussianLaw.iIndepFun_of_covariance_eq_zero (X := f) hg
    (fun i j hij => by simp [hc, e, hij.symm])
  refine (hi.map_fun_eq_pi_map (fun i => (h i).aemeasurable)).trans ?_
  unfold independentNormal
  congr 1
  funext i
  rw [(h i).map_eq_gaussianReal,h0,← covariance_self (h i).aemeasurable, hc]
  simp [e]

lemma white_scale (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (white I).map (fun y i => Real.sqrt (d i) * y i) = independentNormal d := by
  let f := fun i (z : ℝ) => Real.sqrt (d i) * z
  have hm (i) : Measurable (f i) := measurable_const.mul measurable_id
  have (i : I) : IsProbabilityMeasure ((gaussianReal 0 1).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm _).aemeasurable).mpr inferInstance
  refine (Measure.pi_map_pi (μ := fun _ => gaussianReal 0 1) (f := f)
    (fun i => (hm i).aemeasurable)).trans ?_
  unfold independentNormal
  congr 1
  funext i
  unfold f
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [Real.sq_sqrt (hd _),Real.toNNReal_of_nonneg (hd _)]

variable [MeasurableSpace E] [BorelSpace E] {M : Modes E I}

def Modes.normal (M : Modes E I) (d : I → ℝ) := (independentNormal d).map M.synth

def Modes.low (M : Modes E I) (q : ℝ) := M.normal (fun i => M.r 0 i - M.r q i)

theorem Modes.convolution (M : Modes E I) {q : ℝ} (hq : 0 ≤ q) (x : E)
    {f : E → ℝ} (hf : Test f) :
    M.atScale (avg M.b (white I) f) q x = ∫ z, f (x+z) ∂M.normal (M.r q) := by
  have h : (white I).map (fun y i => M.amp q i * y i) = independentNormal (M.r q) :=
    white_scale (M.r q) (fun i => (M.r_pos hq i).le)
  have hm : Measurable (fun y : I → ℝ => fun i => M.amp q i * y i) :=
    Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)
  have hg : Measurable (fun z => f (x+z)) :=
    (hf.smooth.continuous.comp (continuous_const.add continuous_id)).measurable
  rw [normal, ← h, Measure.map_map M.synth.continuous.measurable hm,
    integral_map (M.synth.continuous.measurable.comp hm).aemeasurable hg.aestronglyMeasurable]
  rfl

namespace Input

variable (B : Input M μ) [IsProbabilityMeasure μ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Y_law : μ.map B.Y = independentNormal (M.r 0) :=
  diagonal_law (B.joint le_rfl).fst B.meanY _ B.yy

lemma Φ_law : μ.map B.Φ = M.normal (M.r 0) := by
  rw [Modes.normal, ← B.Y_law, Measure.map_map M.synth.continuous.measurable B.my]
  rfl

lemma X_law {q : ℝ} (hq : 0 ≤ q) : μ.map (B.X q) = M.low q := by
  have h := diagonal_law (B.coord_normal hq) (B.mean hq)
    (fun i => M.r 0 i - M.r q i) (B.second hq le_rfl)
  rw [Modes.low,Modes.normal, ← h, Measure.map_map M.synth.continuous.measurable (B.coord_meas q)]
  rfl

end Input

lemma map_tilt {Z : Type} [MeasurableSpace Z] {f : Ω → Z} {w : Z → ℝ}
    (hf : Measurable f) (hw : Measurable w) :
    (tilt μ (w ∘ f)).map f = tilt (μ.map f) w := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hf hA,tilt,tilt,withDensity_apply _ (hf hA),withDensity_apply _ hA,
    setLIntegral_map hA hw.ennreal_ofReal hf]
  rfl

namespace Scheme
variable {q : ℝ}
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

variable [FiniteDimensional ℝ E]

def full (y : E) := Real.exp (-(S.A.U y + S.A.W y))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma full_cont : Continuous S.full :=
  Real.continuous_exp.comp (S.A.quartic.smooth.continuous.add S.A.quadratic.smooth.continuous).neg

omit [FiniteDimensional ℝ E] in
theorem full_log (h : S.free.map S.Φ = S.M.normal (S.M.r 0)) :
    S.F = Real.log (∫ y, S.full y ∂S.M.normal (S.M.r 0)) := by
  rw [← h,integral_map S.measurable.aemeasurable S.full_cont.measurable.aestronglyMeasurable]
  rfl

omit [FiniteDimensional ℝ E] in
theorem trial_log (h : S.free.map (S.X.X q) = S.M.low q) :
    S.L = Real.log (∫ y, S.raw y ∂S.M.low q) := by
  rw [← h,integral_map (S.X.meas q).aemeasurable S.raw_cont.measurable.aestronglyMeasurable]
  rfl

omit [FiniteDimensional ℝ E] in
theorem full_marginal (h : S.free.map S.Φ = S.M.normal (S.M.r 0)) :
    S.trueLaw.map S.Φ =
      tilt (S.M.normal (S.M.r 0)) (fun y => Real.exp (-S.F - (S.A.U y + S.A.W y))) := by
  rw [← h]
  exact map_tilt S.measurable
    ((measurable_const.sub (S.A.quartic.smooth.continuous.measurable.add
      S.A.quadratic.smooth.continuous.measurable)).exp)

theorem trial_marginal [CompleteSpace H] {d : ℝ} (hb : S.u.Bound S.M S.J d)
    (h : S.free.map (S.X.X q) = S.M.low q) :
    S.trialLaw.map (S.X.X q) = tilt (S.M.low q) S.ψ := by
  rw [S.initial_law hb, map_tilt (S.X.meas q) S.start.meas, h]

end Scheme
end Ordered.ScaleEvolution
end
