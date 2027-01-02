-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairLaplacian
public import Ordered.Proofs.TruePairUniform
public import Ordered.Proofs.TruePairEmbedding
public import Ordered.Proofs.TruePairOperator
public import Ordered.Proofs.TruePairNorm

/-! Section 13. The true pair and true process on finite weighted graphs.

* `application` gives (sc:pair), the true `Scale.BlockMoment` and all
  six analytic fields of ScaleMatching.Regression on one probability space.
* `Reference.Data` uses the genuine bare graph action, conductances,
  masses, free kernel and heat blocks. Its two graph-independent inputs
  are the dyadic bounds packaged in Scale and the positive coupling bound.
  `Reference.ofBulk` specializes this to a cubic model. Use `Model.path`
  for its canonical resolvent. `Laplacian.of_markov` and
  `Laplacian.identify` match the normalization of Thermal.PairBootstrap.
* `Reference.eventually_large` handles every numerical restriction on
  the shift τ, with physical reference mass 1+τ. At that mass,
  `Reference.HighInput` requires the two high-mass estimates (fr:input)
  and the explicit third-moment condition `Reference.Third` at maximum
  mean. These interacting inputs are hypotheses of this file. The derivative inequalities,
  mean interpolation and row bounds are proved here. An alternative route
  using the total covariance inequality is `Model.Endpoint.true_pair`.
* The proof of `Reference.Criterion.close` uses zero-field mass
  interpolation with the Lebowitz inequality and a differential
  inequality for square rows. The exponential loss is at fixed geometry.
  The stronger norm estimate is `Reference.Criterion.operator`.
* For the process one supplies a compatible heat equation and a continuous
  martingale with the indicated terminal Gaussian projections. The lemma
  `Block.brownian` reduces this to coordinate martingales. The maximal
  estimate, signed high moments and deterministic heat estimates are proved.
  `Reference.Criterion.stopping` gives the decreasing linear-map norm,
  block moment and discarded probability for the stopping argument.
* `Projection.contraction`, `Projection.read_embedded` and
  `Projection.smooth_embedded` implement the cell projection and the two
  observations. The independent noise at q enters only the regression.
  The coupling to a stopped model and convergence are not part of this file.
-/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

open Ordered.TruePair.Block

def pairConstant (d τ M h : ℝ) := 1 + Reference.error d τ M h * d

def blockConstant (d τ M h : ℝ) :=
  let m := freeConst d
  Block.Path.total (Reference.error d τ M h) (8*m) 2 (64*d*m) (32*d) d
    (4 * noiseConst (2*m) (20*d*m) d)

section General
variable {I : Type} [Fintype I] {d τ h M q : ℝ} {a : Reference.Data I d}
  {b : Block.Path a.model} {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem Reference.Criterion.regression [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Reference.Criterion a b τ h M)
    {Φ : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = a.model.law)
    (test : E →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, TruePair.square a.ref.w (test f) ≤ ‖f‖^2) :
    let field := a.model.linearField test Φ
    (∀ f, MemLp (field f) 2 μ) ∧
      ∀ f, (∫ ω, field f ω ^ 2 ∂μ) ≤ pairConstant d τ M h * ‖f‖^2 :=
  x.close.regression x.error_nonneg a.heat.sizes.volume hΦ hlaw test ht

theorem Reference.Criterion.blockMoment [IsProbabilityMeasure μ]
    (x : Reference.Criterion a b τ h M) (hq : 1 ≤ q)
    {heat : Heat a.model} (he : HeatEquation heat)
    {Φ : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = a.model.law)
    {W : ℝ → Ω → I → ℝ} (hw : ∀ r ≥ q, Brownian a.model μ W r) :
    Scale.BlockMoment μ q (blockConstant d τ M h)
      (fun s ω => heat.size s (b.X Φ W s ω)) := by
  have hr : b.Regular (freeConst d) := regular b a.heat rfl rfl
  have hd := a.heat.sizes.nonneg
  have hf := hr.nonneg
  exact b.control hq x.close x.error_nonneg (by positivity) (by positivity) (by positivity)
    a.heat.sizes.volume hΦ hlaw (fun _ ha => hr.estimates he a.heat.sizes.volume (hq.trans ha))
    (fun _ ha => hr.noise he a.heat.sizes.volume (hq.trans ha)) hw

end General

variable {p : Parameters} {n : ℕ} {D : Finset Site} {g : Bulk.Graph p n D}
  {d v z τ h M q : ℝ} {a : ScaleData g d v z} {hv : 1 ≤ v}
  {b : Block.Path (ofScale a hv)}

/-- The full true pair estimate at every pair of vertices on the same
finite graph as the bulk law. -/
theorem true_pair (x : Reference.Input a hv b τ h M) (i j : g.I) :
    |(∫ φ, φ i * φ j ∂g.law.toMeasure) - a.ref.C i j| ≤ Reference.error d τ M h := by
  rw [← law_ofScale a hv]
  exact Reference.Criterion.close x i j

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The fieldL2 and pairBound fields of ScaleMatching.Regression,
including for a product extension carrying auxiliary Gaussian noise. -/
theorem regression [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Reference.Input a hv b τ h M)
    {Φ : Ω → g.I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = g.law.toMeasure)
    (test : E →ₗ[ℝ] (g.I → ℝ)) (ht : ∀ f, TruePair.square a.ref.w (test f) ≤ ‖f‖^2) :
    let field := (ofScale a hv).linearField test Φ
    (∀ f, MemLp (field f) 2 μ) ∧
    ∀ f, (∫ ω, field f ω ^ 2 ∂μ) ≤ pairConstant d τ M h * ‖f‖^2 :=
  (Reference.Criterion.close x).regression (Reference.Criterion.error_nonneg x) a.heat.sizes.volume hΦ
    (hlaw.trans (law_ofScale a hv).symm) test ht

/-- Section 13. Uniform control of the true process in the actual scale
norm. The materialized majorant covers every time, including endpoints. -/
theorem blockMoment [IsProbabilityMeasure μ]
    (x : Reference.Input a hv b τ h M) (hq : 1 ≤ q)
    {heat : Heat (ofScale a hv)} (he : HeatEquation heat)
    {Φ : Ω → g.I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = g.law.toMeasure)
    {W : ℝ → Ω → g.I → ℝ}
    (hw : ∀ r ≥ q, Brownian (ofScale a hv) μ W r) :
    Scale.BlockMoment μ q (blockConstant d τ M h)
      (fun s ω => heat.size s (b.X Φ W s ω)) :=
  Reference.Criterion.blockMoment x hq he hΦ (hlaw.trans (law_ofScale a hv).symm) hw

section Application

open Reference ProbabilityTheory

variable {I : Type} [Fintype I] {lmin : ℝ} {a : Reference.Data I d}
  {b : Block.Path a.model}

theorem Reference.Criterion.nonneg (x : Criterion a b τ h M) :
    0 ≤ pairConstant d τ M h ∧ 0 ≤ blockConstant d τ M h := by
  have hd := a.heat.sizes.nonneg
  have hx := x.error_nonneg
  have hm := (regular b a.heat rfl rfl).nonneg
  have h₁ := Moments.constant_pos 63
  have h₂ := Moments.constant_pos 126
  have h₃ := normal_nonneg
  unfold pairConstant blockConstant Block.Path.total Block.Path.costScale
  dsimp only
  unfold noiseConst costConst inc Block.large
  constructor <;> positivity

theorem Reference.Criterion.operator (x : Criterion a b τ h M) (f : I → ℝ) :
    TruePair.square a.ref.w (Block.act a.model a.model.G f) ≤
      pairConstant d τ M h ^ 2 * TruePair.square a.ref.w f :=
  x.close.operator x.error_nonneg a.heat.sizes.volume f

/-- All six analytic fields of ScaleMatching.Regression, on the same
probability space as the true path. Use Projection.low_eq for the
observation identity. -/
theorem Reference.Criterion.projections [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Criterion a b τ h M) (hq : 1 ≤ q)
    {Φ Z : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = a.model.law)
    (test : E →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, TruePair.square a.ref.w (test f) ≤ ‖f‖^2)
    (ind : IndepFun Φ Z μ) (hn : Normal a.model μ (q/2) Z) :
    let X := a.model.linearField test Φ
    let N := a.model.linearField test Z
    (∀ f, MemLp (X f) 2 μ) ∧ (∀ f, MemLp (N f) 2 μ) ∧
    (∀ f, (∫ ω, N f ω ∂μ) = 0) ∧ (∀ f k, IndepFun (X f) (N k) μ) ∧
    (∀ f, (∫ ω, X f ω ^ 2 ∂μ) ≤ pairConstant d τ M h * ‖f‖^2) ∧
    ∀ f, (∫ ω, N f ω ^ 2 ∂μ) ≤ q * ‖f‖^2 := by
  obtain ⟨hf,hb⟩ := x.regression hΦ hlaw test ht
  obtain ⟨hi,hz,he,hv⟩ := Projection.noise test ht ind hn (by linarith : 0 ≤ q)
  exact ⟨hf,hi,hz,he,hb,hv⟩

/-- High-mass version of the scalar constants. These are uniform once
d, the mass shift and the positive coupling lower bound are fixed. -/
def pairError (d τ lmin : ℝ) :=
  Reference.error d τ (meanBound d τ lmin) (fieldLevel d τ lmin)
def opBound (d τ lmin : ℝ) :=
  pairConstant d τ (meanBound d τ lmin) (fieldLevel d τ lmin)
def blockBound (d τ lmin : ℝ) :=
  blockConstant d τ (meanBound d τ lmin) (fieldLevel d τ lmin)

/-- Joint application for both families of finite graphs. Choose the
mass shift using eventually_large and the high-mass threshold. The
additional parameter q can then vary from one to infinity. -/
theorem application [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : HighInput a b τ lmin) (ht : Large d τ) (hq : 1 ≤ q)
    {heat : Heat a.model} (he : HeatEquation heat)
    {Φ : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = a.model.law)
    {W : ℝ → Ω → I → ℝ} (hw : ∀ r ≥ q, Brownian a.model μ W r)
    (test : E →ₗ[ℝ] (I → ℝ)) (hc : ∀ f, TruePair.square a.ref.w (test f) ≤ ‖f‖^2)
    (ind : IndepFun Φ (W q) μ) (hn : Normal a.model μ (q/2) (W q)) :
    let X := a.model.linearField test Φ
    let N := a.model.linearField test (W q)
    (∀ i j, |(∫ φ, φ i * φ j ∂a.model.law) - a.ref.C i j| ≤ pairError d τ lmin) ∧
    (0 ≤ opBound d τ lmin ∧ 0 ≤ blockBound d τ lmin) ∧
    Scale.BlockMoment μ q (blockBound d τ lmin)
      (fun s ω => heat.size s (b.X Φ W s ω)) ∧
    (∀ f, MemLp (X f) 2 μ) ∧ (∀ f, MemLp (N f) 2 μ) ∧
    (∀ f, (∫ ω, N f ω ∂μ) = 0) ∧ (∀ f k, IndepFun (X f) (N k) μ) ∧
    (∀ f, (∫ ω, X f ω ^ 2 ∂μ) ≤ opBound d τ lmin * ‖f‖^2) ∧
    ∀ f, (∫ ω, N f ω ^ 2 ∂μ) ≤ q * ‖f‖^2 := by
  have y := x.criterion ht
  exact ⟨y.close,y.nonneg,y.blockMoment hq he hΦ hlaw hw,
    y.projections hq hΦ hlaw test hc ind hn⟩

/-- The true-law inputs in the continuous-linear-map convention of
Scale.StoppedModel, and the explicit discarded probability (sc:typical). -/
theorem Reference.Criterion.stopping [IsProbabilityMeasure μ]
    (x : Criterion a b τ h M) (hq : 1 ≤ q)
    {heat : Heat a.model} (he : HeatEquation heat)
    {Φ : Ω → I → ℝ} (hΦ : Measurable Φ) (hlaw : μ.map Φ = a.model.law)
    {W : ℝ → Ω → I → ℝ} (hw : ∀ r ≥ q, Brownian a.model μ W r) :
    let Y := fun s ω => ‖heat.J s (b.X Φ W s ω)‖
    Scale.DecreasingNorm heat.J ∧
      Scale.BlockMoment μ q (blockConstant d τ M h) Y ∧
      μ.real (Scale.typical q Y)ᶜ ≤ 2 * (16^128 * blockConstant d τ M h / q) := by
  have ht := heat.norm_block (X := b.X Φ W) hq (x.blockMoment hq he hΦ hlaw hw)
  exact ⟨heat.decreasingNorm,ht,Scale.typical_bound hq x.nonneg.2 ht⟩


end Application

end Ordered.TruePair
end
