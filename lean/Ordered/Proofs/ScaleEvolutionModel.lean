-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionGibbs
public import Ordered.Proofs.ScaleEvolutionWiener

/-! # Finite-graph stopped scale construction, §§12–13

The graph, orthonormal spectral decomposition and scale threshold are fixed
in Concrete. Use Concrete.realize with a scalar Wiener measure and the
general stochastic rules. The model consumes the existing true-pair criterion,
the heat equation, a one-time Gaussian moment and the deterministic spatial
estimates. Both normalization constants are the actual log integrals. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

structure Concrete (I : Type) [Fintype I] (d q : ℝ) where
  a : TruePair.Reference.Data I d
  heat : TruePair.Block.Heat a.model
  M : Modes (I → ℝ) I
  ortho : M.Orthonormal a.model.w
  massOne : M.kernel 0 = a.model.C
  hq : 1 ≤ q

namespace Concrete
variable {d q : ℝ} (D : Concrete I d q)
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (B : Input D.M μ) (rules : StochasticRules (I → ℝ) I Ω)

def path := Modes.path (g := D.a.model) D.ortho D.massOne

def setup : Scheme (I → ℝ) (TruePair.Block.Heat.Target I) I Ω q :=
  B.scheme rules D.hq D.a.ref
    (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
    (fun i => (D.a.volume i).le) D.a.coupling D.heat.J D.heat.decreasingNorm
    (HeatNorm.joint D.heat (zero_lt_one.trans_le D.hq))
    (HeatNorm.lower D.heat (zero_lt_one.trans_le D.hq))

lemma gibbs :
    (D.setup B rules).trueLaw.map B.Φ = D.a.model.law := by
  let S := D.setup B rules
  have he : S.trueLaw.map B.Φ = tilt (D.M.normal (D.M.r 0))
      (ReferenceGraph.fieldWeight D.a S.F) :=
    S.full_marginal B.Φ_law
  have h : IsProbabilityMeasure S.trueLaw := S.true_probability
  have hm : Measurable B.Φ := S.measurable
  have hn := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable (μ := S.trueLaw)).mpr h
  rw [he] at hn
  exact he.trans (ReferenceGraph.gibbs D.a D.ortho D.massOne S.F hn)

def W (t : ℝ) (x : Ω) := D.M.synth (B.W t x)

lemma auxiliary :
    Motion B.W (D.setup B rules).trueLaw ∧
    IndepFun B.Φ B.brown (D.setup B rules).trueLaw := by
  let S := D.setup B rules
  have : IsProbabilityMeasure S.trueLaw := S.true_probability
  have : IsProbabilityMeasure (tilt μ (ReferenceGraph.fieldWeight D.a S.F ∘ B.Φ)) :=
    S.true_probability
  obtain ⟨he,hi⟩ := B.true_noise (ReferenceGraph.field_meas D.a S.F)
  exact ⟨B.motion he,hi⟩

omit [IsProbabilityMeasure μ] in
lemma observed : B.X = D.path.X B.Φ (D.W B) := by
  funext t x i
  exact D.M.observation D.ortho B t x i

lemma brownian (r : ℝ) (hr : q ≤ r) :
    Brownian D.a.model (D.setup B rules).trueLaw (D.W B) r := by
  have := (D.setup B rules).true_probability
  exact (D.auxiliary B rules).1.graph_brownian D.ortho
    (zero_le_one.trans (D.hq.trans hr))

variable {τ h m b c k n : ℝ} {N : Noise I → ℝ}

theorem true_moment (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) :
    BlockMoment (D.setup B rules).trueLaw q (blockConstant d τ m h)
      ((D.setup B rules).X.size D.heat.J) := by
  let S := D.setup B rules
  have : IsProbabilityMeasure S.trueLaw := S.true_probability
  have hh := (x.stopping D.hq he (Φ := B.Φ) S.measurable
    (D.gibbs B rules) (D.brownian B rules)).2.1
  rw [← D.observed B] at hh
  exact hh

/-- No additional path-space hypotheses. In particular neither an SDE
solution, action endpoint, local density comparison nor block maximum
is supplied as an argument. -/
def model (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (hn : HeatNorm.SingleMoment D.heat D.M q n)
    (e : (D.setup B rules).Estimates N b c k) :
    StoppedModel q (blockConstant d τ m h) (2^128 * (4*n))
      (4 * (b*c)^2) (k * (17*c)) (D.setup B rules).F (D.setup B rules).L :=
  (D.setup B rules).stopped e (D.true_moment B rules x he)
    (HeatNorm.free_block D.heat B D.hq hn)

theorem log_integrals :
    let S := D.setup B rules
    S.F = Real.log (∫ y, S.full y ∂D.M.normal (D.M.r 0)) ∧
    S.L = Real.log (∫ y, S.raw y ∂D.M.low q) :=
  ⟨(D.setup B rules).full_log B.Φ_law,
    (D.setup B rules).trial_log (B.X_law (zero_le_one.trans D.hq))⟩

theorem trial_projection (e : (D.setup B rules).Estimates N b c k) :
    (D.setup B rules).trialLaw.map (B.X q) =
      tilt (D.M.low q) (D.setup B rules).ψ :=
  (D.setup B rules).trial_marginal e.bound (B.X_law (zero_le_one.trans D.hq))

section Scalar

variable {P : Measure Wiener.Sample} [IsProbabilityMeasure P]
  (hP : IsBrownianReal Wiener.eval P)
  (calculus : StochasticRules (I → ℝ) I (I → Wiener.Sample))

/-- Use copies of just one scalar Wiener law. -/
def realize (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (hn : HeatNorm.SingleMoment D.heat D.M q n)
    (e : (D.setup (Wiener.input hP D.M) calculus).Estimates N b c k) :
    StoppedModel q (blockConstant d τ m h) (2^128 * (4*n))
      (4 * (b*c)^2) (k * (17*c)) (D.setup (Wiener.input hP D.M) calculus).F
      (D.setup (Wiener.input hP D.M) calculus).L :=
  D.model (Wiener.input hP D.M) calculus x he hn e

end Scalar
end Concrete

end Ordered.ScaleEvolution
end
