-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionApplication
public import Ordered.Proofs.ScaleObserved

/-! # Single-graph scale evolution and regression

This module imports the complete construction. For the comparison alone
import ScaleEvolutionApplication. The existing ScaleEvolution supplies the
upstream polynomial results to Scale, which defines StoppedModel.

* Concrete.ofGradients constructs StoppedModel from a reference graph,
  a weighted spectral expansion at mass one, a scalar Wiener law,
  StochasticRules, the TruePair criterion, HeatEquation and Gradients.
* Concrete.uniform compares the projected measures and log integrals.
* Concrete.observation packages the matching regression on the same paths.
  The deterministic test condition identifies the smoothed test with the
  graph resolvent. No limiting law for a family of graphs is used here.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Concrete
variable {d q τ h m : ℝ} (D : Concrete I d q)
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (B : Input D.M μ) (rules : StochasticRules (I → ℝ) I Ω)

theorem normal_at_start :
    Normal D.a.model (D.setup B rules).trueLaw (q/2) (D.W B q) := by
  have hp : 0 ≤ q := zero_le_one.trans D.hq
  have := (D.setup B rules).true_probability
  have hh := (D.auxiliary B rules).1.graph_normal D.ortho (show 0 ≤ q/2 by positivity)
  rw [show 2*(q/2) = q by ring] at hh
  exact hh

theorem independent_at_start :
    IndepFun B.Φ (D.W B q) (D.setup B rules).trueLaw := by
  have h := (D.auxiliary B rules).2
  have hi := h.comp measurable_id
    (show Measurable (fun z : ℝ → I → ℝ => D.M.synth (z q)) from
      D.M.synth.continuous.measurable.comp (measurable_pi_apply q))
  simpa only [Function.comp_def,id_eq,Input.brown,max_eq_right (zero_le_one.trans D.hq)]
    using! hi

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (x : TruePair.Reference.Criterion D.a D.path τ h m)
  (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, TruePair.square D.a.ref.w (test f) ≤ ‖f‖^2)

def regression (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, TruePair.square D.a.ref.w (test f) ≤ ‖f‖^2) :
    ScaleMatching.Regression (D.setup B rules).trueLaw V q (pairConstant d τ m h) := by
  have hp := (D.setup B rules).true_probability
  have hs := x.projections D.hq (Φ := B.Φ) (D.setup B rules).measurable
    (D.gibbs B rules) test ht (D.independent_at_start B rules) (D.normal_at_start B rules)
  exact ⟨D.a.model.linearField test B.Φ, D.a.model.linearField test (D.W B q),
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

lemma read_full (f : V) (z : Ω) :
    (D.regression B rules x test ht).Φ f z = TruePair.smear D.a.ref.w (test f) (B.Φ z) :=
  rfl

lemma smear_move (f y : I → ℝ) :
    TruePair.smear D.a.model.w (TruePair.Block.act D.a.model (D.M.kernel q) f) y =
      TruePair.smear D.a.model.w f (TruePair.Block.act D.a.model (D.M.kernel q) y) := by
  simp only [TruePair.Block.act,TruePair.smear,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.M.symmetric q i j]
  ring

/-- If the test is the weighted resolvent of f, the regression's low
reading equals the original f evaluated against X_q. -/
theorem read_low (f : I → ℝ) (g : V)
    (hg : test g = TruePair.Block.act D.a.model (D.M.kernel q) f) (z : Ω) :
    (D.regression B rules x test ht).low g z = TruePair.smear D.a.ref.w f (B.X q z) := by
  change TruePair.smear D.a.model.w (test (q • g)) (B.Φ z) +
      TruePair.smear D.a.model.w (test g) (D.W B q z) =
      TruePair.smear D.a.model.w f (B.X q z)
  rw [map_smul]
  have he : TruePair.smear D.a.model.w (q • test g) (B.Φ z) +
      TruePair.smear D.a.model.w (test g) (D.W B q z) =
      TruePair.smear D.a.model.w (test g) (q • B.Φ z + D.W B q z) := by
    simp only [TruePair.smear,Pi.add_apply,Pi.smul_apply, smul_eq_mul,
      mul_add,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hg,D.smear_move, D.observed B]
  rfl

section Observation

open ScaleMatching

variable {l : ℕ} (v : Fin l → HeatTest V) (j : ℕ)
  {P : Measure Wiener.Sample} [IsProbabilityMeasure P]

def readings (z : I → ℝ) (i : Fin l) :=
  TruePair.smear D.a.ref.w (test ((v i).test j)) z

lemma readings_meas : Measurable (D.readings test v j) :=
  Measurable.of_eval fun _ => TruePair.measurable_smear _ _

/-- Interface to ScaleObserved. The only identification of the smoothing
operator required here is deterministic, on the specified finite list.
The supplied laws are projections of graph measures, with no path-space
conditions imposed on them. -/
def observation {c k : ℝ}
    (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (e : D.Gradients c k)
    (ht : ∀ f, TruePair.square D.a.ref.w (test f) ≤ ‖f‖^2)
    (hr : ∀ i, test (resolvent q ((v i).heat j)) =
      TruePair.Block.act D.a.model (D.M.kernel q) (test ((v i).test j)))
    {α β : ProbabilityMeasure (Fin l → ℝ)}
    (hα : D.a.model.law.map (D.readings test v j) = α.toMeasure)
    (hβ : D.lowLaw.map (D.readings test v j) = β.toMeasure)
    (hP : IsBrownianReal Wiener.eval P)
    (calcRules : StochasticRules (I → ℝ) I (I → Wiener.Sample)) :
    Observation q (blockConstant d τ m h) (2^128 * (4*normalConstant d))
      (4 * ((d+1)*(128*((d+1)*c)))^2) (k * (17*(128*((d+1)*c))))
      (pairConstant d τ m h) v j α β := by
  let B := Wiener.input hP D.M
  let S := D.experiment hP calcRules
  let Y := D.readings test v j
  have hm : Measurable Y := D.readings_meas test v j
  have hf : Measurable B.Φ := S.measurable
  have hl : Measurable (B.X q) := S.X.meas q
  have ha : S.trueLaw.map (Y ∘ B.Φ) = α.toMeasure := by
    rw [← Measure.map_map hm hf, show S.trueLaw.map B.Φ = _ from D.gibbs B calcRules]
    exact hα
  have hb : S.trialLaw.map (Y ∘ B.X q) = β.toMeasure := by
    have hs : S.trialLaw.map (B.X q) = D.lowLaw :=
      D.low_projection B calcRules (D.spatial hP calcRules e).estimates.bound
    rw [← Measure.map_map hm hl,hs]
    exact hβ
  exact ⟨S.F,S.L,D.ofGradients hP calcRules x he e,
    D.regression B calcRules x test ht,Y ∘ B.Φ,Y ∘ B.X q,hm.comp hf,hm.comp hl,ha,hb,
    fun _ _ => rfl,fun i z => (D.read_low B calcRules x test ht _ _ (hr i) z).symm⟩

/-- Choose the two graph projections as probabilities, deriving both
normalizations at every q ≥ 1 before taking any limits. -/
theorem projected_observation {c k : ℝ}
    (x : TruePair.Reference.Criterion D.a D.path τ h m)
    (he : HeatEquation D.heat) (e : D.Gradients c k)
    (ht : ∀ f, TruePair.square D.a.ref.w (test f) ≤ ‖f‖^2)
    (hr : ∀ i, test (resolvent q ((v i).heat j)) =
      TruePair.Block.act D.a.model (D.M.kernel q) (test ((v i).test j)))
    (hP : IsBrownianReal Wiener.eval P)
    (calcRules : StochasticRules (I → ℝ) I (I → Wiener.Sample)) :
    ∃ α β : ProbabilityMeasure (Fin l → ℝ),
      D.a.model.law.map (D.readings test v j) = α.toMeasure ∧
      D.lowLaw.map (D.readings test v j) = β.toMeasure ∧
      Nonempty (Observation q (blockConstant d τ m h) (2^128 * (4*normalConstant d))
        (4 * ((d+1)*(128*((d+1)*c)))^2) (k * (17*(128*((d+1)*c))))
        (pairConstant d τ m h) v j α β) := by
  let B := Wiener.input hP D.M
  let S := D.setup B calcRules
  have es := (D.spatial hP calcRules e).estimates
  have hm : Measurable (B.X q) := S.X.meas q
  have hlow : IsProbabilityMeasure D.lowLaw := by
    rw [← D.low_projection B calcRules es.bound]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (S.law es.bound).1
  have hread := (D.readings_meas test v j).aemeasurable (μ := D.lowLaw)
  let α : ProbabilityMeasure (Fin l → ℝ) :=
    ⟨D.a.model.law.map (D.readings test v j),
      (Measure.isProbabilityMeasure_map_iff
        (D.readings_meas test v j).aemeasurable).mpr inferInstance⟩
  let β : ProbabilityMeasure (Fin l → ℝ) :=
    ⟨D.lowLaw.map (D.readings test v j), (Measure.isProbabilityMeasure_map_iff hread).mpr hlow⟩
  exact ⟨α, β, rfl, rfl, ⟨D.observation test v j x he e ht hr
    (α := α) (β := β) rfl rfl hP calcRules⟩⟩

end Observation

end Concrete

end Ordered.ScaleEvolution
end
