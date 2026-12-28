-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairDriver
public import Ordered.Proofs.TruePairInverse

/-! The remaining noise fields of ScaleMatching.Regression in the
normalization used for the true process. The observation at scale q
uses the same physical sample and auxiliary noise. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open ProbabilityTheory
open Ordered.TruePair.Block

namespace Projection
variable {I Ω V : Type} [Fintype I] [MeasurableSpace Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure Ω} {g : Model I} {q : ℝ}

lemma normal_sq : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at h
  simpa using h

lemma stats {Z : Ω → I → ℝ} (h : Normal g μ (q/2) Z) (hq : 0 ≤ q) (f : I → ℝ) :
    let N := smear g.w f ∘ Z
    MemLp N 2 μ ∧ (∫ ω, N ω ∂μ) = 0 ∧ (∫ ω, N ω ^ 2 ∂μ) = q * square g.w f := by
  let N := smear g.w f ∘ Z
  let c := Real.sqrt (Block.variance (q/2) g.w f)
  have hm : Measurable N := (measurable_smear _ _).comp h.meas
  have hp : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  have he : μ.map N = (gaussianReal 0 1).map (fun x => c*x) := h.proj f
  have hi : MemLp N 2 μ := by
    have h' : MemLp id 2 (μ.map N) := by
      rw [he,memLp_map_measure_iff (by fun_prop) (by fun_prop)]
      exact hp.const_mul c
    exact (memLp_map_measure_iff (by fun_prop) hm.aemeasurable).mp h'
  refine ⟨hi,?_,?_⟩
  · have he' := integral_map (μ := μ) hm.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable)
    rw [he,integral_map (by fun_prop) (by fun_prop),integral_const_mul,integral_id_gaussianReal,
      mul_zero] at he'
    exact he'.symm
  · have he' := integral_map (μ := μ) hm.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x^2) _ by fun_prop)
    rw [he,integral_map (by fun_prop) (by fun_prop)] at he'
    simp_rw [mul_pow,integral_const_mul,normal_sq,mul_one] at he'
    have heq : c ^ 2 = q * square g.w f := by
      unfold c
      rw [Real.sq_sqrt (var_pos g (by positivity) f),Block.variance]
      ring
    exact he'.symm.trans heq

/-- Use the linearField from Model.Close.regression for both projections.
These four conclusions complement its fieldL2 and pairBound. -/
theorem noise (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, square g.w (test f) ≤ ‖f‖^2)
    {Φ Z : Ω → I → ℝ} (ind : IndepFun Φ Z μ)
    (hn : Normal g μ (q/2) Z) (hq : 0 ≤ q) :
    let X := g.linearField test Φ
    let N := g.linearField test Z
    (∀ f, MemLp (N f) 2 μ) ∧ (∀ f, (∫ ω, N f ω ∂μ) = 0) ∧
    (∀ f k, IndepFun (X f) (N k) μ) ∧
    ∀ f, (∫ ω, N f ω ^ 2 ∂μ) ≤ q * ‖f‖^2 :=
  ⟨fun f => (stats hn hq (test f)).1,fun f => (stats hn hq (test f)).2.1,
    fun f k => ind.comp (measurable_smear g.w (test f)) (measurable_smear g.w (test k)),
    fun f => (stats hn hq (test f)).2.2.le.trans (mul_le_mul_of_nonneg_left (ht f) hq)⟩

lemma transpose (g : Model I) (K : Kernel I) (hs : ∀ i j, K i j = K j i) (f x : I → ℝ) :
    smear g.w f (Block.act g K x) = smear g.w (Block.act g K f) x := by
  simp only [Block.act,smear,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

omit [MeasurableSpace Ω] in
/-- Once the embedding identifies the scale-q resolvent on a test, the
pointwise smooth observation field in the regression is automatic. -/
theorem low_eq (b : Block.Path g) (hq : 1 ≤ q) (test : V →ₗ[ℝ] (I → ℝ))
    (Φ : Ω → I → ℝ) (W : ℝ → Ω → I → ℝ)
    {f k : V} (hk : test k = Block.act g (b.C q) (test f)) (ω : Ω) :
    smear g.w (test f) (b.X Φ W q ω) =
      g.linearField test Φ (q • k) ω + g.linearField test (W q) k ω := by
  rw [Block.Path.X,transpose _ _ (b.sym q hq),← hk]
  change smear _ _ _ = smear g.w (test (q • k)) (Φ ω) + smear g.w (test k) (W q ω)
  simp only [map_smul,smear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end Projection
end Ordered.TruePair
end
