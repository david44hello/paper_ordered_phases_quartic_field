-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionMotion
public import Ordered.Proofs.ScaleEvolutionNorm

/-! Realization of the auxiliary Brownian input of TruePair under the
terminal tilt, in graph coordinates with graph volume weights. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory TruePair TruePair.Block
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Modes
variable {w : I → ℝ} {M : Modes (I → ℝ) I}

lemma synth_surjective (ho : M.Orthonormal w) : Function.Surjective M.synth := by
  have hi : Function.Injective M.synth.toLinearMap := by
    intro y z he
    change M.synth y = M.synth z at he
    funext i
    rw [← M.project ho y i, ← M.project ho z i, he]
  exact LinearMap.surjective_of_injective hi

lemma smear_synth (M : Modes (I → ℝ) I) (w f y : I → ℝ) :
    smear w f (M.synth y) = ∑ i, smear w f (M.b i) * y i := by
  have he (i) : M.synth y i = ∑ j, y j * M.b j i := by
    change (∑ j, y j • M.b j) i = _
    simp [Finset.sum_apply]
  simp only [smear,he,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem parseval (ho : M.Orthonormal w) (f : I → ℝ) :
    (∑ i, smear w f (M.b i) ^ 2) = square w f := by
  obtain ⟨y,rfl⟩ := synth_surjective ho f
  have h (i) : smear w (M.synth y) (M.b i) = y i := by
    rw [← M.project ho y i]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he := M.smear_synth w (M.synth y) y
  simp_rw [h] at he ⊢
  simp only [square,smear,pow_two, mul_assoc] at he ⊢
  exact he.symm

end Modes

namespace Motion
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : ℝ → Ω → I → ℝ} (h : Motion W μ) {a : ℝ}
include h

omit [IsProbabilityMeasure μ] in
lemma test_second {s : ℝ} (hs : 0 ≤ s) (c : I → ℝ) :
    (∫ x, (∑ i, c i * W s x i) ^ 2 ∂μ) = s * ∑ i, c i ^ 2 := by
  let F := fun i j x => c i * c j * (W s x i * W s x j)
  have hi (i j) (_ : j ∈ Finset.univ) : Integrable (F i j) μ :=
    ((h.L2 hs i).integrable_mul (h.L2 hs j)).const_mul _
  have he (x) : (∑ i, c i * W s x i) ^ 2 = ∑ i, ∑ j, F i j x := by
    rw [pow_two,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold F; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]
  simp only [F, integral_const_mul, h.second s hs s le_rfl]
  simp [e,Pi.single_apply]
  ring

omit [IsProbabilityMeasure μ] in
theorem graph_normal {g : TruePair.Model I} {M : Modes (I → ℝ) I}
    (ho : M.Orthonormal g.w) (ha : 0 ≤ a) :
    Normal g μ a (fun x => M.synth (W (2*a) x)) := by
  refine ⟨M.synth.continuous.measurable.comp (h.meas _), fun f => ?_⟩
  let L : (I → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := smear g.w f
    map_add' := by intros; simp [smear,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intros
      simp only [smear,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  }
  have hs : 0 ≤ 2*a := by positivity
  let Z := fun x => smear g.w f (M.synth (W (2*a) x))
  have hg : HasGaussianLaw Z μ := (h.normal hs).map_fun (L.comp M.synth)
  have hz : (∫ x, Z x ∂μ) = 0 := by
    change (∫ x, L.comp M.synth (W (2*a) x) ∂μ) = 0
    rw [(L.comp M.synth).integral_comp_comm (h.normal hs).integrable,h.mean _ hs,map_zero]
  have hv : Var[Z; μ] = Block.variance a g.w f := by
    rw [variance_eq_integral hg.aemeasurable,hz]
    simp only [sub_zero,Z,M.smear_synth]
    rw [h.test_second hs,Modes.parseval ho f]
    rfl
  change μ.map Z = _
  rw [hg.map_eq_gaussianReal,hz,hv,gaussianReal_map_const_mul, mul_zero,mul_one]
  congr 1
  ext
  simp [Real.sq_sqrt (var_pos g ha f),Real.toNNReal_of_nonneg (var_pos g ha f)]

theorem graph_driver (M : Modes (I → ℝ) I) (ha : 0 ≤ a) :
    ∃ ℱ : Filtration (↥(Icc a (2*a))) m,
      Driver (fun s : ↥(Icc a (2*a)) => fun x => M.synth (W s.val x)) ℱ μ := by
  let r := fun s : ↥(Icc a (2*a)) => s.val
  have hr (s) : 0 ≤ r s := ha.trans s.property.1
  refine ⟨Filtration.natural (fun s => W (r s)) (fun _ => (h.meas _).stronglyMeasurable),
    fun x => M.synth.continuous.comp ((h.cont x).comp_continuous continuous_subtypeVal hr),
    fun s => M.synth.continuous.measurable.comp (h.meas _), ?_, ?_⟩
  · intro f
    exact h.martingale r (f.toContinuousLinearMap.comp M.synth) hr (fun _ _ hst => hst)
  · intro f s
    let L := f.toContinuousLinearMap.comp M.synth
    have hg := (h.normal (hr s)).isGaussian_map
    have hi := ((Test.linear L).pow 128).integrable (μ.map (W (r s)))
    exact hi.comp_measurable (h.meas _)

theorem graph_brownian {g : TruePair.Model I} {M : Modes (I → ℝ) I}
    (ho : M.Orthonormal g.w) (ha : 0 ≤ a) :
    Brownian g μ (fun s x => M.synth (W s x)) a :=
  ⟨h.graph_normal ho ha,h.graph_driver M ha⟩

end Motion
end Ordered.ScaleEvolution
end
