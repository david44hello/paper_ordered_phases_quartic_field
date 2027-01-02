-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientUniform
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Common white noise on a countable family of vectors. Use the standard
Gaussian on each finite span. Its scalar projections give projectivity,
including for singular Gram matrices. Gaussianity on the product is
expressed through all finite restrictions. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal InnerProductSpace
namespace Ordered.ScaleEvolution

namespace CommonWhite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma standard_mean (a : E) :
    (∫ x, ⟪a,x⟫_ℝ ∂stdGaussian E) = 0 := by
  let L : E →L[ℝ] ℝ := innerSL ℝ a
  change (∫ x, L x ∂stdGaussian E) = 0
  exact (L.integral_comp_id_comm IsGaussian.integrable_id).trans (by
    rw [integral_id_stdGaussian,map_zero])

lemma standard_second (a b : E) :
    (∫ x, ⟪a,x⟫_ℝ * ⟪b,x⟫_ℝ ∂stdGaussian E) = ⟪a,b⟫_ℝ := by
  have h := (covarianceBilin_apply (μ := stdGaussian E)
    IsGaussian.memLp_two_id a b).symm
  have hz : (∫ x, id x ∂stdGaussian E) = 0 := integral_id_stdGaussian
  rw [covarianceBilin_stdGaussian,innerSL_apply_apply] at h
  simpa only [hz,sub_zero] using h

lemma standard_law (a : E) :
    (stdGaussian E).map (fun x => ⟪a,x⟫_ℝ) =
      gaussianReal 0 (‖a‖ ^ 2).toNNReal := by
  let L : E →L[ℝ] ℝ := innerSL ℝ a
  have hg : HasGaussianLaw (fun x => ⟪a,x⟫_ℝ) (stdGaussian E) := by
    change HasGaussianLaw (⇑L) (stdGaussian E)
    exact ⟨L.continuous.measurable.aemeasurable,inferInstance⟩
  have hv : Var[fun x => ⟪a,x⟫_ℝ; stdGaussian E] = ‖a‖ ^ 2 := by
    rw [variance_eq_integral hg.aemeasurable,standard_mean]
    simpa only [sub_zero,real_inner_self_eq_norm_sq,sq] using standard_second a a
  rw [hg.map_eq_gaussianReal,standard_mean,hv]

end

variable {I : Type} [Fintype I]

/-- The scalar projection formula allows arbitrary lists of coordinates,
with repetitions and with zero coefficients. -/
structure Gram (v : I → E) (μ : Measure (I → ℝ)) : Prop where
  gaussian : IsGaussian μ
  mean : ∀ i, (∫ x, x i ∂μ) = 0
  second : ∀ i j, (∫ x, x i * x j ∂μ) = ⟪v i,v j⟫_ℝ
  projection : ∀ (J : Type) [Fintype J] (f : J → I) (a : J → ℝ),
    μ.map (fun x => ∑ j, a j * x (f j)) =
      gaussianReal 0 (‖∑ j, a j • v (f j)‖ ^ 2).toNNReal

theorem finite_law (v : I → E) :
    ∃ μ : ProbabilityMeasure (I → ℝ), Gram v μ.toMeasure := by
  let S := Submodule.span ℝ (range v)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range v)
  let _ : MeasurableSpace S := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let u : I → S := fun i => ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
  let L : S →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i => innerSL ℝ (u i)
  have hm := L.continuous.measurable
  have hp : IsProbabilityMeasure ((stdGaussian S).map L) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨⟨(stdGaussian S).map L,hp⟩,?_⟩
  change Gram v ((stdGaussian S).map L)
  refine ⟨inferInstance,?_,?_,?_⟩
  · intro i
    have hi : Measurable (fun x : I → ℝ => x i) := measurable_pi_apply i
    rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
    exact standard_mean (u i)
  · intro i j
    have hij : Measurable (fun x : I → ℝ => x i * x j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    rw [integral_map hm.aemeasurable hij.aestronglyMeasurable]
    exact standard_second (u i) (u j)
  · intro J _ f a
    let F := fun x : I → ℝ => ∑ j, a j * x (f j)
    have hF : Measurable F :=
      Finset.measurable_fun_sum _ fun j _ =>
        measurable_const.mul (measurable_pi_apply (f j))
    let w : S := ∑ j, a j • u (f j)
    have hw : S.subtypeL w = ∑ j, a j • v (f j) := by
      unfold w
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul S.subtypeL (a j) (u (f j))
    have he : F ∘ L = fun x => ⟪w,x⟫_ℝ := by
      funext x
      change (∑ j, a j * ⟪u (f j),x⟫_ℝ) = ⟪∑ j, a j • u (f j),x⟫_ℝ
      simp only [sum_inner,real_inner_smul_left]
    change ((stdGaussian S).map L).map F = _
    rw [Measure.map_map hF hm,he,← hw]
    exact standard_law w

/-- Equality of all real projections determines a finite coordinate law. -/
lemma ext_of_sums {μ ν : Measure (I → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : I → ℝ, μ.map (fun x => ∑ i, a i * x i) =
      ν.map (fun x => ∑ i, a i * x i)) : μ = ν := by
  let L : (I → ℝ) → EuclideanSpace ℝ I := WithLp.toLp 2
  have hL : Measurable L := (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable
  have he : μ.map L = ν.map L := by
    apply Measure.ext_of_charFun
    funext t
    have ht : (fun x : I → ℝ => ⟪L x,t⟫_ℝ) =
        fun x => ∑ i, t i * x i := by
      funext x
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ⟪x i,t i⟫_ℝ = t i * x i
      simp [mul_comm]
    rw [charFun_map_eq_charFun_map_inner_one (hL.aemeasurable (μ := μ)) t,
      charFun_map_eq_charFun_map_inner_one (hL.aemeasurable (μ := ν)) t,
      ht,h (fun i => t i)]
  have hh := congrArg (Measure.map (readModes I)) he
  rw [Measure.map_map (readModes I).continuous.measurable hL,
    Measure.map_map (readModes I).continuous.measurable hL] at hh
  change μ.map id = ν.map id at hh
  simpa only [Measure.map_id] using hh

omit [Fintype I] in
theorem Gram.reindex {J : Type} [Fintype J] {v : I → E}
    {μ : ProbabilityMeasure (I → ℝ)} {ν : ProbabilityMeasure (J → ℝ)}
    (hμ : Gram v μ.toMeasure) (f : J → I) (hν : Gram (v ∘ f) ν.toMeasure) :
    ν.toMeasure = μ.toMeasure.map (fun x j => x (f j)) := by
  have hm : Measurable (fun (x : I → ℝ) j => x (f j)) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  apply ext_of_sums
  intro a
  have ha : Measurable (fun x : J → ℝ => ∑ j, a j * x j) :=
    Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  rw [Measure.map_map ha hm]
  exact (hν.projection J id a).trans (hμ.projection J f a).symm

/-- A common realization of the centered Gaussian readings with the
prescribed Gram matrix on every finite set of indices. -/
theorem exists_common_white {ι : Type} [Countable ι] [CompleteSpace E] (v : ι → E) :
    ∃ μ : ProbabilityMeasure (ι → ℝ),
      (∀ u : Finset ι, HasGaussianLaw (fun x : ι → ℝ => u.restrict x) μ.toMeasure) ∧
      (∀ i, (∫ x, x i ∂μ.toMeasure) = 0) ∧
      ∀ i j, (∫ x, x i * x j ∂μ.toMeasure) = ⟪v i,v j⟫_ℝ := by
  have hf (u : Finset ι) : ∃ ν : ProbabilityMeasure (↥u → ℝ),
      Gram (fun i : ↥u => v i.val) ν.toMeasure :=
    finite_law _
  choose ν hν using hf
  let M := fun u => (ν u).toMeasure
  have hp : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) M := by
    intro A B hBA
    let e : ↥B → ↥A := fun j => ⟨j.val,hBA j.property⟩
    exact (hν A).reindex e (hν B)
  have : ∀ u, IsProbabilityMeasure (M u) := fun u => (ν u).property
  let μ : ProbabilityMeasure (ι → ℝ) :=
    ⟨projectiveLimit M hp,(isProjectiveLimit_projectiveLimit hp).isProbabilityMeasure⟩
  have hm (u : Finset ι) : μ.toMeasure.map u.restrict = (ν u).toMeasure :=
    isProjectiveLimit_projectiveLimit hp u
  refine ⟨μ,fun u => ?_,fun i => ?_,fun i j => ?_⟩
  · refine ⟨u.measurable_restrict.aemeasurable,?_⟩
    change IsGaussian (μ.toMeasure.map u.restrict)
    rw [hm u]
    exact (hν u).gaussian
  · let u : Finset ι := {i}
    let a : ↥u := ⟨i,by simp [u]⟩
    have ha : Measurable (fun x : ↥u → ℝ => x a) := measurable_pi_apply a
    have hh := (hν u).mean a
    rw [← hm u,integral_map u.measurable_restrict.aemeasurable
      ha.aestronglyMeasurable] at hh
    exact hh
  · let u : Finset ι := {i,j}
    let a : ↥u := ⟨i,by simp [u]⟩
    let b : ↥u := ⟨j,by simp [u]⟩
    have hab : Measurable (fun x : ↥u → ℝ => x a * x b) :=
      (measurable_pi_apply a).mul (measurable_pi_apply b)
    have hh := (hν u).second a b
    rw [← hm u,integral_map u.measurable_restrict.aemeasurable
      hab.aestronglyMeasurable] at hh
    exact hh

/-- Every finite family of readings is jointly Gaussian, including
lists which use the same coordinate more than once. -/
theorem readings {ι : Type} {μ : Measure (ι → ℝ)}
    (h : ∀ u : Finset ι, HasGaussianLaw (fun x : ι → ℝ => u.restrict x) μ)
    (f : I → ι) : HasGaussianLaw (fun (x : ι → ℝ) i => x (f i)) μ := by
  let u := Finset.univ.image f
  let e : I → ↥u := fun i => ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let L : (↥u → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥u => ℝ) (e i)
  exact (h u).map_fun L

end CommonWhite

end Ordered.ScaleEvolution
end
