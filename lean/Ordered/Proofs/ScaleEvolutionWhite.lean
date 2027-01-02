-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionRotation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! A concrete choice of the averaging law, using Mathlib standard
normal coordinates without any additional Gaussian moment assumptions. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

def white (I : Type) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance white_probability : IsProbabilityMeasure (white I) := by
  unfold white
  infer_instance

def readModes (I : Type) [Fintype I] : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).toContinuousLinearMap

lemma white_eq : white I = (stdGaussian (EuclideanSpace ℝ I)).map (readModes I) := by
  rw [← map_pi_eq_stdGaussian,Measure.map_map (readModes I).continuous.measurable
    (PiLp.continuous_toLp _ _).measurable]
  exact Measure.map_id.symm

theorem white_standard (I : Type) [Fintype I] : Standard (white I) := by
  rw [white_eq]
  let E := EuclideanSpace ℝ I
  let L := readModes I
  let γ := stdGaussian E
  refine Standard.of_gaussian _ ?_ ?_
  · erw [integral_map L.continuous.measurable.aemeasurable
      measurable_id.aestronglyMeasurable]
    exact (L.integral_comp_id_comm IsGaussian.integrable_id).trans (by
      rw [integral_id_stdGaussian, map_zero])
  · intro i l
    let b := EuclideanSpace.basisFun I ℝ i
    obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective (l.comp L)
    have hv' (x : E) : ⟪v,x⟫_ℝ = l (L x) := by
      change (InnerProductSpace.toDual ℝ E v) x = _
      rw [hv]
      rfl
    have h := (covarianceBilin_apply (μ := γ) IsGaussian.memLp_two_id b v).symm
    have hz : (∫ x, id x ∂γ) = 0 := integral_id_stdGaussian
    erw [integral_map L.continuous.measurable.aemeasurable
      (((measurable_pi_apply i).mul l.continuous.measurable).aestronglyMeasurable)]
    have hbi (x : E) : ⟪b,x⟫_ℝ = L x i := EuclideanSpace.basisFun_inner I ℝ x i
    rw [show covarianceBilin γ = innerSL ℝ from covarianceBilin_stdGaussian,
      innerSL_apply_apply, real_inner_comm, hv' b] at h
    simp only [hz, sub_zero, hbi, hv'] at h
    have he : L b = e i := by
      simp only [b, EuclideanSpace.basisFun_apply]
      rfl
    rw [he] at h
    exact h

end Ordered.ScaleEvolution
end
