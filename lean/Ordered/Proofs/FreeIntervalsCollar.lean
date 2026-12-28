-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsSegments

/-! §23. Construct real collar tensors from one-sided singular systems.
Only the usual quadratic identity for singular vectors is required.
In particular the nonzero singular vectors need not be a basis of the
whole space when the operator has a kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open Pressure SlabTransfer LineOperator UniformSpace
open scoped TensorProduct

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def RealVector (v : H μ) := ∀ᵐ x ∂μ, conj (v x) = v x

omit [IsProbabilityMeasure μ] in
theorem real_inner {u v : H μ} (hu : RealVector u) (hv : RealVector v) :
    conj ⟪u,v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  simp only [RCLike.inner_apply',hx,hy,map_mul]

theorem real_image {K : Op μ} {k : Ω × Ω → ℝ} (hk : Represents k K)
    {v : H μ} (hv : RealVector v) : RealVector (K v) := by
  filter_upwards [hk.rows.formula v] with x hx
  rw [hx.2,← integral_conj]
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  simp only [row,map_mul,Complex.conj_ofReal,hy]

/-- The positive singular numbers are those of K. For a left collar use
A = K, and for a right collar use A = K*. -/
structure System (K A : Op μ) where
  v : ℕ → H μ
  orth : Orthonormal ℂ v
  real : ∀ i, RealVector (v i)
  norm : ∀ u : H μ, HasSum (fun i => singular K i ^ 2 * ‖⟪v i,u⟫_ℂ‖ ^ 2) (‖A u‖ ^ 2)

namespace System

variable {K A : Op μ} (D : System K A)

def square (x : H μ) : Pair (H μ) (H μ) := ((x ⊗ₜ[ℂ] x : H μ ⊗[ℂ] H μ) : Pair _ _)

omit [IsProbabilityMeasure μ] in
theorem square_inner (x y : H μ) : ⟪square x,square y⟫_ℂ = ⟪x,y⟫_ℂ * ⟪x,y⟫_ℂ := by
  rw [square,square,Completion.inner_coe,TensorProduct.inner_tmul]

omit [IsProbabilityMeasure μ] in
theorem square_map (B : Op μ) (x : H μ) :
    Pressure.tensor B B (square x) = square (B x) := by
  rw [square,Pressure.tensor,ContinuousLinearMap.completion_apply_coe,TensorProduct.mapL_tmul]
  rfl

omit [IsProbabilityMeasure μ] in
theorem value (i : ℕ) : ‖A (D.v i)‖ ^ 2 = singular K i ^ 2 := by
  rw [← (D.norm (D.v i)).tsum_eq,tsum_eq_single i]
  · simp [inner_self_eq_norm_sq_to_K,D.orth.norm_eq_one]
  · intro j hj
    simp [D.orth.2 hj]

include D in
theorem summable {k : Ω × Ω → ℝ} (h : Represents k A) (hm : MemLp k 2 (μ.prod μ)) :
    Summable (fun i => singular K i ^ 2) := by
  have hB := HS.integralKernel h hm
  refine summable_of_sum_le (c := HS.size μ k ^ 2) (fun i => sq_nonneg _) ?_
  intro s
  simpa only [D.value] using hB.bessel D.orth s

def term (i : ℕ) := ((singular K i ^ 2 : ℝ) : ℂ) • square (D.v i)

def vector := ∑' i, D.term i

omit [IsProbabilityMeasure μ] in
theorem series (hs : Summable (fun i => singular K i ^ 2)) :
    HasSum D.term D.vector := by
  refine (Summable.of_norm ?_).hasSum
  refine hs.congr fun i => ?_
  simp only [term,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (singular K i)),
    square,Completion.norm_coe,TensorProduct.norm_tmul,D.orth.norm_eq_one,mul_one]

omit [IsProbabilityMeasure μ] in
theorem test (hs : Summable (fun i => singular K i ^ 2)) {u : H μ} (hu : RealVector u) :
    ⟪square u,D.vector⟫_ℂ = (↑(‖A u‖ ^ 2 : ℝ) : ℂ) := by
  have h := (D.series hs).mapL (innerSL ℂ (square u))
  refine h.unique ((Complex.hasSum_ofReal.mpr (D.norm u)).congr_fun ?_)
  intro i
  rw [innerSL_apply_apply,term,inner_smul_right,square_inner]
  have he : ⟪u,D.v i⟫_ℂ * ⟪u,D.v i⟫_ℂ = (↑(‖⟪D.v i,u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← norm_inner_symm (𝕜 := ℂ) u (D.v i),← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
      real_inner hu (D.real i)]
  rw [he,Complex.ofReal_mul]

omit [IsProbabilityMeasure μ] in
theorem test_left (hs : Summable (fun i => singular K i ^ 2)) {u : H μ} (hu : RealVector u) :
    ⟪D.vector,square u⟫_ℂ = (↑(‖A u‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm,D.test hs hu,Complex.conj_ofReal]

omit [IsProbabilityMeasure μ] in
theorem collar (hs : Summable (fun i => singular K i ^ 2)) :
    CollarKernel K D.vector := by
  have h := (D.series hs).mapL (innerSL ℂ D.vector)
  rw [innerSL_apply_apply,inner_self_eq_norm_sq_to_K] at h
  have he : (↑(‖D.vector‖^2 : ℝ) : ℂ) = (‖D.vector‖ : ℂ)^2 := by push_cast; rfl
  apply Complex.hasSum_ofReal.mp
  rw [he]
  refine h.congr_fun ?_
  intro i
  rw [innerSL_apply_apply,term,inner_smul_right,D.test_left hs (D.real i),D.value]
  push_cast
  ring

end System

end Ordered.MeridianApprox.FreeIntervals
end
