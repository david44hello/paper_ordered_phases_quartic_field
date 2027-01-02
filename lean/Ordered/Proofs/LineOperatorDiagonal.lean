-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorTrace

/-! Section 22. The diagonal trace sum on a separable slice space
equals the integral of the two kernels around the loop. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace HS
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K J : X × X → ℝ} {U V : H μ →L[ℂ] H μ} {ι : Type} [Countable ι]

omit [IsProbabilityMeasure μ] in
private theorem norm_integral (u v : H μ) :
    (∫ x, ‖⟪u x,v x⟫_ℂ‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  have ht := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (⇑u) (ENNReal.ofReal 2) μ by simpa using Lp.memLp u)
    (show MemLp (⇑v) (ENNReal.ofReal 2) μ by simpa using Lp.memLp v)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← Angular.l2_sq,
    Real.sqrt_sq (norm_nonneg _)] at ht
  simpa only [RCLike.inner_apply', norm_mul, Complex.norm_conj] using ht

private theorem row_sum (hu : IntegralKernel K U) (hv : IntegralKernel J V)
    (b : HilbertBasis ι ℂ (H μ)) :
    ∀ᵐ x ∂μ, (∑' i, ⟪U (b i) x,V (b i) x⟫_ℂ) =
      Complex.ofReal (∫ y, K (x,y) * J (x,y) ∂μ) := by
  filter_upwards [hu.row_mem,hv.row_mem,ae_all_iff.mpr (fun i => hu.rows (b i)),
    ae_all_iff.mpr (fun i => hv.rows (b i))] with x hx hy h₁ h₂
  refine Eq.trans ?_ ((b.tsum_inner_mul_inner (hy.toLp _) (hx.toLp _)).trans ?_)
  · apply tsum_congr
    intro i
    rw [RCLike.inner_apply', (h₁ i).2, (h₂ i).2, ← row_inner hx, ← row_inner hy,
      inner_conj_symm,mul_comm]
  · rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with y hx' hy'
    rw [RCLike.inner_apply',hx',hy']
    simp [column,mul_comm]

theorem diagonal (hu : IntegralKernel K U) (hv : IntegralKernel J V)
    (b : HilbertBasis ι ℂ (H μ)) :
    HasSum (fun i => ⟪U (b i),V (b i)⟫_ℂ)
      (Complex.ofReal (∫ p, K p * J p ∂μ.prod μ)) := by
  let F := fun i x => ⟪U (b i) x,V (b i) x⟫_ℂ
  have hi (i) : Integrable (F i) μ := L2.integrable_inner _ _
  have hb : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    refine summable_of_sum_le (c := size μ K * size μ J)
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun s => ?_
    exact (Finset.sum_le_sum (fun i _ => norm_integral (U (b i)) (V (b i)))).trans
      (pair_sum hu hv b.orthonormal b.orthonormal s)
  have h := hasSum_integral_of_summable_integral_norm hi hb
  have hj : Integrable (fun p => K p * J p) (μ.prod μ) := hu.sq.integrable_mul hv.sq
  rw [integral_congr_ae (row_sum hu hv b), integral_complex_ofReal, ← integral_prod _ hj] at h
  exact h

/-- The integral involves the reverse order of endpoints on the second
half, as required for a loop. The series is independent of the chosen basis. -/
theorem trace_product (hu : Represents K U) (hv : Represents J V)
    (hk : MemLp K 2 (μ.prod μ)) (hj : MemLp J 2 (μ.prod μ))
    (b : HilbertBasis ι ℂ (H μ)) :
    HasSum (fun i => ⟪b i,(U*V) (b i)⟫_ℂ)
      (Complex.ofReal (∫ p, K p.swap * J p ∂μ.prod μ)) := by
  have h := diagonal (integralKernel hu.adjoint (swap_mem hk)) (integralKernel hv hj) b
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  exact h

end HS
end Ordered.LineOperator
end
