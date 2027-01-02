-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorHilbert

/-! Section 22. Split intervals. The trace norm is expressed as
the supremum of absolute matrix sums over pairs of finite orthonormal
systems. The bound applies to the actual composed operators. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace HS

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K J : X × X → ℝ} {U V : H μ →L[ℂ] H μ}

def traceNorm (T : H μ →L[ℂ] H μ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : Fin n → H μ) (v : Fin n → H μ) (_ : Orthonormal ℂ u) (_ : Orthonormal ℂ v),
    ENNReal.ofReal (∑ i, ‖⟪u i,T (v i)⟫_ℂ‖)

omit [IsProbabilityMeasure μ] in
theorem traceNorm_add (S T : H μ →L[ℂ] H μ) :
    traceNorm (S + T) ≤ traceNorm S + traceNorm T := by
  refine iSup_le fun n => iSup_le fun u => iSup_le fun v => iSup_le fun hu => iSup_le fun hv => ?_
  have hb (R : H μ →L[ℂ] H μ) :
      ENNReal.ofReal (∑ i, ‖⟪u i,R (v i)⟫_ℂ‖) ≤ traceNorm R := by
    unfold traceNorm
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v
      (le_iSup_of_le hu (le_iSup_of_le hv le_rfl))))
  refine le_trans ?_ (add_le_add (hb S) (hb T))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← Finset.sum_add_distrib]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖⟪u i,S (v i) + T (v i)⟫_ℂ‖ ≤ _
  rw [inner_add_right]
  exact norm_add_le _ _

theorem pair_sum {ι : Type} (hu : IntegralKernel K U) (hv : IntegralKernel J V)
    {u v : ι → H μ} (h₁ : Orthonormal ℂ u) (h₂ : Orthonormal ℂ v) (s : Finset ι) :
    (∑ i ∈ s, ‖U (u i)‖ * ‖V (v i)‖) ≤ size μ K * size μ J :=
  (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖U (u i)‖) (fun i => ‖V (v i)‖)).trans
    (mul_le_mul (hu.bound h₁ s) (hv.bound h₂ s) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem traceNorm_product (hu : IntegralKernel (K ∘ Prod.swap) U.adjoint)
    (hv : IntegralKernel J V) :
    traceNorm (U * V) ≤ ENNReal.ofReal (size μ K * size μ J) := by
  refine iSup_le fun n => iSup_le fun u => iSup_le fun v => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  have he := pair_sum hu hv h₁ h₂ Finset.univ
  rw [size_swap] at he
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum fun i _ => ?_).trans he
  change ‖⟪u i,U (V (v i))⟫_ℂ‖ ≤ _
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact norm_inner_le_norm _ _

theorem trace_finite (hu : Represents K U) (hv : Represents J V)
    (hk : MemLp K 2 (μ.prod μ)) (hj : MemLp J 2 (μ.prod μ)) :
    traceNorm (U * V) < ∞ :=
  (traceNorm_product (integralKernel hu.adjoint (swap_mem hk)) (integralKernel hv hj)).trans_lt
    ENNReal.ofReal_lt_top

theorem traceNorm_difference {K' J' : X × X → ℝ} {U' V' : H μ →L[ℂ] H μ}
    (hu : IntegralKernel (K ∘ Prod.swap) U.adjoint)
    (hv : IntegralKernel J V)
    (hu' : IntegralKernel (K' ∘ Prod.swap) U'.adjoint)
    (hv' : IntegralKernel J' V') :
    traceNorm (U' * V' - U * V) ≤
      ENNReal.ofReal (size μ (K'-K) * size μ (J'-J)) +
      ENNReal.ofReal (size μ (K'-K) * size μ J) +
      ENNReal.ofReal (size μ K * size μ (J'-J)) := by
  have hdu : IntegralKernel ((K'-K) ∘ Prod.swap) (U'-U).adjoint := by
    rw [map_sub]
    exact hu'.sub hu
  have hdv := hv'.sub hv
  rw [show U' * V' - U * V = (U'-U)*(V'-V) + (U'-U)*V + U*(V'-V) by
    simp only [sub_mul,mul_sub]; abel]
  exact (traceNorm_add _ _).trans (add_le_add
    ((traceNorm_add _ _).trans (add_le_add
      (traceNorm_product hdu hdv) (traceNorm_product hdu hv)))
    (traceNorm_product hu hdv))

/-- The split must be respected by the approximation so that both
factors converge in the kernel L² norm. -/
theorem trace_convergence {ι : Type} {a : Filter ι}
    {K' J' : ι → X × X → ℝ} {U' V' : ι → H μ →L[ℂ] H μ}
    (hu : Represents K U) (hv : Represents J V)
    (hk : MemLp K 2 (μ.prod μ)) (hj : MemLp J 2 (μ.prod μ))
    (hu' : ∀ i, Represents (K' i) (U' i)) (hv' : ∀ i, Represents (J' i) (V' i))
    (hk' : ∀ i, MemLp (K' i) 2 (μ.prod μ)) (hj' : ∀ i, MemLp (J' i) 2 (μ.prod μ))
    (ht : Tendsto (fun i => size μ (K' i-K)) a (𝓝 0))
    (hs : Tendsto (fun i => size μ (J' i-J)) a (𝓝 0)) :
    Tendsto (fun i => traceNorm (U' i * V' i - U * V)) a (𝓝 0) := by
  have h := (((ENNReal.continuous_ofReal.tendsto _).comp (ht.mul hs)).add
    ((ENNReal.continuous_ofReal.tendsto _).comp (ht.mul_const (size μ J)))).add
    ((ENNReal.continuous_ofReal.tendsto _).comp (hs.const_mul (size μ K)))
  simp only [Function.comp_def,mul_zero,zero_mul,ENNReal.ofReal_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun i => ?_
  exact traceNorm_difference (integralKernel hu.adjoint (swap_mem hk)) (integralKernel hv hj)
    (integralKernel (hu' i).adjoint (swap_mem (hk' i))) (integralKernel (hv' i) (hj' i))

end HS
end Ordered.LineOperator
end
