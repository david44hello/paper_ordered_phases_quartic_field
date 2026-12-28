-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorDensity
public import Ordered.Proofs.SlabTransferKernel

/-! Section 22. The integral operator associated to a square-integrable
slice kernel. The Hilbert–Schmidt estimate holds for differences without
any sign restriction on their kernels. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {K J : X × X → ℝ}
  {U V : H μ →L[ℂ] H μ}

namespace HS

def size (μ : Measure X) (K : X × X → ℝ) :=
  Real.sqrt (∫ p, K p ^ 2 ∂μ.prod μ)

private def tensor (u v : H μ) (p : X × X) := ‖u p.1‖ * ‖v p.2‖

omit [IsProbabilityMeasure μ] in
private theorem tensor_meas (u v : H μ) : Measurable (tensor u v) :=
  ((Lp.stronglyMeasurable u).measurable.norm.comp measurable_fst).mul
    ((Lp.stronglyMeasurable v).measurable.norm.comp measurable_snd)

omit [IsProbabilityMeasure μ] in
private theorem tensor_mem (u v : H μ) : MemLp (tensor u v) 2 (μ.prod μ) := by
  have hi (x : H μ) := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  rw [memLp_two_iff_integrable_sq (tensor_meas u v).aestronglyMeasurable]
  simpa only [tensor,mul_pow] using (hi u).mul_prod (hi v)

private theorem tensor_norm (u v : H μ) :
    Real.sqrt (∫ p, tensor u v p ^ 2 ∂μ.prod μ) = ‖u‖ * ‖v‖ := by
  simp only [tensor,mul_pow]
  rw [integral_prod_mul (fun x => ‖u x‖^2) (fun y => ‖v y‖^2),
    ← Angular.l2_sq, ← Angular.l2_sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

omit [IsProbabilityMeasure μ] in
private theorem norm_formula (K : X × X → ℝ) (u v : H μ) (p : X × X) :
    ‖form K u v p‖ = |K p| * tensor u v p := by
  simp only [form,tensor,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]

omit [IsProbabilityMeasure μ] in
theorem integrable (hk : MemLp K 2 (μ.prod μ)) (u v : H μ) :
    Integrable (form K u v) (μ.prod μ) := by
  refine (hk.norm.integrable_mul (tensor_mem u v)).mono' ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hk.aestronglyMeasurable).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u).comp_fst).mul (Lp.aestronglyMeasurable v).comp_snd)
  · exact ae_of_all _ fun p => (norm_formula K u v p).le

theorem bound (hk : MemLp K 2 (μ.prod μ)) (u v : H μ) :
    ‖∫ p, form K u v p ∂μ.prod μ‖ ≤ size μ K * ‖u‖ * ‖v‖ := by
  have hp : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all _ fun p => abs_nonneg (K p))
    (ae_of_all _ fun p => show 0 ≤ tensor u v p from mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hk.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using tensor_mem u v)
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_formula]
  rw [mul_assoc, ← tensor_norm u v, size, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two,sq_abs] using h

/-- Distance of represented operators is bounded by the L² distance
of their kernels. -/
theorem op_sub (hu : Represents K U) (hv : Represents J V)
    (hk : MemLp (K - J) 2 (μ.prod μ)) : ‖U - V‖ ≤ size μ (K - J) := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (Real.sqrt_nonneg _)
  intro x y hx hy
  apply (RCLike.re_le_norm _).trans
  rw [norm_inner_symm, show (U-V) x = U x - V x by rfl, inner_sub_right,
    ← hu.matrix, ← hv.matrix, ← integral_sub (hu.integrable y x) (hv.integrable y x)]
  have he : (fun p => form K y x p - form J y x p) = form (K-J) y x := by
    funext p
    simp [form,sub_mul]
  rw [he]
  simpa only [hx,hy,mul_one,size] using bound hk y x

def sesq (hk : MemLp K 2 (μ.prod μ)) : H μ →ₗ⋆[ℂ] H μ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v => ∫ y, form K u v y ∂μ.prod μ)
    (by
      intro u w v
      rw [← integral_add (integrable hk u v) (integrable hk w v)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add u w)] with y hy
      simp only [Function.comp_apply, Pi.add_apply] at hy
      simp only [form, hy, map_add, add_mul, mul_add])
    (by
      intro c u v
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c u)] with y hy
      simp only [Function.comp_apply, Pi.smul_apply] at hy
      simp only [form, hy, smul_eq_mul, map_mul]
      ring)
    (by
      intro u v w
      rw [← integral_add (integrable hk u v) (integrable hk u w)]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add v w)] with y hy
      simp only [Function.comp_apply, Pi.add_apply] at hy
      simp only [form, hy, mul_add])
    (by
      intro c u v
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c v)] with y hy
      simp only [Function.comp_apply, Pi.smul_apply] at hy
      simp only [form, hy, smul_eq_mul, RingHom.id_apply]
      ring)

/-- Riesz realization on the slice Hilbert space. -/
def operator (hk : MemLp K 2 (μ.prod μ)) : H μ →L[ℂ] H μ :=
  (InnerProductSpace.continuousLinearMapOfBilin
    ((sesq hk).mkContinuous₂ (size μ K) (bound hk))).adjoint

theorem operator_matrix (hk : MemLp K 2 (μ.prod μ)) (u v : H μ) :
    ⟪u, operator hk v⟫_ℂ = ∫ y, form K u v y ∂μ.prod μ := by
  rw [operator, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem represents (hk : MemLp K 2 (μ.prod μ)) (hm : Measurable K)
    (hn : ∀ p, 0 ≤ K p) : Represents K (operator hk) :=
  ⟨hm,hn,integrable hk,fun u v => (operator_matrix hk u v).symm⟩

end HS
end Ordered.LineOperator
end
