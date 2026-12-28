-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorConvergence
public import Ordered.Proofs.LineOperatorKernel
public import Ordered.Proofs.SlabTransferBlocks

/-! Section 22. Bessel's inequality on almost every row identifies
a Hilbert–Schmidt bound on the actual slice operator. Signed differences
are included. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace HS
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K J : X × X → ℝ} {U V : H μ →L[ℂ] H μ}

structure IntegralKernel (K : X × X → ℝ) (U : H μ →L[ℂ] H μ) : Prop where
  meas : Measurable K
  sq : MemLp K 2 (μ.prod μ)
  rows : ∀ v : H μ, ∀ᵐ x ∂μ,
    Integrable (row K v x) μ ∧ U v x = ∫ y, row K v x y ∂μ

theorem integralKernel (h : Represents K U) (hk : MemLp K 2 (μ.prod μ)) :
    IntegralKernel K U := ⟨h.meas,hk,h.rows.formula⟩

omit [IsProbabilityMeasure μ] in
theorem IntegralKernel.sub (h : IntegralKernel K U) (g : IntegralKernel J V) :
    IntegralKernel (K-J) (U-V) := by
  refine ⟨h.meas.sub g.meas,h.sq.sub g.sq,fun v => ?_⟩
  filter_upwards [h.rows v,g.rows v,Lp.coeFn_sub (U v) (V v)] with x hx hy he
  have heq : row (K-J) v x = fun y => row K v x y - row J v x y := by
    funext y
    simp [row,sub_mul]
  rw [heq]
  refine ⟨hx.1.sub hy.1, ?_⟩
  change (U v - V v) x = _
  rw [he, Pi.sub_apply, hx.2, hy.2, integral_sub hx.1 hy.1]

theorem swap_mem (hk : MemLp K 2 (μ.prod μ)) :
    MemLp (K ∘ Prod.swap) 2 (μ.prod μ) :=
  hk.comp_measurePreserving Measure.measurePreserving_swap

theorem size_swap (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ) :
    size μ (K ∘ Prod.swap) = size μ K := by
  unfold size
  exact congrArg Real.sqrt (integral_prod_swap (fun p => K p ^ 2))

def column (K : X × X → ℝ) (x : X) (y : X) : ℂ := K (x,y)

theorem IntegralKernel.row_mem (h : IntegralKernel K U) :
    ∀ᵐ x ∂μ, MemLp (column K x) 2 μ := by
  filter_upwards [h.sq.integrable_sq.prod_right_ae] with x hx
  have hm : Measurable (column K x) :=
    (h.meas.comp (measurable_const.prodMk measurable_id)).complex_ofReal
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simpa only [column, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hx

omit [IsProbabilityMeasure μ] in
theorem row_inner {x : X} (hx : MemLp (column K x) 2 μ) (v : H μ) :
    ⟪hx.toLp _, v⟫_ℂ = ∫ y, row K v x y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y hy
  rw [RCLike.inner_apply', hy]
  simp [column,row]

omit [IsProbabilityMeasure μ] in
theorem row_norm {x : X} (hx : MemLp (column K x) 2 μ) :
    ‖hx.toLp _‖ ^ 2 = ∫ y, K (x,y)^2 ∂μ := by
  rw [Angular.l2_sq]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y hy
  simp [hy,column]

/-- Uniform Hilbert–Schmidt estimate on every finite orthonormal system. -/
theorem IntegralKernel.bessel (h : IntegralKernel K U)
    {ι : Type} {v : ι → H μ} (hv : Orthonormal ℂ v) (s : Finset ι) :
    ∑ l ∈ s, ‖U (v l)‖ ^ 2 ≤ (size μ K) ^ 2 := by
  have hi := h.sq.integrable_sq
  rw [size, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    integral_prod _ hi]
  simp_rw [Angular.l2_sq]
  have h₁ (l : ι) : Integrable (fun x => ‖U (v l) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [← integral_finsetSum _ (fun l _ => h₁ l)]
  refine integral_mono_ae (integrable_finsetSum _ (fun l _ => h₁ l))
    hi.integral_prod_left ?_
  have hs : ∀ᵐ x ∂μ, ∀ l ∈ s,
      U (v l) x = ∫ y, row K (v l) x y ∂μ :=
    (ae_ball_iff s.countable_toSet).mpr fun l _ => (h.rows _).mono fun _ hy => hy.2
  filter_upwards [h.row_mem,hs] with x hx he
  rw [← row_norm hx]
  refine (Finset.sum_congr rfl ?_).trans_le (hv.sum_inner_products_le (hx.toLp _))
  intro l hl
  rw [norm_inner_symm,row_inner hx,he l hl]

theorem IntegralKernel.bound (h : IntegralKernel K U)
    {ι : Type} {v : ι → H μ} (hv : Orthonormal ℂ v) (s : Finset ι) :
    Real.sqrt (∑ l ∈ s, ‖U (v l)‖ ^ 2) ≤ size μ K :=
  (Real.sqrt_le_sqrt (h.bessel hv s)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))

end HS
end Ordered.LineOperator
end
