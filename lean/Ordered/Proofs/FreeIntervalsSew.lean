-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsCollar
public import Ordered.Proofs.FreeIntervalsModel

/-! §23. The two singular systems give a sewn matrix element equal to the
Hilbert–Schmidt square of the full half transfer. The remaining scalar
identification with a periodic law is separate. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open Pressure SlabTransfer LineOperator
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type} [Countable ι]

namespace System

theorem kernel_sum {U : Op μ} {k : Ω × Ω → ℝ} (h : Represents k U)
    (hm : MemLp k 2 (μ.prod μ)) (b : HilbertBasis ι ℂ (H μ)) :
    HasSum (fun i => ‖U.adjoint (b i)‖^2) (∫ p, k p ^ 2 ∂μ.prod μ) := by
  have hi := HS.integralKernel h.adjoint (HS.swap_mem hm)
  have he := HS.diagonal hi hi b
  have he' : ∫ p, (k ∘ Prod.swap) p * (k ∘ Prod.swap) p ∂μ.prod μ =
      ∫ p, k p ^ 2 ∂μ.prod μ := by
    simp_rw [pow_two]
    exact integral_prod_swap (μ := μ) (ν := μ) (fun p => k p * k p)
  rw [he'] at he
  apply Complex.hasSum_ofReal.mp
  refine he.congr_fun ?_
  intro i
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

/-- A change of summation between any Hilbert basis and the singular
vectors of the right collar. -/
theorem right_sum {K : Op μ} (Y : System K K.adjoint) (A : Op μ)
    {k : Ω × Ω → ℝ} (h : Represents k (A * K)) (hm : MemLp k 2 (μ.prod μ))
    (b : HilbertBasis ι ℂ (H μ)) :
    HasSum (fun j => singular K j ^ 2 * ‖A (Y.v j)‖^2)
      (∫ p, k p ^ 2 ∂μ.prod μ) := by
  let f := fun i j => singular K j^2 * ‖⟪b i,A (Y.v j)⟫_ℂ‖^2
  have h₁ (i) : HasSum (f i) (‖(A*K).adjoint (b i)‖^2) := by
    rw [show A*K = A.comp K from rfl, ContinuousLinearMap.adjoint_comp]
    refine (Y.norm (A.adjoint (b i))).congr_fun ?_
    intro j
    rw [ContinuousLinearMap.adjoint_inner_right,norm_inner_symm]
  have h₂ (j) : HasSum (fun i => f i j) (singular K j^2 * ‖A (Y.v j)‖^2) :=
    (b.hasSum_norm_inner_sq (A (Y.v j))).mul_left _
  have h₃ := kernel_sum h hm b
  have h₄ : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
      ⟨fun i => (h₁ i).summable,?_⟩
    exact h₃.summable.congr fun i => (h₁ i).tsum_eq.symm
  have h₅ : HasSum (fun i => ∑' j, f i j) (∫ p, k p ^ 2 ∂μ.prod μ) :=
    h₃.congr_fun fun i => (h₁ i).tsum_eq
  have h₆ : Summable (fun j => ∑' i, f i j) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp
      h₄.prod_symm |>.2
  rw [← h₅.tsum_eq,← h₄.tsum_comm]
  exact h₆.hasSum.congr_fun fun j => (h₂ j).tsum_eq.symm

theorem sew {L K R : Op μ} (X : System L L) (Y : System R R.adjoint)
    {l k r w : Ω × Ω → ℝ} (hl : Represents l L) (hk : Represents k K)
    (hr : Represents r R) (hw : Represents w (L*K*R))
    (ml : MemLp l 2 (μ.prod μ)) (mr : MemLp r 2 (μ.prod μ)) (mw : MemLp w 2 (μ.prod μ))
    (b : HilbertBasis ι ℂ (H μ)) :
    ⟪X.vector,Pressure.tensor K K Y.vector⟫_ℂ =
      (↑(∫ p, w p ^ 2 ∂μ.prod μ : ℝ) : ℂ) := by
  have hs := X.summable hl ml
  have ht := Y.summable hr.adjoint (HS.swap_mem mr)
  have he := ((Y.series ht).mapL (Pressure.tensor K K)).mapL (innerSL ℂ X.vector)
  refine he.unique ((Complex.hasSum_ofReal.mpr (Y.right_sum (L*K) hw mw b)).congr_fun ?_)
  intro i
  rw [innerSL_apply_apply,term,map_smul,square_map,inner_smul_right,
    X.test_left hs (real_image hk (Y.real i)),Complex.ofReal_mul]
  rfl

end System

namespace Flow.Regular
variable {Λ E I : Type} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : MeridianDensity.Rings E} {S : Slice P μ I} {F : Flow S ν}
  {V : ℝ → Energy S} (G : F.Regular V) {R : ℝ} {D : Traces}

def collars (hR : 0 < R) (b : HilbertBasis ι ℂ (H μ))
    (X : System (F.U G.profile 0 (leftCut R)) (F.U G.profile 0 (leftCut R)))
    (Y : System (F.U G.profile (rightCut R) (halfTime R))
      (F.U G.profile (rightCut R) (halfTime R)).adjoint)
    (hloop : (∫ p, F.kernel G.profile (halfTime_pos hR) p ^ 2 ∂μ.prod μ) = D.loop) :
    G.Collars R D := by
  obtain ⟨h₁,h₂,h₃⟩ := collar_lengths hR
  have hl : 0 < leftCut R := by linarith [halfTime_pos hR]
  have hr : rightCut R < halfTime R := by linarith [halfTime_pos hR]
  have ht := F.represents G.profile (halfTime_pos hR)
  rw [← F.split_pos G.profile (hl.trans h₂) hr,← F.split_pos G.profile hl h₂] at ht
  refine ⟨X.vector,Y.vector,
    X.collar (X.summable (F.represents G.profile hl) (F.kernel_mem G.profile hl)),
    Y.collar (Y.summable (F.represents G.profile hr).adjoint
      (HS.swap_mem (F.kernel_mem G.profile hr))),?_⟩
  rw [← hloop]
  exact X.sew Y (F.represents G.profile hl) (F.represents G.profile h₂)
    (F.represents G.profile hr) ht (F.kernel_mem G.profile hl)
    (F.kernel_mem G.profile hr) (F.kernel_mem G.profile (halfTime_pos hR)) b

end Flow.Regular

end Ordered.MeridianApprox.FreeIntervals
end
