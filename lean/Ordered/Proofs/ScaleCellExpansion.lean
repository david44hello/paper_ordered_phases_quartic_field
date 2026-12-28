-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCellMode

/-! Finite spectral expansion of a matrix kernel on the common space. A rank-one product contributes the square of its scalar overlap. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
namespace CellModes
variable {X J : Type} [MeasurableSpace X] [Fintype J] {ν : Measure X} [IsFiniteMeasure ν]
    {G : Mesh I} {H : Mesh J} (Q : Cells ν G) (R : Cells ν H)

theorem expansion (M : Modes (I → ℝ) I) (s : ℝ) :
    matrix Q (M.kernel s) = ∑ i, M.r s i • rankOne Q (M.b i) := by
  apply Lp.ext
  refine (matrix_ae Q _).trans (EventuallyEq.symm ?_)
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : I) : ⇑(M.r s i • rankOne Q (M.b i)) =ᵐ[ν.prod ν]
      M.r s i • (fun z : X × X => read Q (M.b i) z.1 * read Q (M.b i) z.2) :=
    (Lp.coeFn_smul _ _).trans ((rankOne_ae Q _).const_smul _)
  refine (eventuallyEq_sum (s := Finset.univ) fun i _ => h i).trans (ae_of_all _ fun z => ?_)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,kernel,read,Modes.kernel,
    Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mix (M : Modes (I → ℝ) I) (N : Modes (J → ℝ) J) (s : ℝ) :
    ⟪matrix Q (M.kernel s), matrix R (N.kernel s)⟫ =
      ∑ i, ∑ j, Overlap.weights (basis Q M) (basis R N) i j * M.r s i * N.r s j := by
  rw [expansion,expansion,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,tensor]
  unfold Overlap.weights basis
  ring

theorem matrix_sq (hg : G.Valid) {M : Modes (I → ℝ) I} (ho : M.Orthonormal G.w) (s : ℝ) :
    ‖matrix Q (M.kernel s)‖^2 = ∑ i, M.r s i^2 := by
  rw [← real_inner_self_eq_norm_sq,mix]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Overlap.weights
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,(ortho Q hg ho).1 i]
    ring
  · intro j _ hj
    rw [orthonormal_iff_ite.mp (ortho Q hg ho)]
    simp [Ne.symm hj]
  · simp

theorem distance (hg : G.Valid) (hk : H.Valid)
    {M : Modes (I → ℝ) I} {N : Modes (J → ℝ) J}
    (ho : M.Orthonormal G.w) (hn : N.Orthonormal H.w) (s : ℝ) :
    Overlap.discrepancy (basis Q M) (basis R N) M N s =
      ‖matrix Q (M.kernel s) - matrix R (N.kernel s)‖^2 := by
  rw [norm_sub_sq_real,matrix_sq Q hg ho,matrix_sq R hk hn,mix]
  unfold Overlap.discrepancy Overlap.cost
  ring

end CellModes

end Ordered.ScaleEvolution
end
