-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionMaximal

/-! Resolvent path in the existing weighted-graph convention. Once the
spectral expansion is known at zero, all later kernels solve the shifted
column equation. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open TruePair Bulk
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Modes
variable {M : Modes (I → ℝ) I} {g : TruePair.Model I} {w : I → ℝ}

def rowCoord (M : Modes (I → ℝ) I) (s : ℝ) (i k : I) := M.r s k * M.b k i

lemma synth_row (M : Modes (I → ℝ) I) (s : ℝ) (i : I) :
    M.synth (M.rowCoord s i) = M.kernel s i := by
  funext j
  change (∑ k, M.rowCoord s i k • M.b k) j = _
  simp only [kernel, rowCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem kernel_comp (ho : M.Orthonormal w) (s t : ℝ) (i j : I) :
    TruePair.comp w (M.kernel s) (M.kernel t) i j =
      ∑ k, (M.r s k * M.r t k) * M.b k i * M.b k j := by
  have h : TruePair.comp w (M.kernel s) (M.kernel t) i j =
      smear w (M.kernel s i) (M.kernel t j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [M.symmetric t j k]
  rw [h,← M.synth_row t j,M.smear_synth,← M.synth_row s i]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : smear w (M.synth (M.rowCoord s i)) (M.b k) = M.rowCoord s i k := by
    rw [← M.project ho (M.rowCoord s i) k]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hk]
  unfold rowCoord
  ring

theorem kernel_deriv (ho : M.Orthonormal w) {s : ℝ} (hs : 0 ≤ s) (i j : I) :
    HasDerivAt (fun t => M.kernel t i j)
      (-TruePair.comp w (M.kernel s) (M.kernel s) i j) s := by
  rw [kernel_comp ho,← Finset.sum_neg_distrib]
  unfold kernel
  refine HasDerivAt.fun_sum fun k _ => ?_
  convert ((M.r_deriv hs k).mul_const (M.b k i)).mul_const (M.b k j) using 1
  ring

lemma kernel_resolvent (ho : M.Orthonormal w) {s : ℝ} (hs : 0 ≤ s) (i j : I) :
    M.kernel s i j =
      M.kernel 0 i j - s * TruePair.comp w (M.kernel 0) (M.kernel s) i j := by
  rw [kernel_comp ho,kernel,kernel, Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp := M.pos k
  have ht := add_pos_of_pos_of_nonneg hp hs
  simp only [r, add_zero]
  field_simp
  ring

def columnOp (g : TruePair.Model I) (i : I) : (I → ℝ) →ₗ[ℝ] ℝ :=
  (g.w i + ∑ j, g.J i j) • LinearMap.proj i - ∑ j, g.J i j • LinearMap.proj j

lemma column_apply (g : TruePair.Model I) (i : I) (x : I → ℝ) :
    columnOp g i x = (g.w i + ∑ j, g.J i j) * x i - (∑ j, g.J i j * x j) := by
  simp [columnOp, LinearMap.sum_apply]

theorem solves (ho : M.Orthonormal g.w) (hC : M.kernel 0 = g.C)
    {s : ℝ} (hs : 0 ≤ s) :
    Pair.Resolvent g.J (fun i => (1+s)*g.w i) (M.kernel s) := by
  intro k i
  let C := fun i j => g.C j i
  have h (j) : columnOp g k (C j) = Pair.delta k j := by
    rw [column_apply]
    exact g.free k j
  have he : (fun j => M.kernel s j i) = C i -
      s • ∑ l, (g.w l * M.kernel s l i) • C l := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, C]
    have hj := kernel_resolvent ho hs j i
    rw [hC] at hj
    refine hj.trans ?_
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hz := congrArg (columnOp g k) he
  rw [map_sub, map_smul, map_sum, h, column_apply] at hz
  simp only [map_smul,h,smul_eq_mul, Pair.delta, mul_ite, mul_zero,
    mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hz
  simp only [Pair.delta]
  linarith only [hz]

def path (ho : M.Orthonormal g.w) (hC : M.kernel 0 = g.C) : Block.Path g where
  C := M.kernel
  meas i j := by unfold kernel r; fun_prop
  solves _ hs := solves ho hC (zero_le_one.trans hs)
  sym s _ i j := M.symmetric s j i
  deriv _ hs := kernel_deriv ho (zero_le_one.trans hs)

end Modes
end Ordered.ScaleEvolution
end
