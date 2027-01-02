-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCommonFamily
public import Ordered.Proofs.ScaleGramDistance
public import Ordered.Proofs.ScaleMeshGraph
public import Ordered.Proofs.LatitudeHeatResolvent

/-! Isometric embedding of a graph basis and its rank-one kernels into a common volume space. -/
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

def read (x : I → ℝ) (z : X) := √(Q.density (Q.site z)) * x (Q.site z)

theorem mem (x : I → ℝ) : MemLp (read Q x) 2 ν := by
  let f := fun i => √(Q.density i)*x i
  exact MemLp.of_bound (Q.step f).aestronglyMeasurable (∑ i, ‖f i‖)
    (ae_of_all _ fun z => Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_univ (Q.site z)))

def lift (x : I → ℝ) : Lp ℝ 2 ν := (mem Q x).toLp _

lemma lift_ae (x : I → ℝ) : ⇑(lift Q x) =ᵐ[ν] read Q x := (mem Q x).coeFn_toLp

theorem scalar (x : I → ℝ) (y : J → ℝ) :
    ⟪lift Q x,lift R y⟫ = ∫ z, read Q x z * read R y z ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lift_ae Q x,lift_ae R y] with z hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem inner (hg : G.Valid) (x y : I → ℝ) :
    ⟪lift Q x,lift Q y⟫ = smear G.w x y := by
  rw [scalar]
  have he (z : X) : read Q x z * read Q y z = Q.density (Q.site z) *
      (x (Q.site z) * y (Q.site z)) := by
    rw [read,read,mul_mul_mul_comm,mul_self_sqrt (Q.density_pos hg _).le]
  simp_rw [he]
  rw [Q.sum_eq (fun i => x i*y i)]
  simp only [smear,mul_assoc]

def basis (M : Modes (I → ℝ) I) (i : I) := lift Q (M.b i)

theorem ortho (hg : G.Valid) {M : Modes (I → ℝ) I} (ho : M.Orthonormal G.w) :
    Orthonormal ℝ (basis Q M) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [basis,basis,inner Q hg]
  exact (ho i j).trans (by simp [e,Pi.single_apply,eq_comm])

def kernel (K : I → I → ℝ) (z : X × X) :=
  √(Q.density (Q.site z.1)) * K (Q.site z.1) (Q.site z.2) * √(Q.density (Q.site z.2))

theorem kernel_mem (K : I → I → ℝ) : MemLp (kernel Q K) 2 (ν.prod ν) :=
  Q.pair_mem (fun i j => √(Q.density i) * K i j * √(Q.density j)) 2

def matrix (K : I → I → ℝ) := (kernel_mem Q K).toLp _

theorem matrix_ae (K : I → I → ℝ) :
    ⇑(matrix Q K) =ᵐ[ν.prod ν] kernel Q K := (kernel_mem Q K).coeFn_toLp

def rankOne (x : I → ℝ) := matrix Q (fun i j => x i*x j)

theorem rankOne_ae (x : I → ℝ) :
    ⇑(rankOne Q x) =ᵐ[ν.prod ν] fun z => read Q x z.1 * read Q x z.2 := by
  refine (matrix_ae Q _).trans (ae_of_all _ fun z => ?_)
  unfold kernel read
  ring

theorem tensor (x : I → ℝ) (y : J → ℝ) :
    ⟪rankOne Q x,rankOne R y⟫ = ⟪lift Q x,lift R y⟫^2 := by
  rw [L2.inner_def,scalar,sq,← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [rankOne_ae Q x,rankOne_ae R y] with z hx hy
  rw [hx,hy,Real.inner_apply]
  ring

end CellModes

end Ordered.ScaleEvolution
end
