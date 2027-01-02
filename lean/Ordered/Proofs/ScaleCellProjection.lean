-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSampleSequence

/-! Recover a test on the grid by the orthogonal projection onto the graph modes. Its weighted norm is at most the continuum norm. -/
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
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
open ScaleMatching
variable (H : Grid ν d a b) {t : ℝ}

def coefficientsOf : Lp ℝ 2 ν →ₗ[ℝ] (H.I → ℝ) where
  toFun f i := ⟪H.frame i,f⟫
  map_add' f g := by ext i; simp [inner_add_right]
  map_smul' x f := by ext i; simp [real_inner_smul_right]

def restrictTest : Lp ℝ 2 ν →ₗ[ℝ] (H.I → ℝ) :=
  H.system.synth.toLinearMap.comp H.coefficientsOf

theorem restrict_lift (u : H.I → ℝ) :
    H.restrictTest (CellModes.lift H.cells u) = u := by
  obtain ⟨y,rfl⟩ := Modes.synth_surjective H.ortho u
  refine congrArg H.system.synth ?_
  funext i
  change ⟪CellModes.lift H.cells (H.system.b i),CellModes.lift H.cells (H.system.synth y)⟫ = y i
  rw [CellModes.inner _ H.mesh.valid]
  exact H.system.project H.ortho y i

theorem restrict_bound (f : Lp ℝ 2 ν) :
    TruePair.square H.mesh.G.w (H.restrictTest f) ≤ ‖f‖^2 := by
  rw [← Modes.parseval H.ortho]
  have he (i : H.I) : smear H.mesh.G.w (H.restrictTest f) (H.system.b i) = ⟪H.frame i,f⟫ := by
    refine Eq.trans ?_ (H.system.project H.ortho (H.coefficientsOf f) i)
    change smear H.mesh.G.w (H.restrictTest f) (H.system.b i) =
      smear H.mesh.G.w (H.system.b i) (H.restrictTest f)
    unfold smear
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  simpa only [Real.norm_eq_abs,sq_abs] using
    H.orthonormal.sum_inner_products_le (s := Finset.univ) f

def embed : (H.I → ℝ) →ₗ[ℝ] Lp ℝ 2 ν where
  toFun := CellModes.lift H.cells
  map_add' u v := by
    apply Lp.ext
    refine (CellModes.lift_ae _ _).trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_add _ _).trans (((CellModes.lift_ae _ _).add
      (CellModes.lift_ae _ _)).trans (ae_of_all _ fun x => ?_))
    simp [CellModes.read,mul_add]
  map_smul' c u := by
    apply Lp.ext
    refine (CellModes.lift_ae _ _).trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_smul _ _).trans (((CellModes.lift_ae _ _).const_smul _).trans
      (ae_of_all _ fun x => ?_))
    simp [CellModes.read,mul_left_comm]

theorem norm_embed (u : H.I → ℝ) : ‖H.embed u‖ = Volume.lp H.mesh.G.w 2 u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Volume.nonneg H.mesh.valid.pos _ _)).mp
  rw [← real_inner_self_eq_norm_sq,Volume.square_real H.mesh.valid.pos]
  change ⟪CellModes.lift H.cells u,CellModes.lift H.cells u⟫ = _
  rw [CellModes.inner _ H.mesh.valid]
  simp only [smear,TruePair.square,sq,mul_assoc]

end Grid

end Ordered.ScaleEvolution
end
