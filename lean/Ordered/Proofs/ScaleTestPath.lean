-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCellProjection

/-! Realize the finite heat trajectory in the common space. Symmetry and row mass give contraction and the positive-time bound controls its values. -/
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

def evolved (u : H.I → ℝ) (t : ℝ) := Thermal.kAct H.mesh.G.w (H.mesh.G.kernel t) u

def flowTest (u : H.I → ℝ) (t : ℝ) := Real.exp (-t) • H.embed (H.evolved u t)

lemma flow_cont (u : H.I → ℝ) : Continuous (H.flowTest u) := by
  have he : Continuous (H.evolved u) := by
    refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (H.mesh.heat.continuous_p i j)).mul continuous_const
  exact (Real.continuous_exp.comp continuous_neg).smul
    (H.embed.continuous_of_finiteDimensional.comp he)

lemma flowTest_bound (u : H.I → ℝ) (ht : 0 < t) :
    ‖H.flowTest u t‖ ≤ ‖H.embed u‖ := by
  rw [flowTest,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))).trans ?_
  rw [norm_embed,norm_embed]
  have hp := Volume.schur H.mesh.valid.pos (by norm_num : (1:ℝ) ≤ 2)
    (H.mesh.heat.nonneg t ht.le) (H.mesh.heat.symm t ht.le) zero_le_one
    (fun i => (H.mesh.heat.markov t ht.le i).le) u
  simpa only [← mul_assoc,one_mul] using! hp

lemma kernel_act (u : H.I → ℝ) (x : X) (t : ℝ) :
    (∫ y, (H.cells.embedded t).val (x,y) * CellModes.read H.cells u y ∂ν) =
      CellModes.read H.cells (H.evolved u t) x := by
  let Q := H.cells
  let i := Q.site x
  let v := fun j => √(Q.density i) * H.mesh.G.kernel t i j * u j
  refine Eq.trans ?_ ((Q.sum_eq v).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change √(Q.density i) * H.mesh.G.kernel t i (Q.site y) * √(Q.density (Q.site y)) *
      (√(Q.density (Q.site y)) * u (Q.site y)) = _
    unfold v
    linear_combination √(Q.density i) * H.mesh.G.kernel t i (Q.site y) *
      u (Q.site y) * sq_sqrt (Q.density_pos H.mesh.valid (Q.site y)).le
  · change _ = √(Q.density i) * ∑ j, H.mesh.G.w j * H.mesh.G.kernel t i j * u j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold v; ring

lemma point_flow (u : H.I → ℝ) (x : X) (ht : 0 < t)
    (hD : ∀ i, √(H.cells.density i) ≤ m) :
    |CellModes.read H.cells (H.evolved u t) x| ≤
      m * (a * (1 + t ^ (-(3:ℝ)/2)) * (d+1) * ‖H.embed u‖) := by
  let i := H.cells.site x
  have hK (j : H.I) := H.mesh.heat.heat_bound _ ht i j
  have hw := H.mesh.valid.pos
  have hD' : 0 ≤ d := (Finset.sum_nonneg fun j _ => (hw j).le).trans H.mesh.vol
  have ha := H.mesh.heat.hA₀
  rw [CellModes.read,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul (hD i) ?_ (abs_nonneg _) ((sqrt_nonneg _).trans (hD i))
  change |smear H.mesh.G.w (H.mesh.G.kernel t i) u| ≤ _
  rw [norm_embed]
  refine (Volume.cauchy hw _ u).trans (mul_le_mul_of_nonneg_right ?_ (Volume.nonneg hw _ _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Volume.square_real hw,mul_pow]
  have hv : ∑ j, H.mesh.G.w j ≤ (d+1)^2 := H.mesh.vol.trans (by nlinarith [sq_nonneg d])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (H.mesh.heat.nonneg _ ht.le i j) (hK j) 2) (hw j).le).trans_eq
      (mul_comm ..)

end Grid

end Ordered.ScaleEvolution
end
