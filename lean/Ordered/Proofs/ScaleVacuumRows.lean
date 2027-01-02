-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVacuumIncrement
public import Ordered.Proofs.ScaleSiteRandom

/-! The free row estimate on each heat window controls both increments entering the shifted vacuum expansion. -/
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
variable (H : Grid ν d a b)

def graphAt (hq : 1 ≤ q) := Site.current (H.mesh.concrete hq) q

def blockCost (d a q : ℝ) :=
  let D := Physical.allowance a d
  let B := varianceCap d a q
  D + q*D + B + 6*d*B + 4*q

include H in
omit [IsFiniteMeasure ν] in
theorem block_cost (hq : 1 ≤ q) :
    let D := Physical.allowance a d
    let B := varianceCap d a q
    D ≤ blockCost d a q ∧ q*D ≤ blockCost d a q ∧ B ≤ blockCost d a q ∧
    D + 6*d*B ≤ blockCost d a q ∧ 4*q ≤ blockCost d a q := by
  have hd := H.mesh.bounds.nonneg
  have hc := H.mesh.base_nonneg
  have hv : 0 ≤ varianceCap d a q := by
    unfold varianceCap freeConst Scale.Graph.sliceBound
    positivity
  dsimp only [blockCost]
  constructor
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) hv) (by positivity)) (by positivity)
  exact ⟨by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hc) hv],
    by linarith [mul_nonneg (zero_le_one.trans hq) hd,
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hc) hv],
    by linarith [mul_nonneg (zero_le_one.trans hq) hd],
    by linarith [mul_nonneg (zero_le_one.trans hq) hd,
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hc) hv]⟩

omit [IsFiniteMeasure ν] in
lemma change_abs (hq : 1 ≤ q) (i j : H.I) :
    |(H.graphAt hq).Q i j| ≤ varianceCap d a q := by
  let B := H.mesh.concrete hq
  change |B.a.model.C i j-B.path.C q i j| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (B.path.c_le hq i j))]
  exact (regular B.path B.a.heat rfl rfl).change q hq i j

omit [IsFiniteMeasure ν] in
lemma graph_bounds (hq : 1 ≤ q) : (H.graphAt hq).Bounds (blockCost d a q) := by
  have hb := H.mesh.blocks.sizes
  have h := H.block_cost hq
  refine ⟨hb.nonneg.trans h.1,hb.weight,hb.volume.trans h.1,fun i => (hb.lam i).trans h.1,
    fun i => ?_⟩
  refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans h.2.2.2.1)
  · have ht := hb.beta i
    simpa only [Scale.Graph.beta,Scale.Graph.D,Scale.Graph.Q,Physical.Data.graph,Mesh.scale,
      sub_self,mul_zero,sub_zero] using! ht
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    have hlam : |(H.graphAt hq).lam i| ≤ d :=
      (abs_of_pos (H.mesh.positive i)).le.trans (H.mesh.upper i)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlam (by norm_num)) (H.change_abs hq i i)
      (abs_nonneg _) (mul_nonneg (by norm_num) H.mesh.base_nonneg)

omit [IsFiniteMeasure ν] in
lemma var_row (hq : 1 ≤ q) (j k : H.I) :
    (H.graphAt hq).covDiff j k ∈ Icc 0
      (q * Modes.displacement H.mesh.G.w H.mesh.valid.C j k) := by
  have hv := Modes.variance_bounds H.ortho (zero_le_one.trans hq) j k
  rw [Modes.variance,H.mass_one] at hv
  exact hv

lemma row_reorder {J : Type} [Fintype J] (w : J → ℝ) (A K : J → J → ℝ) :
    Scale.triple w (fun i j k => A j k * (K i j-K i k)^2) =
      Scale.pair w (fun j k => A j k * Modes.displacement w K j k) := by
  rw [Scale.triple_cycle w (fun j k i => A j k * (K i j-K i k)^2)]
  simp only [Scale.triple,Scale.pair,Modes.displacement,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

end Grid

end Ordered.ScaleEvolution
end
