-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVacuumRows
public import Ordered.Proofs.ScaleShiftWindow

/-! Shifted dyadic blocks for the vacuum estimates. Their constants can depend on the fixed scale, while the pathwise comparison uses the original uniform constants. -/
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

def vacuumBlocks (hq : 1 ≤ q) : (H.graphAt hq).HeatBlocks (blockCost d a q) where
  C₁ := Windows.slice H.mesh.G.kernel
  K₁ := Windows.shifted H.mesh.G.kernel q
  one := H.mesh.blocks.one.trans (H.block_cost hq).1
  sizes := H.graph_bounds hq
  sumC := H.mesh.sum
  sumK i j := by
    change HasSum _ (H.system.kernel q i j)
    rw [H.shifted hq]
    exact Windows.shifted_sum H.mesh.heat (zero_le_one.trans hq) i j
  small n i j := (Windows.shifted_range H.mesh.heat (zero_le_one.trans hq) n i j).1
  le n i j := (Windows.shifted_range H.mesh.heat (zero_le_one.trans hq) n i j).2
  symm := Windows.symm H.mesh.heat
  sup n i j := (H.mesh.blocks.sup n i j).trans
    (div_le_div_of_nonneg_right (H.block_cost hq).1 (Scale.radius_pos n).le)
  row n i := (H.mesh.blocks.row n i).trans
    (mul_le_mul_of_nonneg_right (H.block_cost hq).1 (sq_nonneg _))
  loss n i j := (Windows.shifted_loss H.mesh.heat hq n i j).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (H.block_cost hq).2.2.2.2 (sq_nonneg _))
      (Windows.nonneg H.mesh.heat n i j))
  qBound i j := (le_abs_self _).trans
    ((H.change_abs hq i j).trans (H.block_cost hq).2.2.1)
  var i j := (H.var_row hq i j).1
  diff n := (H.mesh.blocks.diff n).trans (mul_le_mul_of_nonneg_right (H.block_cost hq).1
    (pow_nonneg (Scale.radius_pos n).le _))
  qDiff n := by
    have hi := H.mesh.jump n
    rw [row_reorder] at hi
    have hh := (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hq))
    rw [← mul_assoc] at hh
    refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_right (H.block_cost hq).2.1
      (pow_nonneg (Scale.radius_pos n).le _)))
    rw [← Scale.pair_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (H.mesh.valid.pos i).le (H.mesh.valid.pos j).le)
    dsimp only
    rw [mul_left_comm q]
    exact mul_le_mul_of_nonneg_left (H.var_row hq i j).2 (Windows.nonneg H.mesh.heat n i j)
  kDiff n := by
    refine le_trans ?_ ((H.mesh.jump n).trans (mul_le_mul_of_nonneg_right
      (H.block_cost hq).1 (pow_nonneg (Scale.radius_pos n).le _)))
    change Scale.triple H.mesh.G.w (fun i j k => Windows.slice H.mesh.G.kernel n j k *
      (H.system.kernel q i j-H.system.kernel q i k)^2) ≤ _
    rw [row_reorder,row_reorder,← H.mass_one]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Modes.displacement_le H.ortho (zero_le_one.trans hq) i j) (Windows.nonneg H.mesh.heat n i j))
        (mul_nonneg (H.mesh.valid.pos i).le (H.mesh.valid.pos j).le)

end Grid

end Ordered.ScaleEvolution
end
