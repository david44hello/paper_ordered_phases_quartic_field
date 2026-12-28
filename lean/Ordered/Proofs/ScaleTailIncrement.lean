-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailLarge
public import Ordered.Proofs.ScaleVolumeSchur

/-! The cubed Green kernel against the absolute field increment is bounded in volume at exponent 128 by the scale norm. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace ResolventTail
variable {g : Model I} (b : TruePair.Block.Path g) {p : Heat g}
variable {s t u M : ℝ}

def constant (M : ℝ) := factor M + 8*M^2

theorem constant_pos (M : ℝ) : 0 < constant M :=
  add_pos_of_pos_of_nonneg (factor_pos _) (by positivity)

theorem increment (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp g.w 128 (allRow b s x) ≤ constant M * p.size s x := by
  let y := fun i => |x i|
  let z := fun i => ∑ j, g.w j * (major b M s i j * y j)
  have hp : (1:ℝ) ≤ 128 := by norm_num
  have hm := h.nonneg
  have heq : Volume.lp g.w 128 y = Volume.lp g.w 128 x := by simp [Volume.lp,y]
  have hx := norm128 (g := g) p hs x
  have hd := mul_le_mul_of_nonneg_left (heq.le.trans hx) (by positivity : 0 ≤ 4*M^2)
  have hz : Volume.lp g.w 128 z ≤ 4*M^2 * p.size s x := by
    refine (Volume.schur g.volume hp (K := major b M s)
      (fun i j => by unfold major; positivity) ?_ (by positivity) (major_row b h hs) y).trans hd
    intro i j
    unfold major
    rw [b.sym s hs i j]
  refine (Volume.split g.volume hp (x := smallRow b s p x)
    (y := (fun i => 4*M^2*y i) + z) (majorize b he h hs x)).trans ?_
  refine (add_le_add (small b he h hs x) ((Volume.add g.volume hp _ _).trans
    (add_le_add (le_trans ?_ hd) hz))).trans_eq (by unfold constant; ring)
  rw [Volume.scale g.volume (by norm_num : (0:ℝ) < 128) (by positivity : 0 ≤ 4*M^2)]

end ResolventTail

end Ordered.ScaleEvolution
end
