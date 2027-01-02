-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailSmall
public import Ordered.Proofs.ScaleVolumeOrder

/-! The remaining tail has an integrable row. Its increment is controlled by a diagonal multiplier and a symmetric operator. -/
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

def major (M s : ℝ) (i j : I) := (4*M*√s) * b.C s i j ^ 2

theorem major_row (h : b.Regular M) (hs : 1 ≤ s) (i : I) :
    ∑ j, g.w j * major b M s i j ≤ 4*M^2 := by
  have hp := zero_lt_one.trans_le hs
  have hm := h.nonneg
  simp only [major,mul_left_comm (g.w _) (4*M*√s),← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.square s hs i) (by positivity : 0 ≤ 4*M*√s)).trans_eq ?_
  field_simp

def allRow (s : ℝ) (x : I → ℝ) (i : I) := ∑ j, g.w j * (b.C s i j ^ 3 * |x i-x j|)

theorem majorize (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s)
    (x : I → ℝ) (i : I) :
    |allRow b s x i| ≤ smallRow b s p x i +
      (4*M^2*|x i| + ∑ j, g.w j * (major b M s i j * |x j|)) := by
  have hm := h.nonneg
  have hl := mul_le_mul_of_nonneg_right (major_row b h hs i) (abs_nonneg (x i))
  have hn : 0 ≤ allRow b s x i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (g.volume j).le (mul_nonneg (pow_nonneg (b.cpos hs i j) 3) (abs_nonneg _))
  rw [abs_of_nonneg hn]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add hl le_rfl))
  rw [Finset.sum_mul,← Finset.sum_add_distrib,smallRow,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hz := pos b p hs i j (inv_nonneg.mpr (zero_le_one.trans hs))
  have ht := mul_le_mul (end_bound b he h hs i j) (abs_sub (x i) (x j))
    (abs_nonneg _) (by positivity)
  have hw := g.volume j
  unfold drop major
  linear_combination g.w j * ht

theorem norm128 (p : Heat g) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp g.w 128 x ≤ p.size s x := by
  have hp := zero_lt_one.trans_le hs
  have hn : 0 ≤ p.size s x := rpow_nonneg (p.cost_pos hp x) _
  refine (rpow_le_rpow_iff (Volume.nonneg g.volume _ _) hn (by norm_num : (0:ℝ)<128)).mp ?_
  rw [Volume.power g.volume (by norm_num : (0:ℝ)<128)]
  simp_rw [show (128:ℝ) = ((128:ℕ):ℝ) by norm_num,rpow_natCast,
    (show Even 128 by decide).pow_abs]
  exact Polynomial.power p hp x

end ResolventTail

end Ordered.ScaleEvolution
end
