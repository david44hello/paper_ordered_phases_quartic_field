-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailBudget

/-! Test with the row itself and sum the resulting local costs. The small time contribution requires only the increment part of the scale norm. -/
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

def factor (M : ℝ) := 24*M^2*509+1

theorem factor_pos (M : ℝ) : 0 < factor M := by unfold factor; positivity

theorem drop_pos (he : HeatEquation p) (hs : 1 ≤ s) (i j : I) :
    0 ≤ drop b p s i j := by
  have hp := inv_nonneg.mpr (zero_le_one.trans hs)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (pos b p hs i j hp)
    (start_bound b he hs i j hp) _)

theorem row_pos (he : HeatEquation p) (hs : 1 ≤ s) (x : I → ℝ) (i : I) :
    0 ≤ smallRow b s p x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (g.volume j).le
    (mul_nonneg (drop_pos b he hs i j) (abs_nonneg _))

theorem numeric {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l)
    (e : ∀ a ≥ 0, r * a^127 ≤ 24*M^2 * (508*a^128+l)) :
    r^128 ≤ factor M ^ 128 * l := by
  let a := r / factor M
  have hm := factor_pos M
  have ha : 0 ≤ a := div_nonneg hr hm.le
  have he : r = factor M * a := (mul_div_cancel₀ r hm.ne').symm
  have hn := e a ha
  rw [he,mul_assoc,← pow_succ',show (127+1:ℕ) = 128 by decide] at hn
  have hua : a^128 ≤ l := by
    by_contra! h
    unfold factor at hn
    linarith only [hn,h,hl,mul_nonneg (sq_nonneg M) (sub_nonneg.mpr h.le)]
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left hua (by positivity)

theorem small (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp g.w 128 (smallRow b s p x) ≤ factor M * p.size s x := by
  have hp := zero_lt_one.trans_le hs
  have hm := factor_pos M
  have hn : 0 ≤ p.size s x := rpow_nonneg (p.cost_pos hp x) _
  apply (rpow_le_rpow_iff (Volume.nonneg g.volume _ _) (by positivity)
    (by norm_num : (0:ℝ)<128)).mp
  rw [Volume.power g.volume (by norm_num : (0:ℝ)<128)]
  simp_rw [show (128:ℝ) = ((128:ℕ):ℝ) by norm_num,rpow_natCast,
    (show Even 128 by decide).pow_abs]
  rw [mul_pow,p.size_pow hp,p.exact_cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (g.volume i).le (by positivity : 0 ≤ x i^128))) (by positivity))
  rw [TruePair.Block.avg,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl : 0 ≤ localCost p s x i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (g.volume j).le (mul_nonneg (p.w_nonneg hp _ _) (by positivity))
  have hh := numeric (M := M) (row_pos b he hs x i) hl (fun _ ht => test b he h hs ht x i)
  refine (mul_le_mul_of_nonneg_left hh (g.volume i).le).trans_eq ?_
  simp only [localCost,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end ResolventTail

end Ordered.ScaleEvolution
end
