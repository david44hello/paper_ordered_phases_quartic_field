-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientRows

/-! Multiply the subtracted cubic and the remaining increment by their two coupling factors. -/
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
namespace Site
variable {s : ℝ} (B : Concrete I d q)

theorem changeCost_nonneg (hd : 0 ≤ d) : 0 ≤ changeCost d := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  unfold changeCost initialCost derivativeCost Reference.sqBound freeConst Scale.Graph.sliceBound
  positivity

theorem weighted_estimate (hs : 1 ≤ s) (x : I → ℝ) (i : I) :
    |weightedDiff B s x i| ≤ d * ResolventTail.allRow B.path s x i := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [ResolventTail.allRow,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_pos (B.a.volume j),abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg (B.path.cpos hs i j) 3)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (B.a.heat.sizes.lam j) (mul_nonneg
      (pow_nonneg (B.path.cpos hs i j) 3) (abs_nonneg _))) (B.a.volume j).le).trans_eq
        (by change _ = d * (B.a.ref.w j * _); ring)

theorem log_bound (hs : 1 ≤ s) : 1 ≤ (log 2)⁻¹ * log (2*s) := by
  rw [le_inv_mul_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),mul_one]
  exact log_le_log (by norm_num) (by linarith)

def correctionCost (d : ℝ) :=
  96*d*(changeCost d + d*ResolventTail.constant (freeConst d)*(log 2)⁻¹)

theorem correction_norm (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w 128 (correction B s x) ≤
      correctionCost d * log (2*s) * size B s x := by
  have hd := B.a.heat.sizes.nonneg
  have hl : 0 ≤ log (2*s) := log_nonneg (by linarith)
  have hm := changeCost_nonneg hd
  have hi := ResolventTail.constant_pos (freeConst d)
  have hL := zero_lt_one.trans_le (size_facts B hs x).1
  have hp : (1:ℝ) ≤ 128 := by norm_num
  let D := fun i => changeRow B s i * x i
  have hD : Volume.lp B.a.ref.w 128 D ≤ changeCost d * log (2*s) * size B s x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (linear_estimate B hs x)
      (by positivity : 0 ≤ changeCost d * log (2*s)))
    refine Volume.bound B.a.volume (zero_lt_one.trans_le hp) (by positivity) fun i => ?_
    obtain ⟨h0,h1⟩ := change B.a B.path hs i
    unfold D changeRow
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hW : Volume.lp B.a.ref.w 128 (weightedDiff B s x) ≤
      d * (ResolventTail.constant (freeConst d) * size B s x) := by
    have hh := ResolventTail.increment B.path he (regular B.path B.a.heat rfl rfl) hs x
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (size_facts B hs x).2.1 hi.le)) hd)
    refine Volume.bound B.a.volume (zero_lt_one.trans_le hp) hd fun i => ?_
    exact (weighted_estimate B hs x i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hd)
  have hw' := hW.trans (le_mul_of_one_le_right (by positivity) (log_bound hs))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ((Volume.add B.a.volume hp D
    (weightedDiff B s x)).trans (add_le_add hD hw')) (by positivity : 0 ≤ 96*d)).trans_eq
      (by unfold correctionCost; ring))
  refine Volume.bound B.a.volume (zero_lt_one.trans_le hp) (by positivity) fun i => ?_
  rw [correction,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<96)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (B.a.heat.sizes.lam i) (by norm_num)) (abs_nonneg _)

end Site

end Ordered.ScaleEvolution
end
