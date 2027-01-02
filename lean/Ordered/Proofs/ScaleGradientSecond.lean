-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientCorrection
public import Ordered.Proofs.ScaleGradientProducts

/-! The second polynomial estimate of Section 12, in the graph volume convention, uniform in the field and scale. -/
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

theorem sub_norm {w : I → ℝ} (hw : ∀ i, 0 < w i) {p : ℝ} (hp : 1 ≤ p) (x y : I → ℝ) :
    Volume.lp w p (x-y) ≤ Volume.lp w p x + Volume.lp w p y := by
  have hh := Volume.add hw hp x (-y)
  simpa only [sub_eq_add_neg,Volume.lp,Pi.neg_apply,abs_neg] using hh

def boundR (d : ℝ) :=
  (d+1)*correctionCost d + costOne d*(log 2)⁻¹ + costTwo d*(log 2)⁻¹

theorem boundR_nonneg (hd : 0 ≤ d) : 0 ≤ boundR d := by
  have hm := changeCost_nonneg hd
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hc := ResolventTail.constant_pos (freeConst d)
  have he := second_nonneg hd
  have hf := first_nonneg hd
  have hg : 0 ≤ freeConst d := by unfold freeConst Scale.Graph.sliceBound; positivity
  unfold boundR correctionCost costOne costTwo
  positivity

theorem row_estimate (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/5) (derivativeRow (current B s) x) ≤
      boundR d * log (2*s) * (size B s x ^ 5 / s) := by
  have hd := B.a.heat.sizes.nonneg
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have ht := (size_facts B hs x).2.2
  have hb := fifth hs hl.le ht
  have hc := log_pos (by norm_num : (1:ℝ)<2)
  have hn : 0 ≤ log (2*s) := log_nonneg (by linarith)
  have h0 : 0 ≤ correctionCost d := by
    have hm := changeCost_nonneg hd
    have hk := ResolventTail.constant_pos (freeConst d)
    unfold correctionCost
    positivity
  have h1 : 0 ≤ costOne d := mul_nonneg (second_nonneg hd) (first_nonneg hd)
  have h2 : 0 ≤ costTwo d := by
    have hf := (regular B.path B.a.heat rfl rfl).nonneg
    have hj := second_nonneg hd
    unfold costTwo
    positivity
  have ha : (1:ℝ) ≤ 128/5 := by norm_num
  have hh := (Volume.embedding B.a.volume B.a.heat.sizes.volume ha
    (by norm_num : (128:ℝ)/5 ≤ 128) (correction B s x)).trans (mul_le_mul_of_nonneg_left
      ((correction_norm B he hs x).trans (mul_le_mul_of_nonneg_left (hb.1.trans hb.2)
        (by positivity))) (by positivity))
  have hP := (product_one B hs x).trans (le_mul_of_one_le_right (by positivity) (log_bound hs))
  have hQ := ((product_two B hs x).trans (mul_le_mul_of_nonneg_left hb.2 h2)).trans
    (le_mul_of_one_le_right (by positivity) (log_bound hs))
  rw [decompose]
  refine (sub_norm B.a.volume ha _ _).trans ((add_le_add
    ((sub_norm B.a.volume ha _ _).trans (add_le_add hh hP)) hQ).trans_eq ?_)
  unfold boundR
  ring

theorem second_gradient (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.model.w (128/5)
      (B.M.siteGrad ((Action.sites B.a.ref).R B.M (white I)) s x) ≤
      boundR d * s^((1:ℝ)/4) * log (2*s) * fieldSize s (B.heat.size s x)^5 := by
  have hp := zero_lt_one.trans_le hs
  rw [gradient_row B.a.ref B.M hp.le x B.a.volume B.ortho]
  refine (row_estimate B he hs x).trans_eq ?_
  rw [size,Polynomial.radius,mul_pow,← rpow_mul_natCast hp.le,
    show (1:ℝ)/4 * ((5:ℕ):ℝ) = 1/4+1 by norm_num,rpow_add hp,rpow_one]
  field_simp

end Site

end Ordered.ScaleEvolution
end
