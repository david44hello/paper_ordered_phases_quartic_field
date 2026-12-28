-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSmoothingCost

/-! Two resolvents map any volume Lᵖ input, p at least two, into the scale norm. The constant is independent of the graph and time. -/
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
namespace Smoothing
variable {s u M p : ℝ} {w f x : I → ℝ} {G : Model I}

variable {H : Heat G}

def constant (d M p : ℝ) := multiplier d * factor M p

theorem constant_nonneg (hd : 0 ≤ d) (hm : 0 ≤ M) : 0 ≤ constant d M p := by
  unfold constant multiplier factor
  positivity

theorem estimate (b : Path G) (he : HeatEquation H) (h : b.Regular M)
    (hs : 1 ≤ s) (hp : 2 ≤ p) (hv : ∑ i, G.w i ≤ d) (x : I → ℝ) :
    H.size s (TruePair.Block.act G (b.sqC s) x) ≤
      constant d M p * s^((-2:ℝ) + 3/(2*p)) * Volume.lp G.w p x := by
  have hs' := zero_lt_one.trans_le hs
  have hm := h.nonneg
  let U := factor M p * s^(3/(2*p)) * Volume.lp G.w p x / s
  have hu : 0 ≤ U := by
    have hf := Volume.nonneg G.volume p x
    unfold U factor
    positivity
  have hx (i) : |TruePair.Block.act G (b.C s) x i| ≤ s * (U/s) := by
    rw [mul_div_cancel₀ _ hs'.ne']
    exact size b h hs hp x i
  rw [Path.sqC,compose]
  refine (bounded b he hs (div_nonneg hu hs'.le) hx hv).trans_eq ?_
  rw [constant,rpow_add hs',rpow_neg hs'.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_natCast]
  unfold U
  ring

def smoothingCost (d : ℝ) := constant d (freeConst d) (128/7)

theorem graph (D : Concrete I d q) (he : HeatEquation D.heat) (hs : q ≤ s) (x : I → ℝ) :
    D.heat.size s (TruePair.Block.act D.a.model (D.path.sqC s) x) ≤
      smoothingCost d * s^((-2:ℝ) + 21/(2*128)) * Volume.lp D.a.model.w (128/7) x := by
  rw [show (21:ℝ)/(2*128) = 3/(2*(128/7)) by norm_num]
  exact estimate D.path he (regular D.path D.a.heat rfl rfl) (D.hq.trans hs)
    (by norm_num : (2:ℝ) ≤ 128/7) D.a.heat.sizes.volume x

end Smoothing

end Ordered.ScaleEvolution
end
