-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! At this point only the third polynomial needs an estimate. Its coefficient may be chosen independently of the graph. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Concrete
variable (B : Concrete I d q)

structure Third (c : ℝ) : Prop where
  cpos : 0 ≤ c
  bound : ∀ t ≥ q, ∀ y,
    Volume.lp B.a.model.w (128/7)
        (B.M.siteGrad ((Action.sites B.a.ref).S B.M (white I)) t y) ≤
      c * t ^ (-(1:ℝ)/4 + 9/(2*128)) * Real.log (2*t) * fieldSize t (B.heat.size t y)^7

theorem higher (he : HeatEquation B.heat) (ht : B.Third c) :
    B.Higher (max (Site.boundR d) c) := by
  refine ⟨ht.cpos.trans (le_max_right _ _),fun t h y => ?_⟩
  have hs := B.hq.trans h
  have hp := zero_lt_one.trans_le hs
  have hl : 0 ≤ Real.log (2*t) := Real.log_nonneg (by linarith)
  have hn : 0 ≤ B.heat.size t y := Real.rpow_nonneg (B.heat.cost_pos hp y) _
  have hr : 0 ≤ fieldSize t (B.heat.size t y) := by unfold fieldSize; positivity
  refine ⟨(Site.second_gradient B he hs y).trans ?_, (ht.bound t h y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hl) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hl) (by positivity)

end Concrete

end Ordered.ScaleEvolution
end
