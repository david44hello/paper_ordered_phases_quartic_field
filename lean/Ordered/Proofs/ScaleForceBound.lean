-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleForceScale
public import Ordered.Proofs.ScaleLogTail

/-! The two Hessian estimates give an integrable scale envelope before taking the Gaussian average. -/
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

theorem source_estimate (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/7) (B.M.sourceGrad (P B) (R B) s x) ≤
      forceCost d * TailLog.f s * fieldSize s (B.heat.size s x)^7 := by
  have hp := zero_lt_one.trans_le hs
  rw [Modes.sourceGrad]
  refine (Volume.triangle B.a.volume _ _).trans ((add_le_add (p_term B he hs x)
    (r_term B he hs x)).trans_eq ?_)
  rw [← add_mul,← forceCost,common,size,Polynomial.radius,mul_pow,← rpow_mul_natCast hp.le,
    TailLog.f,show TailLog.a-1 = -3+rho+1/4*((7:ℕ):ℝ) by unfold TailLog.a rho; norm_num,
    rpow_add hp (-3+rho) _]
  ring

end Site

end Ordered.ScaleEvolution
end
