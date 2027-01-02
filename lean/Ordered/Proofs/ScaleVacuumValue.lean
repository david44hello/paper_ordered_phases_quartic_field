-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWickThree
public import Ordered.Proofs.ScaleLowInput

/-! At zero field the action from the triangular evolution is precisely the same vacuum polynomial as the three contraction sums. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable (B : Concrete I d q)

lemma at_origin (z : I → ℝ) :
    shift B.M.b (0,B.M.amp q) z = fun i => noise B.M q i z :=
  funext fun i => shift_read B.M _ z i

theorem vacuum : B.potential 0 = (current B q).V₀ := by
  let A := Action.sites B.a.ref
  let g := current B q
  let a : Params (I → ℝ) I := (0,B.M.amp q)
  have hw : WickRule (white I) g.K (noise B.M q) :=
    wick_three B.M (white_standard I) (zero_le_one.trans B.hq)
  have hp : A.P B.M (white I) a = g.P := by
    refine Eq.trans ?_ (Scale.Graph.mean_U hw).2
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change A.U (shift B.M.b (0,B.M.amp q) z) = _
    rw [at_origin]
    rfl
  have hb : avg B.M.b (white I) A.B a = g.P^2/2 - g.S := by
    refine Eq.trans ?_ (Scale.Graph.exp_second hw).2
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change A.B (shift B.M.b (0,B.M.amp q) z) = _
    rw [at_origin]
    rfl
  have hc : avg B.M.b (white I) A.C a = g.P*g.S - g.P^3/6 - g.T := by
    refine Eq.trans ?_ (Scale.Graph.exp_third hw).2
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change A.C (shift B.M.b (0,B.M.amp q) z) = _
    rw [at_origin]
    rfl
  change A.V B.M (white I) a = g.P + g.S + g.T
  simp only [Action.V,Action.S,Action.R,hp,hb,hc]
  ring

end Site

end Ordered.ScaleEvolution
end
