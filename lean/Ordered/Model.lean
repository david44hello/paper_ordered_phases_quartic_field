-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Definitions
public import Ordered.Inputs.Published
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-! Local observations and the two conclusions. A finite-ball law is written in smear
coordinates. Coordinates outside the ball may be padded arbitrarily. Only restrictions
to interior charts and traces read on these charts are used. -/
@[expose] public section
noncomputable section

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff
namespace Ordered





theorem measurable_act (g : O) (h : E) : Measurable (act g h) :=
  Measurable.of_eval fun f => measurable_pi_apply (pull g h f)


theorem measurable_shift (h : E) : Measurable (shift h) := measurable_translateField _







theorem measurable_dTest {F : Field → ℝ} (hF : Measurable F) (v : E) :
    Measurable (dTest F v) := by
  unfold dTest
  exact (StronglyMeasurable.limUnder (fun n : ℕ =>
    (measurable_const.mul ((hF.comp (measurable_shift _)).sub hF)).stronglyMeasurable)).measurable

theorem dTest_eq {F : Field → ℝ} {v : E} {X : Field} {a : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (shift (t • v) X)) a 0) : dTest F v X = a := by
  have hs : shift 0 X = X := by
    funext f
    change X (translateTest (-coord 0) f) = X f
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f (x + -(-coord 0)) = f x
    simp
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact show 0 < ((n:ℝ)+1)⁻¹ by positivity
  apply Tendsto.limUnder_eq
  simpa only [Function.comp_def, zero_add, inv_inv, zero_smul, hs, smul_eq_mul] using
    h.tendsto_slope_zero_right.comp ht








/-- Theorem 25.1 at fixed positive coupling, any mass and zero field. -/
def Quantitative (p : Parameters) (K : Specification) : Prop :=
  ∃ C r₀ : ℝ, 1 ≤ C ∧ 1 ≤ r₀ ∧ Gradient p K C r₀ ∧ TranslationBound p K C r₀


end Ordered
end
