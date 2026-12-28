-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionAction
public import Ordered.Proofs.ScaleEvolutionWhite
public import Mathlib.Algebra.Order.Star.Real

/-! Lower bound for the true terminal action, retaining the complete
normal-ordering constants and the cube-of-Green mass correction. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Action
variable (g : Graph I) (read : I → E →L[ℝ] ℝ)

def totalB (i : I) := g.b i + ∑ j, g.w j * g.wCoeff i j

def quarticFloor (i : I) :=
  3 * g.lam i * g.C i i ^ 2 - totalB g i * g.C i i -
    (totalB g i - 6 * g.lam i * g.C i i) ^ 2 / (4 * g.lam i)

lemma terminal_sum (x : E) :
    (graph g read).U x + (graph g read).W x =
      ∑ i, g.w i * (g.lam i * wick (g.C i i) (read i x) true +
        totalB g i * wick (g.C i i) (read i x) false) := by
  change g.U (fun i x => read i x) x + g.W (fun i x => read i x) x = _
  unfold Graph.U Graph.W single pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [totalB, add_mul, ← add_assoc, mul_add, Finset.sum_mul, Finset.mul_sum, Graph.site]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)

lemma lower (hw : ∀ i, 0 ≤ g.w i) (hp : ∀ i, 0 < g.lam i) (x : E) :
    (∑ i, g.w i * quarticFloor g i) ≤ (graph g read).U x + (graph g read).W x := by
  rw [terminal_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  simp only [quarticFloor, wick, Bool.false_eq_true, ite_false, ite_true]
  rw [sub_le_comm,le_div_iff₀ (by have := hp i; positivity)]
  linarith only [sq_nonneg (2 * g.lam i * read i x ^ 2 + totalB g i -
    6 * g.lam i * g.C i i)]

theorem graph_integrable [MeasurableSpace E] [BorelSpace E] {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {Φ : Ω → E} (hm : Measurable Φ)
    (hw : ∀ i, 0 ≤ g.w i) (hp : ∀ i, 0 < g.lam i) :
    Integrable (fun x => Real.exp (-((graph g read).U (Φ x) + (graph g read).W (Φ x)))) ν := by
  have hu := ((graph g read).quartic.smooth.continuous.measurable.comp hm)
  have hv := ((graph g read).quadratic.smooth.continuous.measurable.comp hm)
  refine (integrable_const (μ := ν) (Real.exp (-(∑ i, g.w i * quarticFloor g i)))).mono'
    (hu.add hv).neg.exp.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
    exact lower g read hw hp (Φ x)

/-- Standard graph coordinates on the site space used by TruePair. -/
def sites (g : Graph I) : Action (I → ℝ) :=
  graph g (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)

end Action

end Ordered.ScaleEvolution
end
