-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Projection
public import Ordered.Proofs.Slabs

/-! The signed expectation uses a conditional increment of the test. It is
essential to retain the sign until after integration. No derivative of the
underlying probability measure occurs. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology
namespace Ordered

variable {P Q : State} {F : Field → ℝ} {H R r C L : ℝ} {c : E} {g : ℝ → O}

/-- The first-order Taylor estimate for the original test along a rotation.
The constants are independent of the intervening conditional expectation. -/
def AngularTaylor (P : State) (F : Field → ℝ) (c : E) (g : ℝ → O) (L : ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n : ℕ in atTop,
    (∀ᵐ X ∂P.toMeasure, |F (rotate c (g (angle n)) X) - F X| ≤ b * angle n) ∧
    |mean P (F ∘ rotate c (g (angle n)) - F) - angle n * L| ≤ b * angle n ^ 2

theorem trialSine_error (hf : SmoothLocal P r F) (htay : AngularTaylor P F c g L)
    (H R : ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      |trialSine P F H R c g t n j - t * L * angle n| ≤ K * angle n ^ 2 := by
  obtain ⟨b,hb,he⟩ := htay
  refine ⟨(t*b)^2 + t*b, ?_⟩
  filter_upwards [he] with n hn
  intro j
  let d := F ∘ rotate c (g (angle n)) - F
  let U := exterior (ball c (sphereRadius R n j)) ∩ B H
  have hi : Integrable d P.toMeasure := by
    have hm : Measurable d :=
      (hf.measurable.comp (measurable_act _ _)).sub hf.measurable
    exact Integrable.of_bound hm.aestronglyMeasurable (b * angle n)
      (by simpa only [Real.norm_eq_abs,d,Pi.sub_apply,Function.comp_apply] using hn.1)
  have hm : |(∫ X, P.toMeasure[d | regionSigma U] X ∂P.toMeasure) - angle n * L| ≤
      b * angle n ^ 2 := by
    rw [integral_condExp (regionSigma_le U)]
    exact hn.2
  rw [mul_right_comm t L]
  exact Projection.sine_error P.toMeasure _ integrable_condExp hb ht (angle_nonneg _)
    (cond_bound U hi _ hn.1) hm

/-- At fixed scale there is one Taylor constant per t. The sine law and
the trace versions themselves need no uniform approximation rate in t. -/
theorem expansion {A : ℝ} (hf : SmoothLocal P r F) (htay : AngularTaylor P F c g L)
    (hpred : SlabPredictions P F H R c g)
    (hA : 0 ≤ A) (hd : Dominated P Q c R A) (hs : SineLaw Q c g R C)
    (hC : 0 < C) : SignedExpansion P F H R c L (C * (A+1)) := by
  intro t ht
  obtain ⟨K,hk⟩ := trialSine_error hf htay H R t ht
  refine ⟨K, ?_⟩
  filter_upwards [hk, eventually_gt_atTop 0] with n he hn
  exact ⟨trialSine P F H R c g t n, fun j _ => he j,
    trialSine_bound hf hpred hA hd hs hC ht hn⟩

end Ordered
end
