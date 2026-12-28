-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Extremal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Std.Tactic.BVDecide.Normalize.Prop
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Ramp
open Real
open scoped NNReal ContDiff

theorem transition_lipschitz : ∃ C : ℝ≥0, LipschitzWith C Real.smoothTransition := by
  have hd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv le_rfl).continuousOn
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_deriv_le (hd.differentiable one_ne_zero) ?_⟩
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h.deriv_eq]
    simp
  rcases lt_or_ge 1 x with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds h).mono fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.deriv_eq]
    simp
  exact NNReal.coe_le_coe.mp ((hC x ⟨hx,h⟩).trans (Real.le_coe_toNNReal _))

variable {n : ℕ}

def step (a : Fin n → ℝ) (k : ℕ) (i : Fin n) (x : Fin n → ℝ) :=
  Real.smoothTransition (k * (x i - a i))

def product (a : Fin n → ℝ) (k : ℕ) (s : Finset (Fin n)) (x : Fin n → ℝ) :=
  ∏ i ∈ s, step a k i x

theorem step_lipschitz (a : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    ∃ C : ℝ≥0, LipschitzWith C (step a k i) := by
  obtain ⟨C, h⟩ := transition_lipschitz
  apply Exists.intro (C * (k : ℝ≥0))
  apply h.comp
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  simpa only [NNReal.coe_natCast, Pi.sub_apply] using
    mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) (Nat.cast_nonneg (α := ℝ) k)

theorem bounds (a : Fin n → ℝ) (k : ℕ) (s : Finset (Fin n)) (x : Fin n → ℝ) :
    0 ≤ product a k s x ∧ product a k s x ≤ 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ => smoothTransition.nonneg _),
    Finset.prod_le_one₀ (fun i _ => smoothTransition.nonneg _) (fun i _ => smoothTransition.le_one _)⟩

theorem lipschitz (a : Fin n → ℝ) (k : ℕ) (s : Finset (Fin n)) :
    ∃ C : ℝ≥0, LipschitzWith C (product a k s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [product]⟩
  | @insert i s hi ih =>
    obtain ⟨C, hc⟩ := step_lipschitz a k i
    obtain ⟨D, hd⟩ := ih
    refine ⟨C+D, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro x y
    have hstep : ‖step a k i x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ step a k i x from smoothTransition.nonneg _)]
      exact smoothTransition.le_one _
    have hy : ‖product a k s y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (bounds a k s y).1]; exact (bounds a k s y).2
    have h₁ := mul_le_mul hstep (lipschitzWith_iff_norm_sub_le.mp hd x y)
      (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul (lipschitzWith_iff_norm_sub_le.mp hc x y) hy
      (norm_nonneg _) (by positivity)
    have eq : product a k (insert i s) x - product a k (insert i s) y =
        step a k i x * (product a k s x - product a k s y) +
        (step a k i x - step a k i y) * product a k s y := by
      simp only [product, Finset.prod_insert hi]; ring
    rw [eq, NNReal.coe_add]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul]; linarith only [h₁,h₂])

theorem smooth (a : Fin n → ℝ) (k : ℕ) (s : Finset (Fin n)) :
    ContDiff ℝ ∞ (product a k s) := by
  unfold product
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const))).mul ih

theorem monotone (a : Fin n → ℝ) (k : ℕ) (s : Finset (Fin n)) :
    Monotone (product a k s) := by
  intro x y h
  exact Finset.prod_le_prod₀ (fun i _ => smoothTransition.nonneg _) fun i _ =>
    smoothTransition.monotone (mul_le_mul_of_nonneg_left (by gcongr; exact h i)
      (by positivity))


def event (f : Fin n → Test) (a : Fin n → ℝ) : Set Field :=
  {X | ∀ i, a i < X (f i)}

def cylinder (f : Fin n → Test) (a : Fin n → ℝ) (k : ℕ) (X : Field) :=
  product a k Finset.univ (fun i => X (f i))

theorem admissible_cylinder {f : Fin n → Test} (hf : ∀ i x, 0 ≤ f i x)
    (a : Fin n → ℝ) (k : ℕ) : IncreasingCylinder (cylinder f a k) := by
  obtain ⟨C, hC⟩ := lipschitz a k Finset.univ
  refine ⟨n, f, product a k Finset.univ, hf, monotone _ _ _, smooth _ _ _, ?_, rfl⟩
  refine ⟨max 1 C, fun x => ?_⟩
  have hb := bounds a k Finset.univ x
  exact ⟨le_max_of_le_left ((abs_of_nonneg hb.1).le.trans hb.2),
    le_max_of_le_right (norm_fderiv_le_of_lipschitz ℝ hC)⟩

theorem eventually_indicator (f : Fin n → Test) (a : Fin n → ℝ) (X : Field) :
    ∀ᶠ k in atTop, cylinder f a k X = (event f a).indicator (fun _ => (1:ℝ)) X := by
  by_cases hx : X ∈ event f a
  · have hl (i : Fin n) : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * (X (f i) - a i) := by
      have hd : 0 < X (f i) - a i := sub_pos.mpr (hx i)
      exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (X (f i) - a i)))).mono
        (fun _ h => (div_le_iff₀ hd).mp h)
    filter_upwards [eventually_all.mpr hl] with k hk
    rw [indicator_of_mem hx]
    unfold cylinder product
    apply Finset.prod_eq_one
    exact fun i _ => smoothTransition.one_of_one_le (hk i)
  · have h : ¬ ∀ i, a i < X (f i) := hx
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Eventually.of_forall fun k => ?_
    rw [indicator_of_notMem hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg k) (sub_nonpos.mpr hi)))

theorem event_measurable (f : Fin n → Test) (a : Fin n → ℝ) : MeasurableSet (event f a) := by
  simp only [event, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply _)

theorem expect_tendsto (P : State) {f : Fin n → Test} (hf : ∀ i x, 0 ≤ f i x)
    (a : Fin n → ℝ) :
    Tendsto (fun k => expectation P (cylinder f a k)) atTop (𝓝 (P.toMeasure.real (event f a))) := by
  rw [← integral_indicator_one (event_measurable f a)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun k => ((admissible_cylinder hf a k).integrable P).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
  · rw [Real.norm_eq_abs]
    have hb := bounds a k Finset.univ (fun i => X (f i))
    exact (abs_of_nonneg hb.1).le.trans hb.2
  · exact tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_indicator f a X))

end Ramp

end QuarticField
end
