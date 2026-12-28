-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Mean
public import QuarticField.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical

/-! Truncation for the exact LocalWeak interface. The reduction from a
test to a unit Sobolev ball is adapted from G's QuarticField/OrderLimit.lean
(Copyright Dave Goel 2026, Apache-2.0). -/

open scoped ContDiff

theorem jet_smul (c : ℝ) (f : Test) : jet (c • f) = c • jet f := by
  funext j
  have h1 : ⇑(jet f j) =ᵐ[volume] iteratedFDeriv ℝ j.val f := MemLp.coeFn_toLp _
  have h2 : ⇑(jet (c • f) j) =ᵐ[volume] iteratedFDeriv ℝ j.val (c • f) :=
    MemLp.coeFn_toLp _
  rw [Pi.smul_apply]
  apply Lp.ext
  refine h2.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
  filter_upwards [h1] with x hx
  rw [Pi.smul_apply, hx]
  exact iteratedFDeriv_const_smul_apply ((f.contDiff.of_le (by simp)).contDiffAt)

/-- Uniform local convergence on test balls implies convergence on
each fixed test, including tests of norm greater than one. -/
theorem test_tendsto {X : ℕ → Field} {Y : Field} (h : LocalConvergence X Y)
    (hx : ∀ n, LocallyHMinus3 (X n)) (hy : LocallyHMinus3 Y) (f : Test) :
    Tendsto (fun n => X n f) atTop (𝓝 (Y f)) := by
  let r := (1 + sobolev3 f)⁻¹
  have hf : 0 ≤ sobolev3 f := norm_nonneg _
  have hr : 0 < r := by unfold r; positivity
  have hc : sobolev3 (r • f) ≤ 1 := by
    rw [sobolev3, jet_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    change (1 + sobolev3 f)⁻¹ * sobolev3 f ≤ 1
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hs : r • f ∈ regionTests (tsupport f) := tsupport_smul_subset_right (fun _ => r) f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h _ f.hasCompactSupport (r*ε) (mul_pos hr hε)] with n hn
  have he := hn _ hs hc
  rw [(hx n).2.1, hy.2.1, ← mul_sub, abs_mul, abs_of_pos hr] at he
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left he hr.le

/-- Lower semicontinuity of the second moment in local weak convergence.
No uniform integrability of the squares is required. -/
theorem secondMoment_limit {P : ℕ → State} {T : State} (h : LocalWeak P T)
    (f : Test) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ n in atTop, Integrable (fun X : Field => (X f)^2) (P n).toMeasure ∧
      (∫ X, (X f)^2 ∂(P n).toMeasure) ≤ B) :
    Integrable (fun X : Field => (X f)^2) T.toMeasure ∧
      (∫ X, (X f)^2 ∂T.toMeasure) ≤ B := by
  let F : Field → ℝ := fun X => (X f)^2
  let g : ℕ → Field → ℝ := fun k X => min (F X) (k : ℝ)
  have hF : Measurable F := (measurable_pi_apply _).pow_const _
  have hg (k : ℕ) : Measurable (g k) := hF.min measurable_const
  have g0 (k : ℕ) (X : Field) : 0 ≤ g k X := le_min (sq_nonneg _) (Nat.cast_nonneg k)
  have gb (k : ℕ) (X : Field) : |g k X| ≤ k := by
    rw [abs_of_nonneg (g0 k X)]
    exact min_le_right _ _
  have gi (k : ℕ) (Q : State) : Integrable (g k) Q.toMeasure :=
    Integrable.of_bound (hg k).aestronglyMeasurable k
      (.of_forall fun X => by simpa only [Real.norm_eq_abs] using gb k X)
  have step (k : ℕ) :
      (∫⁻ X, ENNReal.ofReal (g k X) ∂T.toMeasure) ≤ ENNReal.ofReal B := by
    have hc : ContinuousObservable (g k) := by
      refine ⟨hg k,⟨k,gb k⟩,?_⟩
      intro X Y hx hy hxy
      exact ((test_tendsto hxy hx hy f).pow 2).min tendsto_const_nhds
    rw [← ofReal_integral_eq_lintegral_ofReal (gi k T) (.of_forall (g0 k))]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_tendsto (h.2.2 _ hc)
    filter_upwards [hb] with n hn
    exact (integral_mono (gi k _) hn.1 (fun _ => min_le_left _ _)).trans hn.2
  have hle : (∫⁻ X, ENNReal.ofReal (F X) ∂T.toMeasure) ≤ ENNReal.ofReal B := by
    have ht : Tendsto (fun k => ∫⁻ X, ENNReal.ofReal (g k X) ∂T.toMeasure)
        atTop (𝓝 (∫⁻ X, ENNReal.ofReal (F X) ∂T.toMeasure)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun k => (hg k).ennreal_ofReal.aemeasurable) (.of_forall fun X i j hij =>
          ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))) ?_
      refine .of_forall fun X => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F X))]
        with k hk
      simp [g,min_eq_left hk]
    exact le_of_tendsto' ht step
  have h0 : 0 ≤ᵐ[T.toMeasure] F := .of_forall fun _ => sq_nonneg _
  refine ⟨⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h0).mpr
    (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hF.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB hle

end Ordered.Mean
end
