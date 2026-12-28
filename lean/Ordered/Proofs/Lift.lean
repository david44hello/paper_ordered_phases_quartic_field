-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linter.Style
public import Ordered.Model
public import Ordered.Proofs.Variation

-- version 0.20 - Section 25, differentiate on the chart realization and lift to events.
@[expose] public section
noncomputable section
namespace Ordered.Lift

open MeasureTheory QuarticField Set Filter
open scoped Topology

variable {P : State} {F : Field → ℝ} {s : ℝ}

/-! ## Translation derivatives

The motion chart in `SmoothAtIdentity` is given almost surely on a realization
of the law. We differentiate there, then transfer integrals of measurable
functions back to the field law. The realization may depend on the test. -/

theorem shift_zero : shift 0 = id := by
  funext X f
  change X (translateTest (-coord 0) f) = X f
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (x + -(-coord 0)) = f x
  simp

theorem shift_comp (a b : E) : shift a ∘ shift b = shift (a + b) := by
  funext X f
  change X (translateTest (-coord b) (translateTest (-coord a) f)) =
    X (translateTest (-coord (a + b)) f)
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (x + -(-coord b) + -(-coord a)) = f (x + -(-coord (a + b)))
  simp only [neg_neg, map_add, add_assoc, add_comm (coord b) (coord a)]

theorem act_refl (a : E) : act (LinearIsometryEquiv.refl ℝ E) a = shift a := by
  funext X f
  change X (pull (LinearIsometryEquiv.refl ℝ E) a f) = X (translateTest (-coord a) f)
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (coord (coord.symm x + a)) = f (x + -(-coord a))
  simp

theorem measurable_of_smoothLocal (hF : SmoothLocal P s F) : Measurable F := by
  obtain ⟨u, _, hu⟩ := hF.1
  exact hu.mono (regionSigma_le _) le_rfl

/-- Restrict the motion chart to a translation line. Both the neighborhood
and the bound work simultaneously for almost every sample of the realization. -/
theorem translation_derivative_bound (hF : SmoothAtIdentity P F) (v : E) :
    ∃ (S : Set Field) (ν : ProbabilityMeasure (↥S)), ν.map Subtype.val = P ∧
    ∃ U ∈ 𝓝 (0 : ℝ), ∃ L : ℝ, ∀ᵐ X ∂ν.toMeasure, ∀ t ∈ U,
      HasDerivAt (fun u : ℝ => F (shift (u • v) X.val))
        (deriv (fun u : ℝ => F (shift (u • v) X.val)) t) t ∧
      ‖deriv (fun u : ℝ => F (shift (u • v) X.val)) t‖ ≤ L := by
  obtain ⟨S, ν, hν, δ, M, hδ, _, hchart⟩ := hF
  let path := fun t : ℝ => pose (LinearIsometryEquiv.refl ℝ E) (t • v)
  let V : MotionCoord := (0, v)
  have hd (t : ℝ) : HasDerivAt path V t := by
    have hv : HasDerivAt (fun u : ℝ => u • v) v t := by
      simpa using (hasDerivAt_id' t).smul_const v
    exact (hasDerivAt_const t (ContinuousLinearMap.id ℝ E)).prodMk hv
  have hopen : IsOpen (path ⁻¹' Metric.ball origin δ) :=
    Metric.isOpen_ball.preimage (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
  have hzero : path 0 = origin := by simp only [path, zero_smul]; rfl
  refine ⟨S, ν, hν, path ⁻¹' Metric.ball origin δ, hopen.mem_nhds ?_, M * ‖V‖, ?_⟩
  · show path 0 ∈ Metric.ball origin δ
    rw [hzero]
    exact Metric.mem_ball_self hδ
  filter_upwards [hchart] with X hX
  obtain ⟨f, hf, heq, hb⟩ := hX
  intro t ht
  have hft := (hf.differentiableOn (by simp) (path t) ht).differentiableAt
    (Metric.isOpen_ball.mem_nhds ht)
  have hder : HasDerivAt (fun u : ℝ => F (shift (u • v) X.val)) (fderiv ℝ f (path t) V) t := by
    refine (hft.hasFDerivAt.comp_hasDerivAt t (hd t)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with u hu
    simpa only [act_refl, path, Function.comp_apply] using
      (heq (LinearIsometryEquiv.refl ℝ E) (u • v) hu).symm
  rw [hder.deriv]
  exact ⟨hder, (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hb (path t) ht).1 (norm_nonneg _))⟩

/-- Dominated differentiation at the identity for every direction. No joint
measurability of the action in the field and translation parameter is needed. -/
theorem integrable_dTest_and_hasDerivAt_mean_zero (hF : SmoothLocal P s F) (v : E) :
    Integrable (dTest F v) P.toMeasure ∧
    HasDerivAt (fun t : ℝ => mean P (F ∘ shift (t • v))) (mean P (dTest F v)) 0 := by
  obtain ⟨S, ν, hν, U, hU, L, hdiff⟩ := translation_derivative_bound hF.2.2 v
  let G := fun (t : ℝ) (X : ↥S) => F (shift (t • v) X.val)
  let D := fun (t : ℝ) (X : ↥S) => deriv (fun u => G u X) t
  have hFm := measurable_of_smoothLocal hF
  have hm (t : ℝ) : Measurable (G t) :=
    (hFm.comp (measurable_shift _)).comp measurable_subtypeVal
  have hdm := measurable_dTest hFm v
  have heq : D 0 =ᵐ[ν.toMeasure] fun X => dTest F v X.val :=
    hdiff.mono fun X hX => (dTest_eq (hX 0 (mem_of_mem_nhds hU)).1).symm
  have hD : AEStronglyMeasurable (D 0) ν.toMeasure :=
    (hdm.comp measurable_subtypeVal).aestronglyMeasurable.congr heq.symm
  have hint : Integrable (G 0) ν.toMeasure := by
    obtain ⟨M, hM⟩ := hF.2.1
    refine (integrable_const M).mono' (hm 0).aestronglyMeasurable ?_
    exact Eventually.of_forall fun X => (Real.norm_eq_abs _).le.trans (hM _)
  obtain ⟨hintD, hder⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := D) hU
      (.of_forall fun t => (hm t).aestronglyMeasurable) hint hD
      (hdiff.mono fun X hX t ht => (hX t ht).2) (integrable_const L)
      (hdiff.mono fun X hX t ht => (hX t ht).1)
  have hval : AEMeasurable (Subtype.val : ↥S → Field) ν.toMeasure :=
    measurable_subtypeVal.aemeasurable
  have hp : P.toMeasure = ν.toMeasure.map Subtype.val := by rw [← hν]; rfl
  have hmean (A : Field → ℝ) (hA : Measurable A) :
      mean P A = ∫ X : ↥S, A X.val ∂ν.toMeasure := by
    rw [mean, hp]
    exact integral_map hval hA.aestronglyMeasurable
  constructor
  · rw [hp]
    exact (integrable_map_measure hdm.aestronglyMeasurable hval).mpr (hintD.congr heq)
  · rw [hmean _ hdm, ← integral_congr_ae heq]
    exact hder.congr_of_eventuallyEq (.of_forall fun t =>
      hmean _ (hFm.comp (measurable_shift _)))

/-- Differentiate the mean at any time by applying the identity estimate to
the translated test. The probability measure is kept fixed. -/
theorem hasDerivAt_mean_shift (v : E) (t : ℝ)
    (ht : SmoothLocal P s (F ∘ shift (t • v))) :
    HasDerivAt (fun u : ℝ => mean P (F ∘ shift (u • v)))
      (mean P (dTest (F ∘ shift (t • v)) v)) t := by
  have hd := (integrable_dTest_and_hasDerivAt_mean_zero ht v).2
  have hc := hd.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [mul_one] at hc
  refine hc.congr_of_eventuallyEq (.of_forall fun u => ?_)
  change mean P (F ∘ shift (u • v)) =
    mean P ((F ∘ shift (t • v)) ∘ shift ((u - t) • v))
  rw [Function.comp_assoc, shift_comp, ← add_smul, add_sub_cancel]

/-! ## Integration along the translation segment -/

variable {p : Parameters} {K : Specification} {C r₀ H r : ℝ} {h : E}

/-- Popoviciu's inequality for a test taking values in `[-1,1]`. -/
theorem variance_le_one (P : State) (hm : Measurable F) (hb : ∀ X, |F X| ≤ 1) :
    variance P F ≤ 1 := by
  have hI : ∀ᵐ X ∂P.toMeasure, F X ∈ Icc (-1 : ℝ) 1 :=
    .of_forall fun X => abs_le.mp (hb X)
  have hvar := ProbabilityTheory.variance_le_sq_of_bounded hI hm.aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hm.aemeasurable] at hvar
  norm_num at hvar
  exact hvar

/-- At a fixed enclosing radius the gradient estimate controls the mean
derivative of every test bounded by one, uniformly in the smoothness data. -/
theorem abs_mean_dTest_le (hg : Gradient p K C r₀) (hC : 1 ≤ C) (hr₀ : 1 ≤ r₀)
    (hP : Interior p K H P) (hs : r₀ ≤ s) (hH : 64 * s ≤ H)
    {v : E} (hv : ‖v‖ = 1) (hF : SmoothLocal P s F) (hb : ∀ X, |F X| ≤ 1) :
    |mean P (dTest F v)| ≤ C / Real.sqrt (Real.log (H / s)) := by
  have hs' : 0 < s := zero_lt_one.trans_le (hr₀.trans hs)
  have hlog : 0 < Real.log (H / s) := Real.log_pos ((one_lt_div hs').mpr (by linarith))
  have hC' := zero_le_one.trans hC
  have hb' := variance_le_one P (measurable_of_smoothLocal hF) hb
  have hsq := (hg H P hP s hs hH v hv F hF).trans
    (mul_le_of_le_one_right (div_nonneg hC' hlog.le) hb')
  refine (Real.abs_le_sqrt hsq).trans ?_
  rw [Real.sqrt_div hC']
  exact div_le_div_of_nonneg_right (Real.sqrt_le_self_iff.mpr (.inr hC)) (Real.sqrt_nonneg _)

/-- A single bounded approximant. The same enclosing radius works for all
translations on the closed segment. The chart data may vary with `t`. -/
structure SegmentTest (P : State) (s : ℝ) (h : E) (F : Field → ℝ) : Prop where
  bound : ∀ X, |F X| ≤ 1
  smooth : ∀ t ∈ Icc (0 : ℝ) 1, SmoothLocal P s (F ∘ shift (t • h))

theorem SegmentTest.measurable (hF : SegmentTest P s h F) : Measurable F := by
  simpa only [zero_smul, shift_zero, Function.comp_id] using
    measurable_of_smoothLocal (hF.smooth 0 (left_mem_Icc.mpr zero_le_one))

/-- A shifted smear can be read in the original ball enlarged by the
Euclidean displacement, even though test functions use sup-norm coordinates. -/
theorem translateTest_mem_ball {f : Test} (hf : f ∈ regionTests (B r)) (a : E) :
    translateTest (-coord a) f ∈ regionTests (B (r + ‖a‖)) := by
  intro x hx
  have hx' : x + -(-coord a) ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_id.add continuous_const) hx
  rw [neg_neg] at hx'
  have hsum : coord.symm (x + coord a) ∈ Metric.ball (0 : E) r := hf hx'
  rw [Metric.mem_ball, dist_zero_right, map_add, ContinuousLinearEquiv.symm_apply_apply] at hsum
  change coord.symm x ∈ Metric.ball (0 : E) (r + ‖a‖)
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖coord.symm x‖ = ‖coord.symm x + a - a‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖coord.symm x + a‖ + ‖a‖ := norm_sub_le _ _
    _ < r + ‖a‖ := by gcongr

theorem measurable_shift_ball (r : ℝ) (a : E) :
    Measurable[regionSigma (B (r + ‖a‖)), regionSigma (B r)] (shift a) := by
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace Field := regionSigma (B (r + ‖a‖))
  apply Measurable.of_eval
  intro f
  let g : ↥(regionTests (B (r + ‖a‖))) :=
    ⟨translateTest (-coord a) f.val, translateTest_mem_ball f.property a⟩
  exact (measurable_pi_apply (X := fun _ => ℝ) g).comp (comap_measurable (observe (B (r + ‖a‖))))

/-- It suffices to check locality once, with a support increase strictly
less than one. Only the motion charts need to be supplied at each translate. -/
theorem SegmentTest.of_local {u : ℝ} (hu : u < r + 1) (hm : Measurable[regionSigma (B u)] F)
    (hb : ∀ X, |F X| ≤ 1)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, SmoothAtIdentity P (F ∘ shift (t • h))) :
    SegmentTest P (radius r₀ r h) h F := by
  refine ⟨hb, fun t ht => ⟨⟨u + ‖t • h‖, ?_, hm.comp (measurable_shift_ball _ _)⟩,
    ⟨1, fun X => hb _⟩, hs t ht⟩⟩
  have hn : ‖t • h‖ ≤ ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact lt_of_lt_of_le (by linarith : u + ‖t • h‖ < r + ‖h‖ + 1) (le_max_right _ _)

/-- Parametrize the segment by arclength so the direction in `Gradient` is a
unit vector. The mean value theorem applies to the real function of time. -/
theorem SegmentTest.mean_sub_le (hF : SegmentTest P s h F)
    (hg : Gradient p K C r₀) (hC : 1 ≤ C) (hr₀ : 1 ≤ r₀)
    (hP : Interior p K H P) (hs : r₀ ≤ s) (hH : 64 * s ≤ H) :
    |mean P F - mean P (F ∘ shift h)| ≤ C * ‖h‖ / Real.sqrt (Real.log (H / s)) := by
  by_cases hh : h = 0
  · simp [hh, shift_zero]
  have hh' := norm_pos_iff.mpr hh
  let v := ‖h‖⁻¹ • h
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hh
  have hEnd : ‖h‖ • v = h := smul_inv_smul₀ hh'.ne' _
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ‖h‖) : SmoothLocal P s (F ∘ shift (t • v)) := by
    have hfrac : t / ‖h‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hh'.le, (div_le_one hh').mpr ht.2⟩
    simpa only [v, smul_smul, div_eq_mul_inv] using hF.smooth _ hfrac
  let m := fun t : ℝ => mean P (F ∘ shift (t • v))
  let m' := fun t : ℝ => mean P (dTest (F ∘ shift (t • v)) v)
  have hd : ∀ t ∈ Icc (0 : ℝ) ‖h‖, HasDerivWithinAt m (m' t) (Icc 0 ‖h‖) t :=
    fun t hmem => (hasDerivAt_mean_shift v t (ht t hmem)).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0 : ℝ) ‖h‖, ‖m' t‖ ≤ C / Real.sqrt (Real.log (H / s)) := by
    intro t hmem
    rw [Real.norm_eq_abs]
    exact abs_mean_dTest_le hg hC hr₀ hP hs hH hv (ht t hmem) (fun X => hF.bound _)
  have hmv := (convex_Icc (0 : ℝ) ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hh'.le) (right_mem_Icc.mpr hh'.le)
  rw [abs_sub_comm]
  simpa only [m, hEnd, zero_smul, shift_zero, Function.comp_id, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg hh'.le, div_mul_eq_mul_div] using hmv

/-! ## Approximation of observables

The convergence needed below only concerns two means. For constructions by
an approximate identity, almost sure convergence at both endpoints suffices. -/

/-- A common sequence of bounded smooth tests approximating the means of
`F` under the original and shifted law. There is no bound on derivatives
uniform in the sequence, and no convergence is required between endpoints. -/
def SmoothApproximation (P : State) (s : ℝ) (h : E) (F : Field → ℝ) : Prop :=
  ∃ A : ℕ → Field → ℝ, (∀ n, SegmentTest P s h (A n)) ∧
    Tendsto (fun n => mean P (A n)) atTop (𝓝 (mean P F)) ∧
    Tendsto (fun n => mean P (A n ∘ shift h)) atTop (𝓝 (mean P (F ∘ shift h)))

/-- Bounded convergence supplies both endpoint limits from pointwise limits
almost surely under the two laws. -/
theorem SmoothApproximation.of_ae {A : ℕ → Field → ℝ}
    (hA : ∀ n, SegmentTest P s h (A n))
    (h₀ : ∀ᵐ X ∂P.toMeasure, Tendsto (fun n => A n X) atTop (𝓝 (F X)))
    (h₁ : ∀ᵐ X ∂(P.map (shift h)).toMeasure, Tendsto (fun n => A n X) atTop (𝓝 (F X))) :
    SmoothApproximation P s h F := by
  refine ⟨A, hA, ?_, ?_⟩
  · exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hA n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun X => (Real.norm_eq_abs _).le.trans ((hA n).bound X)) h₀
  · exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((hA n).measurable.comp (measurable_shift h)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun X => (Real.norm_eq_abs _).le.trans ((hA n).bound _))
      (ae_of_ae_map (measurable_shift h).aemeasurable h₁)

/-- A convergence proof on a realization also suffices. Unlike simultaneous
regularity in every motion, convergence of a sequence at a fixed endpoint
is a measurable event in the ambient field space. -/
theorem SmoothApproximation.of_realization {A : ℕ → Field → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω} {X : Ω → Field}
    (hX : Measurable X) (hν : ν.map X = P) (hm : Measurable F)
    (hA : ∀ n, SegmentTest P s h (A n))
    (h₀ : ∀ᵐ ω ∂ν.toMeasure, Tendsto (fun n => A n (X ω)) atTop (𝓝 (F (X ω))))
    (h₁ : ∀ᵐ ω ∂ν.toMeasure,
      Tendsto (fun n => A n (shift h (X ω))) atTop (𝓝 (F (shift h (X ω))))) :
    SmoothApproximation P s h F := by
  have he := measurableSet_tendsto_fun (l := atTop) (fun n => (hA n).measurable) hm
  refine SmoothApproximation.of_ae hA ?_ ?_
  · rw [← hν, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hX.aemeasurable he).mpr h₀
  · rw [← hν, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_shift h) hX]
    exact (ae_map_iff ((measurable_shift h).comp hX).aemeasurable he).mpr h₁

/-- Pass the common estimate to the two endpoint means. -/
theorem SmoothApproximation.mean_sub_le (hF : SmoothApproximation P s h F)
    (hg : Gradient p K C r₀) (hC : 1 ≤ C) (hr₀ : 1 ≤ r₀)
    (hP : Interior p K H P) (hs : r₀ ≤ s) (hH : 64 * s ≤ H) :
    |mean P F - mean P (F ∘ shift h)| ≤ C * ‖h‖ / Real.sqrt (Real.log (H / s)) := by
  obtain ⟨A, hA, h₀, h₁⟩ := hF
  exact le_of_tendsto (h₀.sub h₁).abs
    (.of_forall fun n => (hA n).mean_sub_le hg hC hr₀ hP hs hH)

/-! ## From cylinder tests to all marginal events -/

/-- Read a finite list of smears supported in `W` and apply the test `g`. -/
def cylinder {W : Set Space} (I : Finset ↥(regionTests W)) (g : (↥I → ℝ) → ℝ)
    (X : Field) : ℝ := g (I.restrict (observe W X))

theorem measurable_cylinder {W : Set Space} {I : Finset ↥(regionTests W)}
    {g : (↥I → ℝ) → ℝ} (hg : Continuous g) : Measurable (cylinder I g) :=
  hg.measurable.comp ((Finset.measurable_restrict (X := fun _ => ℝ) I).comp
    (measurable_observe W))

theorem mean_map_shift (P : State) (h : E) (hF : Measurable F) :
    mean (P.map (shift h)) F = mean P (F ∘ shift h) :=
  integral_map (measurable_shift h).aemeasurable hF.aestronglyMeasurable

/-- For two arbitrary field laws, testing continuous cylinders suffices for
the supremum over all events of the marginal. -/
theorem tvLe_marginal_of_cylinders {Q : State} {W : Set Space} {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ (I : Finset ↥(regionTests W)) (g : (↥I → ℝ) → ℝ), Continuous g →
      (∀ y, g y ∈ Icc (0 : ℝ) 1) → |mean P (cylinder I g) - mean Q (cylinder I g)| ≤ d) :
    TVLe (marginal P W) (marginal Q W) d := by
  unfold TVLe marginal
  refine Variation.abs_measureReal_sub_le_of_continuous_cylinders hd fun I g hg hg' => ?_
  have hm : Measurable (fun x : ↥(regionTests W) → ℝ => g (I.restrict x)) :=
    hg.measurable.comp (Finset.measurable_restrict (X := fun _ => ℝ) I)
  rw [integral_map (measurable_observe W).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_observe W).aemeasurable hm.aestronglyMeasurable]
  exact hb I g hg hg'

/-- The remaining smoothing input for Section 25. For each admissible
nonzero displacement and each continuous [0,1]-valued cylinder in `B r`,
approximate its two means by a single sequence of tests bounded by one.
All translates along the segment must be `SmoothLocal` at the enclosing
radius `max r₀ (r + ‖h‖ + 1)`. The motion chart already supplies local
uniform bounds for differentiation. No gradient or event bound is assumed. -/
def Smoothing (p : Parameters) (K : Specification) (r₀ : ℝ) : Prop :=
  ∀ (H : ℝ) (P : State), Interior p K H P → ∀ r : ℝ, 0 < r → ∀ h : E,
    64 * radius r₀ r h ≤ H → h ≠ 0 →
    ∀ (I : Finset ↥(regionTests (B r))) (g : (↥I → ℝ) → ℝ), Continuous g →
      (∀ y, g y ∈ Icc (0 : ℝ) 1) →
      SmoothApproximation P (radius r₀ r h) h (cylinder I g)

/-- The last paragraph of the proof of Theorem 25.1. At zero displacement
the two cylinder means agree without using any smoothing. -/
theorem translationBound_of_gradient (hg : Gradient p K C r₀) (hC : 1 ≤ C)
    (hr₀ : 1 ≤ r₀) (hsm : Smoothing p K r₀) : TranslationBound p K C r₀ := by
  intro H P hP r hr h hH
  have hd := div_nonneg (mul_nonneg (zero_le_one.trans hC) (norm_nonneg h))
    (Real.sqrt_nonneg (Real.log (H / radius r₀ r h)))
  refine tvLe_marginal_of_cylinders hd fun I g hc hb => ?_
  rw [mean_map_shift P h (measurable_cylinder hc)]
  by_cases hh : h = 0
  · simp [hh, shift_zero]
  exact (hsm H P hP r hr h hH hh I g hc hb).mean_sub_le hg hC hr₀ hP (le_max_left _ _) hH

/-- Assemble both conclusions with the same constants. -/
theorem quantitative_of_gradient (hg : Gradient p K C r₀) (hC : 1 ≤ C)
    (hr₀ : 1 ≤ r₀) (hsm : Smoothing p K r₀) : Quantitative p K :=
  ⟨C, r₀, hC, hr₀, hg, translationBound_of_gradient hg hC hr₀ hsm⟩

end Ordered.Lift
end
