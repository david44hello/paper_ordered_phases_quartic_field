-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Fields
public import Ordered.Proofs.ComparisonCylinders
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Section 3. Pass a moment of a difference of two independent copies
to the continuum, then transfer it to two different states. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical Topology ENNReal
namespace Ordered.TwoCopy

/-- An observable with finite-dimensional continuous dependence suffices.
No topology on the ambient product of all field coordinates is needed. -/
structure Statistic (F : Field → ℝ) : Prop where
  meas : Measurable F
  conv : ∀ X Y, (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y →
    LocalConvergence X Y → Tendsto (fun n => F (X n)) atTop (𝓝 (F Y))

variable {F : Field → ℝ} {P Q T : State} {k : ℕ} {M : ℝ}

theorem Statistic.weak (hf : Statistic F) {S : ℕ → State} (hw : LocalWeak S T) :
    Tendsto (fun n => (S n).map F) atTop (𝓝 (T.map F)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have he (R : State) : (∫ z, g z ∂(R.map F).toMeasure) =
      ∫ X, g (F X) ∂R.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hf.meas.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  simp_rw [he]
  refine hw.2.2 (fun X => g (F X)) ⟨g.continuous.measurable.comp hf.meas,
    ⟨‖g‖, fun X => ?_⟩, fun X Y hx hy h => ?_⟩
  · simpa using g.norm_coe_le_norm (F X)
  · exact (g.continuous.tendsto _).comp (hf.conv X Y hx hy h)

/-- The extended integral retains the finiteness assertion even before
integrability of the continuum observables is known. -/
def moment (P Q : State) (F : Field → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((F z.1 - F z.2)^k) ∂P.toMeasure.prod Q.toMeasure

theorem moment_map (P Q : State) (hf : Measurable F) (k : ℕ) :
    moment P Q F k = ∫⁻ z, ENNReal.ofReal ((z.1 - z.2)^k)
      ∂((P.map F).prod (Q.map F)).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_prod_map _ _ hf hf,
    lintegral_map (by fun_prop) (hf.prodMap hf)]
  rfl

/-- Lower semicontinuity at one fixed even order. -/
theorem Statistic.lsc (hf : Statistic F) {S : ℕ → State} (hw : LocalWeak S T)
    (he : Even k) {b : ℝ≥0∞} (h : ∀ᶠ n in atTop, moment (S n) (S n) F k ≤ b) :
    moment T T F k ≤ b := by
  let μ := fun n => ((S n).map F).prod ((S n).map F)
  let ν := (T.map F).prod (T.map F)
  have ht : Tendsto μ atTop (𝓝 ν) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((hf.weak hw).prodMk_nhds (hf.weak hw))
  simp_rw [moment_map _ _ hf.meas] at h ⊢
  have ho : ∀ G, IsOpen G → ν.toMeasure G ≤ atTop.liminf (fun i => (μ i).toMeasure G) :=
    fun _ hg => ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hg
  exact (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun z : ℝ × ℝ => (z.1 - z.2)^k) (by fun_prop) (fun _ => he.pow_nonneg _) ho).trans
      (liminf_le_of_frequently_le' h.frequently)

/-- Domination on the observed coordinates is enough. -/
theorem map_le {D : Set Space} {c : ℝ≥0∞} (h : marginal P D ≤ c • marginal T D)
    {G : (↥(regionTests D) → ℝ) → ℝ} (hg : Measurable G) :
    P.toMeasure.map (G ∘ observe D) ≤ c • T.toMeasure.map (G ∘ observe D) := by
  rw [← Measure.map_map hg (measurable_observe D),
    ← Measure.map_map hg (measurable_observe D), ← Measure.map_smul c hg.aemeasurable]
  exact Measure.map_mono h hg

theorem moment_le {c : ℝ≥0∞} (hf : Measurable F)
    (hp : P.toMeasure.map F ≤ c • T.toMeasure.map F)
    (hq : Q.toMeasure.map F ≤ c • T.toMeasure.map F) :
    moment P Q F k ≤ c * c * moment T T F k := by
  have hd := Measure.prod_mono hp hq
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hd
  rw [moment_map P Q hf, moment_map T T hf, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ← smul_eq_mul (c*c), ← lintegral_smul_measure]
  exact lintegral_mono' hd le_rfl

/-- The probability-space Hölder step, via Jensen at the even exponent. -/
theorem expectation_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (he : Even k)
    (hk : 1 ≤ k) (hm : 0 ≤ M)
    (h : (∫⁻ z, ENNReal.ofReal (f z ^ k) ∂μ) ≤ ENNReal.ofReal (M^k)) :
    Integrable f μ ∧ |∫ z, f z ∂μ| ≤ M := by
  have hn : 0 ≤ᵐ[μ] fun z => f z ^ k := ae_of_all _ fun z => he.pow_nonneg _
  have hi : Integrable (fun z => f z ^ k) μ :=
    ⟨(hf.pow_const k).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hif : Integrable f μ := by
    have hi' : Integrable (fun z => ‖f z‖ ^ k) μ := by
      simpa only [Real.norm_eq_abs, he.pow_abs] using hi
    have hi₁ := integrable_norm_pow_of_le hf.aestronglyMeasurable hk hi'
    simp only [pow_one] at hi₁
    exact (integrable_norm_iff hf.aestronglyMeasurable).mp hi₁
  refine ⟨hif, ?_⟩
  have hj := he.convexOn_pow.map_integral_le (by fun_prop) isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hif hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  apply le_of_pow_le_pow_left₀ (n := k) (by omega) hm
  rw [he.pow_abs]
  exact hj.trans ((ENNReal.ofReal_le_ofReal_iff (pow_nonneg hm _)).mp h)

/-- Each of the two marginal comparisons costs one copy of the surface
exponent. The root only enters after the measure comparison. -/
theorem transfer (hf : Measurable F) (he : Even k) (hk : 1 ≤ k)
    {a : ℝ} (hm : 0 ≤ M)
    (hp : P.toMeasure.map F ≤ ENNReal.ofReal (Real.exp a) • T.toMeasure.map F)
    (hq : Q.toMeasure.map F ≤ ENNReal.ofReal (Real.exp a) • T.toMeasure.map F)
    (h : moment T T F k ≤ ENNReal.ofReal (M^k)) :
    Integrable (fun z : Field × Field => F z.1 - F z.2) (P.toMeasure.prod Q.toMeasure) ∧
    |∫ z, F z.1 - F z.2 ∂P.toMeasure.prod Q.toMeasure| ≤ Real.exp (2*a/k) * M := by
  refine expectation_bound ((hf.comp measurable_fst).sub (hf.comp measurable_snd))
    he hk (by positivity) ((moment_le hf hp hq).trans ?_)
  refine (mul_le_mul_right h _).trans_eq ?_
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hk', two_mul, Real.exp_add,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- Integrability of a difference under an independent coupling gives
integrability on each side. This will also be applied to a singleton pair. -/
theorem marginals_integrable
    (hi : Integrable (fun z : Field × Field => F z.1 - F z.2)
      (P.toMeasure.prod Q.toMeasure)) :
    Integrable F P.toMeasure ∧ Integrable F Q.toMeasure := by
  obtain ⟨x, hx⟩ := hi.prod_right_ae.exists
  obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
  constructor
  · have h := hy.add (integrable_const (F y))
    simpa [Pi.add_def] using h
  · have h := (integrable_const (F x)).sub hx
    simpa [Pi.sub_def] using h

theorem difference_mean
    (hi : Integrable (fun z : Field × Field => F z.1 - F z.2)
      (P.toMeasure.prod Q.toMeasure)) :
    (∫ z, F z.1 - F z.2 ∂P.toMeasure.prod Q.toMeasure) =
      (∫ x, F x ∂P.toMeasure) - ∫ y, F y ∂Q.toMeasure := by
  obtain ⟨hp, hq⟩ := marginals_integrable hi
  rw [integral_sub (hp.comp_fst _) (hq.comp_snd _), integral_fun_fst, integral_fun_snd]
  simp

end Ordered.TwoCopy
end
