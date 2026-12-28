-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Std.Tactic.BVDecide.Normalize.Prop
public import Ordered.Model
public import QuarticField.Fields

/-! Section 25. Continuous cylinder tests on the actual space of test smears.
The finite coordinate set can change with the approximation index. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped ENNReal Topology symmDiff
namespace Ordered.Comparison

variable {U W : Set Space} {T : State} {f g : Field → ℝ}

/-- A continuous function of finitely many observations supported in U,
with values in the unit interval. -/
def Cylinder (U : Set Space) (f : Field → ℝ) : Prop :=
  ∃ (I : Finset ↥(regionTests U)) (u : C((↥I → ℝ), ℝ)),
    (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧ f = fun X => u (I.restrict (observe U X))

theorem Cylinder.measurable (hf : Cylinder U f) : Measurable f := by
  obtain ⟨I, u, _, rfl⟩ := hf
  exact u.continuous.measurable.comp (I.measurable_restrict.comp (measurable_observe U))

theorem Cylinder.unit (hf : Cylinder U f) (X : Field) : f X ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨I, u, hu, rfl⟩ := hf
  exact hu _

theorem Cylinder.abs_le (hf : Cylinder U f) (X : Field) : |f X| ≤ 1 := by
  rw [abs_of_nonneg (hf.unit X).1]
  exact (hf.unit X).2

theorem jet_smul (a : ℝ) (t : Test) : jet (a • t) = a • jet t := by
  funext j
  rw [Pi.smul_apply]
  unfold jet
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  exact iteratedFDeriv_const_smul_apply (a := a) (i := j.val)
    ((t.contDiff.of_le (by simp)).contDiffAt)

/-- Local convergence controls the Sobolev unit ball. Normalize each test
and then use homogeneity on the given distributional realizations. -/
theorem tendsto_smear {X : ℕ → Field} {Y : Field}
    (hx : ∀ n, LocallyHMinus3 (X n)) (hy : LocallyHMinus3 Y)
    (h : LocalConvergence X Y) (t : Test) : Tendsto (fun n => X n t) atTop (𝓝 (Y t)) := by
  let a := (1 + sobolev3 t)⁻¹
  have hpos : 0 < 1 + sobolev3 t := by unfold sobolev3; positivity
  have ha : 0 < a := inv_pos.mpr hpos
  have hnorm : sobolev3 (a • t) ≤ 1 := by
    rw [sobolev3, jet_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    unfold a
    rw [inv_mul_le_iff₀ hpos, mul_one]
    unfold sobolev3
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : IsCompact (tsupport (a • t)) := (a • t).hasCompactSupport
  filter_upwards [h _ hc (a * ε) (by positivity)] with n hn
  have hle := hn (a • t) (Subset.refl _) hnorm
  rw [(hx n).2.1, hy.2.1, ← mul_sub, abs_mul, abs_of_pos ha] at hle
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left hle ha.le

theorem Cylinder.observable (hf : Cylinder U f) : ContinuousObservable f := by
  refine ⟨hf.measurable, ⟨1, hf.abs_le⟩, ?_⟩
  intro X Y hx hy h
  obtain ⟨I, u, _, rfl⟩ := hf
  apply (u.continuous.tendsto _).comp
    (f := fun n => I.restrict (observe U (X n)))
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_smear hx hy h i.val.val

theorem Cylinder.product (hf : Cylinder U f) (hg : Cylinder W g) :
    ContinuousObservable (fun X => f X * g X) := by
  refine ⟨hf.measurable.mul hg.measurable, ⟨1, ?_⟩, ?_⟩
  · intro X
    rw [abs_mul]
    exact (mul_le_mul (hf.abs_le X) (hg.abs_le X) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  · intro X Y hx hy h
    exact (hf.observable.2.2 X Y hx hy h).mul (hg.observable.2.2 X Y hx hy h)

/-- On a finite-dimensional projection, approximate an event by a continuous
function equal to the indicator off a set of arbitrarily small measure. -/
private theorem continuous_approx {I : Type} [Fintype I] (μ : Measure (I → ℝ))
    [IsFiniteMeasure μ] {A : Set (I → ℝ)} (ha : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u : C((I → ℝ), ℝ), (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
      μ {x | u x ≠ A.indicator (1 : (I → ℝ) → ℝ) x} ≤ ε := by
  have h := ENNReal.half_pos hε.ne'
  obtain ⟨F, hF, hFc, h₁⟩ := ha.exists_isClosed_sdiff_lt (measure_ne_top μ _) h.ne'
  obtain ⟨G, hG, hGc, h₂⟩ := ha.compl.exists_isClosed_sdiff_lt (measure_ne_top μ _) h.ne'
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed hGc hFc
    (disjoint_left.mpr fun _ hx hy => hG hx (hF hy))
  refine ⟨u, hu, ?_⟩
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add h₁.le h₂.le).trans_eq (ENNReal.add_halves _)))
  intro x hx
  by_cases hA : x ∈ A
  · exact Or.inl ⟨hA, fun hf => hx ((hu₁ hf).trans (indicator_of_mem hA _).symm)⟩
  · exact Or.inr ⟨hA, fun hg => hx ((hu₀ hg).trans (indicator_of_notMem hA _).symm)⟩

/-- Approximation under one marginal uses the cylinder ring and ordinary
finite-dimensional regularity. No topology on the full product is needed. -/
theorem cylinder_approx (T : State) {A : Set Field} (ha : MeasurableSet[regionSigma U] A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f, Cylinder U f ∧ T.toMeasure {X | f X ≠ A.indicator (1 : Field → ℝ) X} ≤ ε := by
  obtain ⟨S, hs, rfl⟩ := ha
  let μ := T.toMeasure.map (observe U)
  let α := fun _ : ↥(regionTests U) => ℝ
  have h := ENNReal.half_pos hε.ne'
  obtain ⟨D, hD, hsmall⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
    (isSetRing_measurableCylinders (α := α))
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders α),
      by simp⟩ generateFrom_measurableCylinders.symm hs h
  obtain ⟨I, B', hB, rfl⟩ := (mem_measurableCylinders _).mp hD
  obtain ⟨u, hu, he⟩ := continuous_approx (μ.map I.restrict) hB h
  let E' := {x | u x ≠ B'.indicator (1 : (↥I → ℝ) → ℝ) x}
  have hm : MeasurableSet E' :=
    (measurableSet_eq_fun u.continuous.measurable (measurable_const.indicator hB)).compl
  rw [Measure.map_apply I.measurable_restrict hm] at he
  refine ⟨_, ⟨I, u, hu, rfl⟩, ?_⟩
  have htot := (measure_union_le (μ := μ) _ _).trans (add_le_add he hsmall.le)
  have htot' := htot.trans_eq (ENNReal.add_halves ε)
  unfold μ at htot'
  rw [Measure.map_apply (measurable_observe U)
    ((I.measurable_restrict hm).union (hB.cylinder.symmDiff hs))] at htot'
  refine le_trans (measure_mono ?_) htot'
  intro X hx
  by_cases hb : I.restrict (observe U X) ∈ B' <;> by_cases hs' : observe U X ∈ S
  · left
    change u _ ≠ B'.indicator _ _
    rw [indicator_of_mem hb]
    have hXS : X ∈ observe U ⁻¹' S := hs'
    exact fun h' => hx (h'.trans (indicator_of_mem hXS (1 : Field → ℝ)).symm)
  · exact Or.inr (Or.inl ⟨hb, hs'⟩)
  · exact Or.inr (Or.inr ⟨hs', hb⟩)
  · left
    change u _ ≠ B'.indicator _ _
    rw [indicator_of_notMem hb]
    have hXS : X ∉ observe U ⁻¹' S := hs'
    exact fun h' => hx (h'.trans (indicator_of_notMem hXS (1 : Field → ℝ)).symm)

/-- A summable choice of approximation errors gives eventual agreement
almost surely for the fixed event. -/
theorem cylinder_sequence (T : State) {A : Set Field} (ha : MeasurableSet[regionSigma U] A) :
    ∃ F : ℕ → Field → ℝ, (∀ n, Cylinder U (F n)) ∧
      ∀ᵐ X ∂T.toMeasure, ∀ᶠ n in atTop, F n X = A.indicator (1 : Field → ℝ) X := by
  choose F hf he using fun n : ℕ =>
    cylinder_approx T ha (show 0 < (2⁻¹ : ℝ≥0∞)^n from
      pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
  have ht := (tsum_le_tsum (f := fun n =>
    T.toMeasure {X | F n X ≠ A.indicator (1 : Field → ℝ) X})
      (g := fun n => (2⁻¹ : ℝ≥0∞)^n) he).trans_eq ENNReal.tsum_geometric_two
  refine ⟨F, hf, ?_⟩
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top (by norm_num) ht)] with X hx
  exact hx.mono fun _ hn => not_not.mp hn

private theorem tendsto_event_integral {F : ℕ → Field → ℝ} {A : Set Field}
    (ha : MeasurableSet A) (hm : ∀ n, Measurable (F n)) (hb : ∀ n X, |F n X| ≤ 1)
    (he : ∀ᵐ X ∂T.toMeasure, ∀ᶠ n in atTop, F n X = A.indicator (1 : Field → ℝ) X) :
    Tendsto (fun n => ∫ X, F n X ∂T.toMeasure) atTop (𝓝 (T.toMeasure.real A)) := by
  rw [← integral_indicator_one ha]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun X => ?_) ?_
  · exact (Real.norm_eq_abs _).trans_le (hb n X)
  · filter_upwards [he] with X hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm)

/-- Test inequality before passing to events. -/
def CylinderBound (T : State) (U W : Set Space) (C : ℝ) : Prop :=
  ∀ f g, Cylinder U f → Cylinder W g →
    (∫ X, f X * g X ∂T.toMeasure) ≤
      (∫ X, g X ∂T.toMeasure) * (C * ∫ X, f X ∂T.toMeasure)

theorem CylinderBound.events {C : ℝ} (h : CylinderBound T U W C)
    {A D : Set Field} (ha : MeasurableSet[regionSigma U] A)
    (hd : MeasurableSet[regionSigma W] D) :
    T.toMeasure.real (D ∩ A) ≤ T.toMeasure.real D * (C * T.toMeasure.real A) := by
  obtain ⟨F, hf, he⟩ := cylinder_sequence T ha
  obtain ⟨G, hg, he'⟩ := cylinder_sequence T hd
  have ha' := regionSigma_le U A ha
  have hd' := regionSigma_le W D hd
  have hl := tendsto_event_integral ha' (fun n => (hf n).measurable)
    (fun n => (hf n).abs_le) he
  have hr := tendsto_event_integral hd' (fun n => (hg n).measurable)
    (fun n => (hg n).abs_le) he'
  have hj : Tendsto (fun n => ∫ X, F n X * G n X ∂T.toMeasure)
      atTop (𝓝 (T.toMeasure.real (D ∩ A))) := by
    refine tendsto_event_integral (hd'.inter ha')
      (fun n => (hf n).measurable.mul (hg n).measurable) ?_ ?_
    · intro n X
      rw [abs_mul]
      exact (mul_le_mul ((hf n).abs_le X) ((hg n).abs_le X) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    filter_upwards [he, he'] with X hX hX'
    filter_upwards [hX, hX'] with n hn hn'
    rw [hn, hn']
    by_cases hA : X ∈ A <;> by_cases hD : X ∈ D <;> simp [hA, hD]
  exact le_of_tendsto_of_tendsto' hj (hr.mul (hl.const_mul C))
    (fun n => h _ _ (hf n) (hg n))

/-- An arbitrarily small additive error is allowed on the uncut mesh.
The threshold can depend on both tests, the physical side and the error. -/
def MeshBound (p : Parameters) (s : ℕ) (U W : Set Space) (C : ℝ) : Prop :=
  ∀ f g, Cylinder U f → Cylinder W g → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∫ X, f X * g X ∂(torusState p n s).toMeasure) ≤
      (∫ X, g X ∂(torusState p n s).toMeasure) *
        (C * ∫ X, f X ∂(torusState p n s).toMeasure) + ε

theorem MeshBound.limit {p : Parameters} {s : ℕ} {C : ℝ}
    (h : MeshBound p s U W C) (ht : Reference p s T) : CylinderBound T U W C := by
  intro f g hf hg
  have hlim := ht.2.2.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto_of_tendsto (hlim _ (hf.product hg))
    (((hlim _ hg.observable).mul ((hlim _ hf.observable).const_mul C)).add_const ε)
    (h f g hf hg ε hε)

end Ordered.Comparison
end
