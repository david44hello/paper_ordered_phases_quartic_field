-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import QuarticField.Extremal
public import QuarticField.Consistency

/-! Section 3. Translation-invariant events and extremality of DLR laws.
Finite test-coordinate cylinders suffice even on the uncountable product of smear
coordinates. By moving their supports beyond growing balls we obtain a single
representative measurable in every bounded domain's open exterior. -/

@[expose] public section
noncomputable section

open MeasureTheory QuarticField Set Filter
open scoped Classical ENNReal symmDiff

namespace Ordered.Witness

variable {P : State} {A : Set Field} {p : Parameters} {K : Specification}

/-- Approximation in probability by an event in finitely many test coordinates. -/
theorem cylinder_approx (P : State) (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C ∈ measurableCylinders (fun _ : Test => ℝ), P.toMeasure (C ∆ A) < ε := by
  refine exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders ?_ generateFrom_measurableCylinders.symm hA hε
  exact ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
    (univ_mem_measurableCylinders _), by simp⟩

/-- For any fixed cylinder, every sufficiently long translation of its tests
has all supports disjoint from the closure of the specified bounded set. -/
theorem cylinder_exterior {C : Set Field}
    (hC : C ∈ measurableCylinders (fun _ : Test => ℝ))
    {D : Set Space} (hD : Bornology.IsBounded D) :
    ∃ r : ℝ, ∀ z : Space, r < ‖z‖ →
      MeasurableSet[regionSigma (exterior D)] (translateField z ⁻¹' C) := by
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  have hc : IsCompact (⋃ f : ↥I, tsupport f.val) :=
    isCompact_iUnion fun f => f.val.hasCompactSupport
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨L, hL⟩ := hD.closure.exists_norm_le
  refine ⟨L + R, fun z hz => ?_⟩
  have hs (f : ↥I) : translateTest z f.val ∈ regionTests (exterior D) := by
    intro x hx hxD
    have hx' : x + -z ∈ tsupport f.val :=
      tsupport_comp_subset_preimage (f := fun y : Space => y + -z) f.val
        (continuous_id.add continuous_const) hx
    have hnorm : ‖x + -z‖ ≤ R := hR _ (mem_iUnion.mpr ⟨f, hx'⟩)
    apply hz.not_ge
    calc
      ‖z‖ = ‖x - (x + -z)‖ := by rw [← sub_eq_add_neg, sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x + -z‖ := norm_sub_le _ _
      _ ≤ L + R := add_le_add (hL x hxD) hnorm
  let read : Inside (exterior D) → (↥I → ℝ) :=
    fun X f => X ⟨translateTest z f.val, hs f⟩
  have hr : Measurable read := Measurable.of_eval fun f =>
    measurable_pi_apply (⟨translateTest z f.val, hs f⟩ : ↥(regionTests (exterior D)))
  have ho : Measurable[regionSigma (exterior D)] (observe (exterior D)) :=
    Measurable.of_comap_le le_rfl
  exact (hr.comp ho) hS

/-- Translation preserves the error, with the exceptional set allowed to
depend on the particular translation being used. -/
theorem translate_error (hA : MeasurableSet A)
    {z : Space} (hi : P.map (translateField z) = P)
    (hz : translateField z ⁻¹' A =ᵐ[P.toMeasure] A)
    {C : Set Field} (hC : MeasurableSet C) :
    P.toMeasure ((translateField z ⁻¹' C) ∆ A) = P.toMeasure (C ∆ A) := by
  have hc : (translateField z ⁻¹' C) =ᵐ[P.toMeasure] (translateField z ⁻¹' C) := .rfl
  rw [← measure_congr (ae_eq_set_symmDiff hc hz),
    ← preimage_symmDiff, ← Measure.map_apply (measurable_translateField z) (hC.symmDiff hA),
    ← ProbabilityMeasure.toMeasure_map, hi]

/-- It suffices to have arbitrarily long translations preserving the law and event. -/
theorem exterior_approx (hA : MeasurableSet A)
    (hinv : ∀ r : ℝ, ∃ z : Space, r < ‖z‖ ∧ P.map (translateField z) = P ∧
      translateField z ⁻¹' A =ᵐ[P.toMeasure] A)
    {D : Set Space} (hD : Bornology.IsBounded D) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set Field, MeasurableSet[regionSigma (exterior D)] B ∧
      P.toMeasure (B ∆ A) < ε := by
  obtain ⟨C, hC, hCA⟩ := cylinder_approx P hA hε
  obtain ⟨r, hr⟩ := cylinder_exterior hC hD
  obtain ⟨z, hz, hi, he⟩ := hinv r
  refine ⟨_, hr z hz, ?_⟩
  rwa [translate_error hA hi he (.of_mem_measurableCylinders hC)]

/-- Choose summable approximation errors. Borel-Cantelli gives eventual
agreement almost surely. Discarding any finite prefix leaves the same liminf,
so the representative works simultaneously for all bounded sets. -/
theorem exists_tail_version_of_unbounded (hA : MeasurableSet A)
    (hinv : ∀ r : ℝ, ∃ z : Space, r < ‖z‖ ∧ P.map (translateField z) = P ∧
      translateField z ⁻¹' A =ᵐ[P.toMeasure] A) :
    ∃ B : Set Field, A =ᵐ[P.toMeasure] B ∧
      ∀ D : Set Space, Bornology.IsBounded D → MeasurableSet[regionSigma (exterior D)] B := by
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' ENNReal.top_ne_zero ℕ
  choose B hB hBA using fun n : ℕ => exterior_approx hA hinv
    (D := Metric.closedBall 0 (n : ℝ)) Metric.isBounded_closedBall (hε n)
  have hfin : (∑' n, P.toMeasure (B n ∆ A)) ≠ ∞ :=
    ((tsum_le_tsum (show (fun n => P.toMeasure (B n ∆ A)) ≤ ε from
      fun n => (hBA n).le)).trans_lt hsum).ne
  refine ⟨liminf B atTop, ?_, ?_⟩
  · filter_upwards [ae_eventually_notMem hfin] with X hX
    rw [mem_liminf_iff_eventually_mem]
    constructor
    · intro hx
      filter_upwards [hX] with n hn
      by_contra h
      exact hn (mem_symmDiff.mpr (.inr ⟨hx, h⟩))
    · intro hx
      obtain ⟨n, hn, hx'⟩ := (hX.and hx).exists
      by_contra h
      exact hn (mem_symmDiff.mpr (.inl ⟨hx', h⟩))
  · intro D hD
    obtain ⟨r, hr⟩ := hD.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt r
    rw [← liminf_nat_add B N]
    refine @MeasurableSet.measurableSet_liminf Field (regionSigma (exterior D))
      (fun n => B (n + N)) ?_
    intro n
    have hs : D ⊆ Metric.closedBall 0 ((n + N : ℕ) : ℝ) :=
      hr.trans (Metric.closedBall_subset_closedBall
        (hN.le.trans (Nat.cast_le.mpr (Nat.le_add_left N n))))
    exact exterior_antitone hs _ (hB (n + N))

/-- A common exterior representative of a translation-invariant event. -/
theorem exists_tail_version (hi : Invariant P) (hA : MeasurableSet A)
    (hinv : ∀ z, translateField z ⁻¹' A =ᵐ[P.toMeasure] A) :
    ∃ B : Set Field, A =ᵐ[P.toMeasure] B ∧
      ∀ D : Set Space, Bornology.IsBounded D → MeasurableSet[regionSigma (exterior D)] B := by
  apply exists_tail_version_of_unbounded hA
  intro r
  obtain ⟨z, hz⟩ := exists_norm_eq Space (le_max_left 0 (r + 1))
  exact ⟨z, by rw [hz]; exact lt_max_of_lt_right (lt_add_one r), hi z, hinv z⟩

/-- Conditioning a field law on a positive-probability event. -/
def conditioned (P : State) (A : Set Field) (h : P.toMeasure A ≠ 0) : State :=
  ⟨ProbabilityTheory.cond P.toMeasure A, ProbabilityTheory.cond_isProbabilityMeasure h⟩

theorem conditioned_measure (h : P.toMeasure A ≠ 0) :
    (conditioned P A h).toMeasure = (P.toMeasure A)⁻¹ • P.toMeasure.restrict A := rfl

theorem conditioned_ac (h : P.toMeasure A ≠ 0) :
    (conditioned P A h).toMeasure ≪ P.toMeasure :=
  ProbabilityTheory.cond_absolutelyContinuous

theorem conditioned_self (h : P.toMeasure A ≠ 0) :
    (conditioned P A h).toMeasure A = 1 :=
  ProbabilityTheory.cond_apply_self h (measure_ne_top _ _)

/-- Restrict the original law on distributions before pushing it forward.
This avoids any measurability assumption on the image of the Sobolev subspace. -/
theorem fieldLaw_conditioned (hP : FieldLaw P) (hA : MeasurableSet A)
    (h : P.toMeasure A ≠ 0) : FieldLaw (conditioned P A h) := by
  obtain ⟨ν, rfl⟩ := hP
  let i : SobolevField → Field := Subtype.val
  have hi : Measurable i := measurable_subtypeVal
  have hp : ν.toMeasure (i ⁻¹' A) ≠ 0 := by
    rw [← Measure.map_apply hi hA]
    exact h
  refine ⟨⟨ProbabilityTheory.cond ν.toMeasure (i ⁻¹' A),
    ProbabilityTheory.cond_isProbabilityMeasure hp⟩, ?_⟩
  apply Subtype.ext
  change ((ν.toMeasure (i ⁻¹' A))⁻¹ • ν.toMeasure.restrict (i ⁻¹' A)).map i =
    ((ν.toMeasure.map i) A)⁻¹ • (ν.toMeasure.map i).restrict A
  rw [Measure.map_smul _ hi.aemeasurable, Measure.restrict_map hi hA, Measure.map_apply hi hA]

/-- Every original enclosing chart and reference law still work after conditioning. -/
theorem locallyNormal_conditioned (hP : LocallyNormal p P) (hA : MeasurableSet A)
    (h : P.toMeasure A ≠ 0) : LocallyNormal p (conditioned P A h) := by
  refine ⟨fieldLaw_conditioned hP.1 hA h, ?_⟩
  intro W ho hb
  obtain ⟨s, T, hs, hT, hac⟩ := hP.2 W ho hb
  exact ⟨s, T, hs, hT, ((conditioned_ac h).map (measurable_observe W)).trans hac⟩

/-- The invariant event need only be fixed modulo null sets for each translation. -/
theorem invariant_conditioned (hi : Invariant P) (hA : MeasurableSet A)
    (hinv : ∀ z, translateField z ⁻¹' A =ᵐ[P.toMeasure] A)
    (h : P.toMeasure A ≠ 0) : Invariant (conditioned P A h) := by
  intro z
  apply Subtype.ext
  have hz : P.toMeasure.map (translateField z) = P.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hi z]
  change (conditioned P A h).toMeasure.map (translateField z) = (conditioned P A h).toMeasure
  rw [conditioned_measure, Measure.map_smul _ (measurable_translateField z).aemeasurable,
    ← Measure.restrict_congr_set (hinv z), ← Measure.restrict_map (measurable_translateField z) hA,
    hz, Measure.restrict_congr_set (hinv z)]

theorem integrable_conditioned {f : Field → ℝ} (hf : Integrable f P.toMeasure)
    (h : P.toMeasure A ≠ 0) : Integrable f (conditioned P A h).toMeasure :=
  hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr h)

/-- Conditioning on an event with a version in the conditioning sigma field
preserves conditional expectations. Use the old conditional expectation itself
as the strongly measurable version under the new law. -/
theorem condExp_conditioned {U : Set Space} {B : Set Field}
    (hB : MeasurableSet[regionSigma U] B) (he : A =ᵐ[P.toMeasure] B)
    (h : P.toMeasure A ≠ 0) {f : Field → ℝ} (hf : Integrable f P.toMeasure) :
    P.toMeasure[f | regionSigma U] =ᵐ[(conditioned P A h).toMeasure]
      (conditioned P A h).toMeasure[f | regionSigma U] := by
  have hm := regionSigma_le U
  have hg : Integrable (P.toMeasure[f | regionSigma U]) (conditioned P A h).toMeasure :=
    integrable_conditioned integrable_condExp h
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_conditioned hf h)
    (fun _ _ _ => hg.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro S hS _
  rw [conditioned_measure, Measure.restrict_smul, Measure.restrict_congr_set he,
    Measure.restrict_restrict (hm _ hS), integral_smul_measure, integral_smul_measure,
    setIntegral_condExp hm hf (hS.inter hB)]

/-- A single domain only needs its own exterior-measurable version. -/
theorem conditionalLaw_conditioned {D U : Set Space} {γ : TraceMap} {k : InteriorKernel D}
    (hP : conditionalLaw P D U γ k) {B : Set Field} (hB : MeasurableSet[regionSigma U] B)
    (he : A =ᵐ[P.toMeasure] B) (h : P.toMeasure A ≠ 0) :
    conditionalLaw (conditioned P A h) D U γ k := by
  intro S hS
  exact ((conditioned_ac h).ae_eq (hP S hS)).trans
    (condExp_conditioned hB he h
      ((integrable_const _).indicator (measurable_observe D hS)))

/-- The DLR equations persist under conditioning on the completed exterior
of each bounded domain. No extra hypotheses on the specification are needed. -/
theorem dlr_conditioned (hP : DLR p K P) (hA : MeasurableSet A)
    (he : ∀ D : Domain, ∃ B : Set Field, MeasurableSet[regionSigma (exterior D.val)] B ∧
      A =ᵐ[P.toMeasure] B)
    (h : P.toMeasure A ≠ 0) : DLR p K (conditioned P A h) := by
  refine ⟨locallyNormal_conditioned hP.1 hA h, ?_⟩
  intro D
  obtain ⟨B, hB, hAB⟩ := he D
  exact conditionalLaw_conditioned (hP.2 D) hB hAB h

/-- The two normalized restrictions give the original law with its actual
event probability as mixing coefficient. -/
theorem conditioned_mix (hA : MeasurableSet A)
    (ha : P.toMeasure A ≠ 0) (hc : P.toMeasure Aᶜ ≠ 0) :
    P.toMeasure.real A ∈ Ioo (0 : ℝ) 1 ∧
    Mix (conditioned P A ha) (conditioned P Aᶜ hc) P (P.toMeasure.real A) := by
  constructor
  · have hpos : 0 < P.toMeasure.real Aᶜ := ENNReal.toReal_pos hc (measure_ne_top _ _)
    rw [probReal_compl_eq_one_sub hA] at hpos
    exact ⟨ENNReal.toReal_pos ha (measure_ne_top _ _), sub_pos.mp hpos⟩
  · unfold Mix
    rw [← probReal_compl_eq_one_sub hA, ofReal_measureReal (measure_ne_top _ _),
      ofReal_measureReal (measure_ne_top _ _)]
    apply Measure.ext
    intro S _
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm (P.toMeasure A), mul_comm (P.toMeasure Aᶜ)]
    exact (ProbabilityTheory.cond_add_cond_compl_eq (t := S) hA P.toMeasure).symm

private theorem zero_one_of_extreme_in {F : State → Prop} (hA : MeasurableSet A)
    (hext : ∀ Q R, F Q → F R → ∀ t ∈ Ioo (0 : ℝ) 1, Mix Q R P t → Q = P ∧ R = P)
    (hq : ∀ ha, F (conditioned P A ha)) (hr : ∀ hc, F (conditioned P Aᶜ hc)) :
    P.toMeasure A = 0 ∨ P.toMeasure A = 1 := by
  by_cases ha : P.toMeasure A = 0
  · exact Or.inl ha
  right
  by_contra h
  have hc := mt (prob_compl_eq_zero_iff hA).mp h
  obtain ⟨ht, hm⟩ := conditioned_mix hA ha hc
  have heq := (hext _ _ (hq ha) (hr hc) _ ht hm).1
  have hself := conditioned_self ha
  rw [heq] at hself
  exact h hself

/-- Extremality among all DLR laws forces triviality of the intersection
of the completed exterior sigma fields, without any translation hypothesis. -/
theorem extreme_tail_zero_one (hP : Extreme p K P) (hA : MeasurableSet A)
    (he : ∀ D : Domain, ∃ B : Set Field, MeasurableSet[regionSigma (exterior D.val)] B ∧
      A =ᵐ[P.toMeasure] B) :
    P.toMeasure A = 0 ∨ P.toMeasure A = 1 := by
  refine zero_one_of_extreme_in hA hP.2 (dlr_conditioned hP.1 hA he)
    (dlr_conditioned hP.1 hA.compl ?_)
  intro D
  obtain ⟨B, hB, hAB⟩ := he D
  exact ⟨Bᶜ, hB.compl, ae_eq_set_compl_compl.mpr hAB⟩

/-- Section 3. A translation-invariant extreme DLR law is ergodic. -/
theorem extreme_ergodic (hP : Extreme p K P) (hi : Invariant P) (hA : MeasurableSet A)
    (hinv : ∀ z, translateField z ⁻¹' A =ᵐ[P.toMeasure] A) :
    P.toMeasure A = 0 ∨ P.toMeasure A = 1 := by
  obtain ⟨B, hAB, hB⟩ := exists_tail_version hi hA hinv
  exact extreme_tail_zero_one hP hA fun D => ⟨B, hB D.val D.property.2, hAB⟩

/-- The precise convex set used in Section 3 consists of the invariant DLR laws.
Extremality only within this set also suffices. -/
theorem invariant_extreme_ergodic (hP : DLR p K P) (hi : Invariant P)
    (hext : ∀ Q R, DLR p K Q → Invariant Q → DLR p K R → Invariant R →
      ∀ t ∈ Ioo (0 : ℝ) 1, Mix Q R P t → Q = P ∧ R = P)
    (hA : MeasurableSet A) (hinv : ∀ z, translateField z ⁻¹' A =ᵐ[P.toMeasure] A) :
    P.toMeasure A = 0 ∨ P.toMeasure A = 1 := by
  obtain ⟨B, hAB, hB⟩ := exists_tail_version hi hA hinv
  refine zero_one_of_extreme_in (F := fun Q => DLR p K Q ∧ Invariant Q) hA
    (fun Q R hq hr => hext Q R hq.1 hq.2 hr.1 hr.2) ?_ ?_
  · intro ha
    exact ⟨dlr_conditioned hP hA (fun D => ⟨B, hB D.val D.property.2, hAB⟩) ha,
      invariant_conditioned hi hA hinv ha⟩
  · intro hc
    refine ⟨dlr_conditioned hP hA.compl (fun D =>
      ⟨Bᶜ, (hB D.val D.property.2).compl, ae_eq_set_compl_compl.mpr hAB⟩) hc,
      invariant_conditioned hi hA.compl ?_ hc⟩
    intro z
    rw [preimage_compl]
    exact ae_eq_set_compl_compl.mpr (hinv z)

/-- Iterates of a single shift are translations by its natural multiples. -/
theorem translateField_iterate (z : Space) (n : ℕ) :
    (translateField z)^[n] = translateField (n • z) := by
  induction n with
  | zero =>
    rw [zero_smul, Function.iterate_zero]
    funext X f
    change X f = X (translateTest 0 f)
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f x = f (x + -(0 : Space))
    simp
  | succ n ih =>
    rw [Function.iterate_succ, ih, succ_nsmul]
    funext X f
    change X (translateTest z (translateTest (n • z) f)) = X (translateTest (n • z + z) f)
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f (x + -z + -(n • z)) = f (x + -(n • z + z))
    rw [neg_add_rev, add_assoc]

/-- For an extreme DLR law, even a single nonzero measure-preserving
translation is ergodic in the sense of Mathlib, including null-measurable
events fixed almost surely. Its iterates already escape every bounded set. -/
theorem ergodic_translate (hP : Extreme p K P) {z : Space} (hz : z ≠ 0)
    (hi : P.map (translateField z) = P) : Ergodic (translateField z) P.toMeasure := by
  have hm : MeasurePreserving (translateField z) P.toMeasure P.toMeasure :=
    ⟨measurable_translateField z, by rw [← ProbabilityMeasure.toMeasure_map, hi]⟩
  apply Ergodic.of_preimage_eq hm
  intro S hS he
  have ha : translateField z ⁻¹' S =ᵐ[P.toMeasure] S := by rw [he]
  have hu : ∀ r : ℝ, ∃ w : Space, r < ‖w‖ ∧ P.map (translateField w) = P ∧
      translateField w ⁻¹' S =ᵐ[P.toMeasure] S := by
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt (r / ‖z‖)
    refine ⟨n • z, ?_, ?_, ?_⟩
    · rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul]
      exact (div_lt_iff₀ (norm_pos_iff.mpr hz)).mp hn
    · rw [← translateField_iterate]
      exact Subtype.ext (hm.iterate n).map_eq
    · rw [← translateField_iterate]
      exact hm.quasiMeasurePreserving.preimage_iterate_ae_eq n ha
  obtain ⟨B, hSB, hB⟩ := exists_tail_version_of_unbounded hS hu
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hS]
  exact extreme_tail_zero_one hP hS fun D => ⟨B, hB D.val D.property.2, hSB⟩

end Ordered.Witness
end
