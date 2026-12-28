-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ComparisonCut

/-! Section 25. Finite-ball comparison with a reference torus.
The exceptional set of traces can depend on the inner event. Absolute continuity
transfers each bound before integration under the finite-ball law.

`finite_ball` takes the joint bound for the continuum torus. The variants
`comparison_at_cut` and `comparison_of_cut` obtain that bound using the
two explicitly stated lattice inputs `CutCost` and `FixedDistance`. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped ENNReal symmDiff
namespace Ordered.Comparison

variable {p : Parameters} {K : Specification} {P T : State}
  {D : Domain} {γ : TraceMap} {s₀ s : ℕ} {H R c : ℝ}

/-- The part of the common specification used at a single lower cutoff.
The cutoff works simultaneously for every bounded domain and every interior law. -/
structure TorusData (p : Parameters) (K : Specification) (s₀ : ℕ) : Prop where
  refs : ∀ t ≥ s₀, (∃ j : ℕ, side t = 2 ^ j) → ∃ T, Reference p t T
  sharp : ∀ D : Domain, SharpTrace D.val (referenceFamily p D s₀) (K.trace D)
  cond : ∀ (D : Domain) t, s₀ ≤ t → Encloses D.val t → ∀ T, Reference p t T →
    ReadFrom T (periodicExterior t D.val) (K.trace D) ∧
    conditionalLaw T D.val (periodicExterior t D.val) (K.trace D) (K.inside D)

theorem torusData (hc : CommonTraceLaws p K) : ∃ s₀, TorusData p K s₀ := by
  obtain ⟨s₀, hT, hK⟩ := hc
  refine ⟨s₀, fun t ht hj => (hT t ht hj).exists, ?_, fun D => (hK D).2.1⟩
  intro D
  obtain ⟨hm, hr, f, hf, ha⟩ := (hK D).1
  refine ⟨hm, fun Q hQ => hr Q (Or.inl (Or.inl hQ)), f, hf, ?_⟩
  intro i U hU
  obtain ⟨g,hg,he⟩ := ha i U hU
  exact ⟨g,hg,fun Q hQ => he Q (Or.inl (Or.inl hQ))⟩

/-- The torus supplied by the common chart reader may be much larger than
the one being compared. Only the former has to enclose the auxiliary chart. -/
theorem trace_ac (data : TorusData p K s₀)
    (hd : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    (hn : NormalInside p P H) (hD : closure D.val ⊆ B H)
    (hγ : ChartTrace p K D H P γ)
    (hs : s₀ ≤ s) (he : Encloses D.val s) (hT : Reference p s T) :
    P.toMeasure.map γ ≪ T.toMeasure.map (K.trace D) := by
  obtain ⟨W, ho, hDW, hW, hcomp⟩ := exists_open_between_and_isCompact_closure
    D.property.2.isCompact_closure (isOpen_ball 0 H) hD
  have hb := hcomp.isBounded.subset subset_closure
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hγ.2 W ho (frontier_subset_closure.trans hDW) hW)
  obtain ⟨t, ht, hj, heW⟩ := encloses_large hb (max m s₀)
  have ht₀ := (le_max_right m s₀).trans ht
  obtain ⟨S, hS⟩ := data.refs t ht₀ hj
  have het : Encloses D.val t := by
    obtain ⟨z, hz⟩ := heW
    exact ⟨z, hDW.trans (subset_closure.trans hz)⟩
  obtain ⟨f, hf, hp, hq⟩ := hm t ((le_max_left m s₀).trans ht) het S hS
  have hw := (hd.normal_iff hex ho hb heW hS).mp (hn W ho hb hW)
  refine Measure.AbsolutelyContinuous.trans ?_
    (hd.trace_ac hex het he hS hT (data.sharp D) ⟨t, ht₀, het, hS⟩ ⟨s, hs, he, hT⟩)
  rw [← Measure.map_congr hp, ← Measure.map_congr hq, ← Measure.map_map hf (measurable_observe W),
    ← Measure.map_map hf (measurable_observe W)]
  exact hw.map hf

section Events

variable {U V W : Set Space} {δ : TraceMap} {C : ℝ}

/-- The joint torus law is dominated by a multiple of the independent product. -/
def JointBound (T : State) (U W : Set Space) (C : ℝ) : Prop :=
  T.toMeasure.map (fun X => (observe U X, observe W X)) ≤
    ENNReal.ofReal C • (marginal T U).prod (marginal T W)

/-- Only rectangular events are needed. Both fields are observed under T. -/
def Rectangles (T : State) (U W : Set Space) (C : ℝ) : Prop :=
  ∀ A : Set Field, MeasurableSet[regionSigma U] A →
    ∀ F : Set Field, MeasurableSet[regionSigma W] F →
      T.toMeasure.real (F ∩ A) ≤ T.toMeasure.real F * (C * T.toMeasure.real A)

theorem JointBound.rectangles (hj : JointBound T U W C) (hc : 0 ≤ C) :
    Rectangles T U W C := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨F, hF, rfl⟩
  have hm := (measurable_observe U).prodMk (measurable_observe W)
  have h := hj (A ×ˢ F)
  have : IsFiniteMeasure (marginal T W) := Measure.isFiniteMeasure_map _ _
  rw [Measure.map_apply hm (hA.prod hF), smul_apply, smul_eq_mul,
    Measure.prod_prod] at h
  unfold marginal at h
  rw [Measure.map_apply (measurable_observe U) hA,
      Measure.map_apply (measurable_observe W) hF] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr
  rw [inter_comm]
  exact hr.trans_eq (by simp only [measureReal_def]; ring)

private theorem rectangle_semiring {α β : Type} [MeasurableSpace α] [MeasurableSpace β] :
    IsSetSemiring (image2 (· ×ˢ ·) {A : Set α | MeasurableSet A}
      {D : Set β | MeasurableSet D}) := by
  classical
  constructor
  · exact ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, by simp⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, MeasurableSet.inter ha hc, _, MeasurableSet.inter hb hd, prod_inter_prod.symm⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    refine ⟨{(a \ c) ×ˢ b, (a ∩ c) ×ˢ (b \ d)}, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨_, MeasurableSet.diff ha hc, _, hb, rfl⟩,
        ⟨_, MeasurableSet.inter ha hc, _, MeasurableSet.diff hb hd, rfl⟩⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      apply (pairwiseDisjoint_singleton _ id).insert
      rintro t (rfl : t = _) _
      exact disjoint_left.mpr fun _ hx hy => hx.1.2 hy.1.2
    · rw [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton]
      ext x
      simp only [mem_prod, Set.mem_sdiff, mem_inter_iff, mem_union]
      tauto

/-- Extend domination to the product sigma field by approximation in μ + ν.
Both marginal spaces may have uncountably many coordinates. -/
theorem le_of_rectangles {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure (α × β)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : Set α, MeasurableSet a → ∀ b : Set β, MeasurableSet b →
      μ (a ×ˢ b) ≤ ν (a ×ˢ b)) : μ ≤ ν := by
  let C := image2 (· ×ˢ ·) {a : Set α | MeasurableSet a} {b : Set β | MeasurableSet b}
  have hc : IsSetSemiring C := rectangle_semiring
  have hall : univ ∈ C :=
    ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩
  have hs : ∀ t ∈ C, MeasurableSet t ∧ μ t ≤ ν t := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨MeasurableSet.prod ha hb, h a ha b hb⟩
  refine Measure.le_iff.mpr fun A ha => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨D, hd, hdε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (μ := μ + ν) hc ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr hall, by simp⟩
    generateFrom_prod.symm ha (show (0 : ℝ≥0∞) < ε by positivity)
  obtain ⟨F, hF⟩ := hc.mem_supClosure_iff.mp hd
  have hD : μ D ≤ ν D := by
    have he : (⋃ t ∈ F.parts, id t) = D := (Finset.sup_eq_iSup _ _).symm.trans F.sup_parts
    have hm : ∀ t ∈ F.parts, MeasurableSet (id t) := fun t ht => (hs t (hF ht)).1
    rw [← he, measure_biUnion_finset F.disjoint hm, measure_biUnion_finset F.disjoint hm]
    exact Finset.sum_le_sum fun t ht => (hs t (hF ht)).2
  rw [add_apply] at hdε
  have h₁ : A ⊆ D ∪ (D ∆ A) := fun x hx => by
    by_cases hd : x ∈ D
    · exact Or.inl hd
    · exact Or.inr (Or.inr ⟨hx, hd⟩)
  have h₂ : D ⊆ A ∪ (D ∆ A) := fun x hx => by
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (Or.inl ⟨hx, ha⟩)
  calc
    μ A ≤ μ D + μ (D ∆ A) := (measure_mono h₁).trans (measure_union_le _ _)
    _ ≤ ν A + ν (D ∆ A) + μ (D ∆ A) :=
      add_le_add_left (hD.trans ((measure_mono h₂).trans (measure_union_le _ _))) _
    _ ≤ ν A + ε := by
      rw [add_assoc, add_comm (ν (D ∆ A))]
      exact add_le_add le_rfl hdε.le

theorem Rectangles.jointBound (hr : Rectangles T U W C) (hc : 0 ≤ C) :
    JointBound T U W C := by
  have : IsFiniteMeasure (marginal T U) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (marginal T W) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ENNReal.ofReal C • (marginal T U).prod (marginal T W)) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by finiteness) (by finiteness)⟩
  refine le_of_rectangles fun A ha F hf => ?_
  have h := hr _ ⟨A, ha, rfl⟩ _ ⟨F, hf, rfl⟩
  rw [inter_comm] at h
  rw [Measure.map_apply ((measurable_observe U).prodMk (measurable_observe W)) (ha.prod hf),
    smul_apply, smul_eq_mul, Measure.prod_prod]
  unfold marginal
  rw [Measure.map_apply (measurable_observe U) ha, Measure.map_apply (measurable_observe W) hf,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact h.trans_eq (by simp only [measureReal_def]; ring)

theorem joint_of_mesh (hT : Reference p s T) (hc : 0 ≤ C) (hm : MeshBound p s U W C) :
    JointBound T U W C :=
  Rectangles.jointBound (fun _ ha _ hd => (hm.limit hT).events ha hd) hc

theorem JointBound.mono {C' : ℝ} (h : JointBound T U W C) (hc : C ≤ C') :
    JointBound T U W C' := by
  intro A
  exact (h A).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

/-- A version of the trace read from the collar suffices for the joint estimate.
There is no inclusion assumption between the collar and the periodic exterior. -/
theorem Rectangles.trace_event (hj : Rectangles T U W C) (hr : ReadFrom T W δ)
    {A : Set Field} (ha : MeasurableSet[regionSigma U] A) (S : Set Trace)
    (hS : MeasurableSet S) :
    T.toMeasure.real ((δ ⁻¹' S) ∩ A) ≤
      T.toMeasure.real (δ ⁻¹' S) * (C * T.toMeasure.real A) := by
  obtain ⟨v, hv, he⟩ := hr
  rw [measureReal_congr ((he.preimage S).inter (.refl _ _)),
    measureReal_congr (he.preimage S)]
  exact hj A ha _ (hv hS)

/-- Disintegrate one event. The exterior version of the trace allows the
conditional equation to be tested on the preimage of any measurable trace set. -/
theorem kernel_event_ae {D : Set Space} {k : InteriorKernel D}
    (hδ : Measurable δ) (hr : ReadFrom T V δ)
    (ht : conditionalLaw T D V δ k)
    {A : Set (Inside D)} (hA : MeasurableSet A) {b : ℝ}
    (hb : ∀ S : Set Trace, MeasurableSet S →
      T.toMeasure.real ((δ ⁻¹' S) ∩ (observe D ⁻¹' A)) ≤ T.toMeasure.real (δ ⁻¹' S) * b) :
    ∀ᵐ z ∂T.toMeasure.map δ, (k z).real A ≤ b := by
  let f : Trace → ℝ := fun z => (k z).real A
  have hm : Measurable f := (k.measurable_coe hA).ennreal_toReal
  have hi : Integrable f (T.toMeasure.map δ) :=
    (integrable_map_measure hm.aestronglyMeasurable hδ.aemeasurable).mpr
      (integrable_condExp.congr (ht A hA).symm)
  refine ae_le_of_forall_setIntegral_le hi (integrable_const b) ?_
  intro S hS _
  obtain ⟨v, hv, he⟩ := hr
  have hobs := measurable_observe D hA
  have hi' := (integrable_const (μ := T.toMeasure) (1 : ℝ)).indicator hobs
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.map_apply hδ hS,
    setIntegral_map hS hm.aestronglyMeasurable hδ.aemeasurable,
    Measure.restrict_congr_set (he.preimage S),
    integral_congr_ae (ae_restrict_of_ae (ht A hA)),
    setIntegral_condExp (regionSigma_le V) hi' (hv hS),
    Measure.restrict_congr_set (he.preimage S).symm,
    setIntegral_indicator hobs, setIntegral_const, smul_eq_mul, mul_one]
  exact hb S hS

/-- Transfer the single exceptional set to P, then average its conditional law.
The trace representative for P need only be almost everywhere measurable. -/
theorem average_kernel_event {D : Set Space} {k : InteriorKernel D}
    (hr : ReadFrom P V γ) (hp : conditionalLaw P D V γ k)
    (hac : P.toMeasure.map γ ≪ T.toMeasure.map δ)
    {A : Set (Inside D)} (hA : MeasurableSet A) {b : ℝ}
    (hb : ∀ᵐ z ∂T.toMeasure.map δ, (k z).real A ≤ b) :
    P.toMeasure.real (observe D ⁻¹' A) ≤ b := by
  obtain ⟨v, hv, he⟩ := hr
  have hm : AEMeasurable γ P.toMeasure := ⟨v, hv.mono (regionSigma_le V) le_rfl, he⟩
  have hle : ∀ᵐ X ∂P.toMeasure, (k (γ X)).real A ≤ b :=
    ae_of_ae_map hm (hac.ae_le hb)
  have hi := integrable_condExp.congr (hp A hA).symm
  calc
    _ = ∫ X, (k (γ X)).real A ∂P.toMeasure := by
      rw [integral_congr_ae (hp A hA), integral_condExp (regionSigma_le V)]
      exact (integral_indicator_one (measurable_observe D hA)).symm
    _ ≤ ∫ _ : Field, b ∂P.toMeasure := integral_mono_ae hi (integrable_const _) hle
    _ = b := by simp

/-- The sigma fields of observables may have uncountably many generators.
We fix the event in U before applying either conditional equation. -/
theorem marginal_le {D V' : Set Space} {k : InteriorKernel D}
    (hu : U ⊆ D) (hc : 0 ≤ C) (hj : Rectangles T U W C)
    (hδ : Measurable δ) (hw : ReadFrom T W δ)
    (hr : ReadFrom T V δ) (ht : conditionalLaw T D V δ k)
    (hpγ : ReadFrom P V' γ) (hp : conditionalLaw P D V' γ k)
    (hac : P.toMeasure.map γ ≪ T.toMeasure.map δ) :
    marginal P U ≤ ENNReal.ofReal C • marginal T U := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have ha : MeasurableSet[regionSigma U] (observe U ⁻¹' A) := ⟨A, hA, rfl⟩
  obtain ⟨A', ha', hpre⟩ := regionSigma_mono hu _ ha
  have hinner : MeasurableSet[regionSigma U] (observe D ⁻¹' A') := hpre.symm ▸ ha
  have hb := kernel_event_ae hδ hr ht ha' (hj.trace_event hw hinner)
  have h := average_kernel_event hpγ hp hac ha' hb
  rw [hpre] at h
  unfold marginal
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_observe U) hA,
    Measure.map_apply (measurable_observe U) hA,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact h

end Events

theorem read_collar (data : TorusData p K s₀) (hr : 0 < R) (hD : D.val = B (7*R))
    (ht : T ∈ referenceFamily p D s₀) : ReadFrom T (collar R) (K.trace D) := by
  rw [collar_eq hr, ← hD]
  refine read_exterior (data.sharp D) ht (isOpen_ball 0 _) ?_
  rw [hD]
  intro x hx
  rw [mem_B, frontier_B_norm (by positivity) hx]
  linarith

/-- Finite-ball comparison at the given domain. Only local normality and the
conditional equation in D enter on the P side. No extension of P is needed. -/
theorem finite_ball (data : TorusData p K s₀)
    (hd : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    (hp : Interior p K H P) (hr : 0 < R) (hH : 7*R < H) (hD : D.val = B (7*R))
    (hs : s₀ ≤ s) (he : Encloses D.val s) (hT : Reference p s T)
    (hj : JointBound T (B (5*R)) (collar R) (Real.exp (c * R^2))) :
    marginal P (B (5*R)) ≤ ENNReal.ofReal (Real.exp (c * R^2)) • marginal T (B (5*R)) := by
  have hcl : closure D.val ⊆ B H := by
    rw [hD]
    exact fun _ hx => mem_B.mpr (((mem_closure_B (by positivity)).mp hx).trans_lt hH)
  have hu : B (5*R) ⊆ D.val := by
    rw [hD]
    exact fun _ hx => mem_B.mpr ((mem_B.mp hx).trans (by linarith))
  obtain ⟨γ, hγ, hcond⟩ := hp.2 D ⟨0, 7*R, by positivity, hD⟩ hcl
  have hac := trace_ac data hd hex hp.1 hcl hγ hs he hT
  obtain ⟨hv, ht⟩ := data.cond D s hs he T hT
  have hc := (Real.exp_pos (c * R^2)).le
  exact marginal_le hu hc (hj.rectangles hc) (data.sharp D).1
    (read_collar data hr hD ⟨s, hs, he, hT⟩) hv ht hγ.1 hcond hac

/-- Section 25, first comparison. The lower cutoff in the torus index depends
only on the common laws. The radius need not be dyadic for this implication. -/
theorem comparison {lo hi : State} (g : Goel p K lo hi) :
    ∃ s₀ : ℕ, ∀ ⦃H R c : ℝ⦄ ⦃P T : State⦄ ⦃s : ℕ⦄, Interior p K H P →
      0 < R → 8*R ≤ H → s₀ ≤ s → 64*R ≤ (side s : ℝ) → Reference p s T →
      JointBound T (B (5*R)) (collar R) (Real.exp (c * R^2)) →
      marginal P (B (5*R)) ≤ ENNReal.ofReal (Real.exp (c * R^2)) • marginal T (B (5*R)) := by
  obtain ⟨s₀, data⟩ := torusData g.common
  refine ⟨s₀, ?_⟩
  intro H R c P T s hp hr hH hs hside hT hj
  have hex : ∃ Q, BoxLimit p Q := ⟨hi, (g.box hi).mpr g.endpoints.2.1⟩
  exact finite_ball (D := ⟨B (7*R), boundedDomain_B (by positivity)⟩)
    data g.comparison hex hp hr (by linarith) rfl hs (encloses_B hr hside) hT hj

/-- Reduction to a per-cube bound in the uncut lattice law. The estimate
on that law is the remaining analytic input. The geometric cost, passage to
the continuum, and extension from continuous tests to events are proved here. -/
theorem joint_of_cover {w b : ℝ} (hr : 1 ≤ R) (hw : 0 < w) (hw' : w ≤ 1/4)
    (hb : 0 ≤ b) (hs : 64*R ≤ (side s : ℝ)) (hT : Reference p s T)
    (hm : ∀ F : Finset E, CubeCover s R w F →
      MeshBound p s (B (5*R)) (collar R) (Real.exp (b * F.card))) :
    JointBound T (B (5*R)) (collar R) (Real.exp (b * coverCost w * R^2)) := by
  obtain ⟨F, hF, hcard⟩ := cube_cover hr hw hw' hs
  refine (joint_of_mesh hT (Real.exp_pos _).le (hm F hF)).mono ?_
  rw [Real.exp_le_exp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcard hb

/-- For each sufficiently large radius we can choose a single reference
before choosing H and P. The mesh input concerns the reference tori alone. -/
theorem comparison_of_mesh {lo hi : State} (g : Goel p K lo hi)
    {w b : ℝ} (hw : 0 < w) (hw' : w ≤ 1/4) (hb : 0 ≤ b)
    (hm : ∀ᶠ R : ℝ in atTop, ∀ s : ℕ, (∃ j : ℕ, side s = 2 ^ j) →
      64*R ≤ (side s : ℝ) → (side s : ℝ) ≤ 128*R →
      ∀ F : Finset E, CubeCover s R w F →
        MeshBound p s (B (5*R)) (collar R) (Real.exp (b * F.card))) :
    ∀ᶠ R : ℝ in atTop, ∃ (s : ℕ) (T : State), Reference p s T ∧
      64*R ≤ (side s : ℝ) ∧ (side s : ℝ) ≤ 128*R ∧
      ∀ (H : ℝ) (P : State), Interior p K H P → 8*R ≤ H →
        marginal P (B (5*R)) ≤
          ENNReal.ofReal (Real.exp (b * coverCost w * R^2)) • marginal T (B (5*R)) := by
  obtain ⟨s₀, data⟩ := torusData g.common
  have hex : ∃ Q, BoxLimit p Q := ⟨hi, (g.box hi).mpr g.endpoints.2.1⟩
  filter_upwards [hm, eventually_ge_atTop 1, eventually_ge_atTop (s₀ : ℝ)] with R hR hr hcut
  obtain ⟨s, hs, hj, hlo, hhi⟩ := dyadic_side hr hcut
  obtain ⟨T, hT⟩ := data.refs s hs hj
  have h := joint_of_cover hr hw hw' hb hlo hT (hR s hj hlo hhi)
  refine ⟨s, T, hT, hlo, hhi, ?_⟩
  intro H P hp hH
  have hr' := lt_of_lt_of_le zero_lt_one hr
  exact finite_ball (D := ⟨B (7*R), boundedDomain_B (by positivity)⟩)
    data g.comparison hex hp hr' (by linarith) rfl hs (encloses_B hr' hlo) hT h

/-- With the two lattice inputs, the result holds for every sufficiently
large radius and every reference torus of side at least 64R. -/
theorem comparison_at_cut {lo hi : State} (g : Goel p K lo hi)
    {w b : ℝ} (hw : 0 < w) (hw' : w ≤ 1/4) (hb : 0 ≤ b)
    (cost : CutCost p) (hd : FixedDistance p w b) :
    ∀ᶠ R : ℝ in atTop, ∀ ⦃s : ℕ⦄ ⦃T : State⦄, Reference p s T → 64*R ≤ (side s : ℝ) →
      ∀ ⦃H : ℝ⦄ ⦃P : State⦄, Interior p K H P → 8*R ≤ H →
        marginal P (B (5*R)) ≤
          ENNReal.ofReal (Real.exp (b * coverCost w * R^2)) • marginal T (B (5*R)) := by
  obtain ⟨s₀, h⟩ := comparison g
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (s₀ : ℝ)] with R hr hr'
  intro s T hT hs H P hp hH
  have hs' : s₀ ≤ s := by
    unfold side at hs
    push_cast at hs
    exact_mod_cast (show (s₀ : ℝ) ≤ s by linarith)
  exact h hp (zero_lt_one.trans_le hr) hH hs' hs hT
    (joint_of_cover hr hw hw' hb hs hT fun _ hF => mesh_of_cover cost hd hw hF)

/-- Section 25 with the cut cost and marginal comparison only. Choose the
power-of-two side and its reference law uniformly for every eligible H and P. -/
theorem comparison_of_cut {lo hi : State} (g : Goel p K lo hi)
    {w b : ℝ} (hw : 0 < w) (hw' : w ≤ 1/4) (hb : 0 ≤ b)
    (cost : CutCost p) (hd : FixedDistance p w b) :
    ∀ᶠ R : ℝ in atTop, ∃ (s : ℕ) (T : State), Reference p s T ∧
      64*R ≤ (side s : ℝ) ∧ (side s : ℝ) ≤ 128*R ∧
      ∀ (H : ℝ) (P : State), Interior p K H P → 8*R ≤ H →
        marginal P (B (5*R)) ≤
          ENNReal.ofReal (Real.exp (b * coverCost w * R^2)) • marginal T (B (5*R)) :=
  comparison_of_mesh g hw hw' hb
    (Eventually.of_forall fun _ _ _ _ _ _ hF => mesh_of_cover cost hd hw hF)

end Ordered.Comparison
end
