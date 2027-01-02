-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Ordering

/-!
# Translation invariant states (Theorem 3.1)

We work throughout with the compact convex set of translation invariant DLR
laws. Finite smear projections pass invariance to local weak limits. The
countable records of `Average` then realize this set in a locally convex space.
-/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology BoundedContinuousFunction

namespace Ordered.Invariant

open Average

variable {p : Parameters} {K : Specification} {lo hi P Q R : State}

/-- A bounded continuous function of a finite family of test smears is an
observable for local weak convergence, also when the tests are translated. -/
private theorem observable {ι : Type} [Fintype ι] (a : ι → Test) (f : (ι → ℝ) →ᵇ ℝ) :
    ContinuousObservable (fun X => f (fun i => X (a i))) := by
  refine ⟨f.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (a i)),
    ⟨‖f‖, fun X => ?_⟩, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  intro X Y hX hY h
  have ht : Tendsto (fun n i => X n (a i)) atTop (𝓝 (fun i => Y (a i))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_eval hX hY h (a i)
  exact (f.continuous.tendsto _).comp ht

/-- Work on finite projections before comparing measures on the full,
possibly uncountable, product of test coordinates. -/
theorem of_localWeak {S : ℕ → State} (hw : LocalWeak S P) (hiS : ∀ n, Invariant (S n)) :
    Invariant P := by
  intro z
  apply ProbabilityMeasure.toMeasure_injective
  refine IsProjectiveLimit.unique (α := fun _ : Test => ℝ)
    (P := fun I => P.toMeasure.map I.restrict) (fun I => ?_) (fun _ => rfl)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : Field → ℝ := fun X => f (I.restrict X)
  have hF : ContinuousObservable F := observable (fun i : ↥I => i.val) f
  have hT : ContinuousObservable (F ∘ translateField z) :=
    observable (fun i : ↥I => translateTest z i.val) f
  rw [integral_map I.measurable_restrict.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map I.measurable_restrict.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  change (∫ X, F X ∂(P.map (translateField z)).toMeasure) = ∫ X, F X ∂P.toMeasure
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_translateField z).aemeasurable hF.1.aestronglyMeasurable]
  refine tendsto_nhds_unique ((hw.2.2 _ hT).congr' (Eventually.of_forall fun n => ?_))
    (hw.2.2 _ hF)
  have he := integral_map (μ := (S n).toMeasure) (measurable_translateField z).aemeasurable
    hF.1.aestronglyMeasurable
  rw [← ProbabilityMeasure.toMeasure_map, hiS n z] at he
  exact he.symm

/-- Translation invariance is preserved by mixtures, including endpoint weights. -/
theorem of_mix {t : ℝ} (hm : Mix P Q R t) (hp : Invariant P) (hq : Invariant Q) :
    Invariant R := by
  intro z
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hm, Measure.map_add _ _ (measurable_translateField z),
    Measure.map_smul _ (measurable_translateField z).aemeasurable,
    Measure.map_smul _ (measurable_translateField z).aemeasurable,
    ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map, hp, hq]

/-- The convex set used in Section 3, before passing to profiles. -/
def laws (p : Parameters) (K : Specification) : Set State :=
  {P | DLR p K P ∧ Invariant P}

/-- Compactness is first obtained on the metrizable space of record laws.
No metrizability assumption on the space of all profiles is needed. -/
theorem isCompact_profiles (a : ℕ → ℕ → Test) (hc : GibbsCompact p K) :
    IsCompact (profile a '' laws p K) := by
  have hs : IsSeqCompact (recordLaw a '' laws p K) := by
    intro u hu
    choose S hS hEq using hu
    obtain ⟨P, hp, σ, hσ, hw⟩ := hc S (fun n => (hS n).1)
    have hip := of_localWeak hw (fun n => (hS (σ n)).2)
    refine ⟨recordLaw a P, ⟨P, ⟨hp, hip⟩, rfl⟩, σ, hσ, ?_⟩
    exact (tendsto_recordLaw a hw).congr fun n => hEq (σ n)
  rw [show profile a = moments ∘ recordLaw a from rfl, image_comp]
  exact hs.isCompact.image continuous_moments

theorem convex_profiles (a : ℕ → ℕ → Test) (hv : GibbsConvex p K) :
    Convex ℝ (profile a '' laws p K) := by
  rintro _ ⟨P, ⟨hp, ip⟩, rfl⟩ _ ⟨Q, ⟨hq, iq⟩, rfl⟩ t s ht hs hts
  have hs' : s = 1 - t := by linarith
  subst s
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht, sub_nonneg.mp hs⟩
  obtain ⟨R, hr, hm⟩ := hv P Q hp hq t ht'
  exact ⟨R, ⟨hr, of_mix hm ip iq⟩, profile_mix a ht' hm⟩

/-- For a recovering family of tests, profile extremality excludes every
nontrivial splitting into invariant DLR laws. Apply the invariant-event
conditioning argument to this restricted notion of extremality. -/
theorem ergodic_of_extreme_profile {a : ℕ → ℕ → Test} {d : Coordinates.Code → Field}
    (hd : Measurable d) (h : ∀ X : SobolevField, d (record a X.val) = X.val)
    (hp : P ∈ laws p K) (he : profile a P ∈ (profile a '' laws p K).extremePoints ℝ) :
    TranslationErgodic P := by
  suffices hsplit : ∀ Q R, DLR p K Q → Invariant Q → DLR p K R → Invariant R →
      ∀ t ∈ Ioo (0 : ℝ) 1, Mix Q R P t → Q = P ∧ R = P from
    fun _ => Witness.invariant_extreme_ergodic hp.1 hp.2 hsplit
  intro Q R hq iq hr ir t ht hm
  have hs : profile a P ∈ openSegment ℝ (profile a Q) (profile a R) :=
    ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, add_sub_cancel _ _,
      (profile_mix a ⟨ht.1.le, ht.2.le⟩ hm).symm⟩
  obtain ⟨eqQ, eqR⟩ := (mem_extremePoints.mp he).2
    _ ⟨Q, ⟨hq, iq⟩, rfl⟩ _ ⟨R, ⟨hr, ir⟩, rfl⟩ hs
  exact ⟨eq_of_profile_eq hd h hq.1.1 hp.1.1.1 eqQ,
    eq_of_profile_eq hd h hr.1.1 hp.1.1.1 eqR⟩

/-- Krein–Milman on the invariant DLR set. It suffices to identify its
translation ergodic laws. The coefficient of the greatest state is `t`. -/
theorem segment_of_ergodic (hc : GibbsCompact p K) (hv : GibbsConvex p K)
    (hend : Endpoints p K lo hi)
    (he : ∀ P, DLR p K P → Invariant P → TranslationErgodic P → P = lo ∨ P = hi) :
    Segment p K lo hi := by
  obtain ⟨a, d, hd, h⟩ := exists_tests
  have he' : (profile a '' laws p K).extremePoints ℝ ⊆ {profile a lo, profile a hi} := by
    intro x hx
    obtain ⟨Q, hq, rfl⟩ := (mem_extremePoints.mp hx).1
    rcases he Q hq.1 hq.2 (ergodic_of_extreme_profile hd h hq hx) with rfl | rfl <;> simp
  have hf : ({profile a lo, profile a hi} : Set Moments).Finite :=
    (finite_singleton _).insert _
  have hs : profile a '' laws p K ⊆ convexHull ℝ {profile a lo, profile a hi} := by
    rw [← closure_convexHull_extremePoints (isCompact_profiles a hc) (convex_profiles a hv)]
    exact closure_minimal (convexHull_mono he') (hf.isClosed_convexHull ℝ)
  rw [convexHull_pair, segment_eq_image] at hs
  intro P hp ip
  obtain ⟨t, ht, htP⟩ := hs ⟨P, ⟨hp, ip⟩, rfl⟩
  obtain ⟨R, hr, hm⟩ := hv hi lo hend.2.1 hend.1 t ht
  have hRP : profile a R = profile a P := by
    rw [profile_mix a ht hm, add_comm]
    exact htP
  exact ⟨t, ht, eq_of_profile_eq hd h hr.1.1 hp.1.1 hRP ▸ hm⟩

/-- The block comparison determines the square of the mean for every
ergodic invariant DLR law, whether or not it is extreme in the full DLR set. -/
theorem endpoints_of_ergodic (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p)
    {w : Blocks} (hm : PeriodicBound p K w) (hl : MeanLimit p K w)
    (hp : DLR p K P) (ip : Invariant P) (he : TranslationErgodic P) :
    P = lo ∨ P = hi := by
  obtain ⟨a, _, ha, hneg⟩ := pub.below hsub
  have hhi := (Orthants.extreme pub.endpoints).2
  obtain ⟨m, hmean, hlim⟩ := hl P hp ip he
  obtain ⟨b, hb, hlim'⟩ := hl hi hhi.1 pub.plusInvariant
    (fun _ => Witness.extreme_ergodic hhi pub.plusInvariant)
  have hba := hasMean_unique w hb ha
  subst b
  have heq := square_from_blocks (z := separated) w.pos w.mass ip pub.plusInvariant hmean ha
    hlim hlim' (equal_pairs hm hp hhi.1 ip pub.plusInvariant)
  exact (extremes_from_square pub.endpoints hp hmean ha hneg heq).symm

/-- The converse uses the common trace equations for mixtures and the
translation invariance of each endpoint. -/
theorem iff_mix_of_segment (pub : Goel p K lo hi) (hs : Segment p K lo hi) (P : State) :
    DLR p K P ∧ Invariant P ↔ ∃ t ∈ Icc (0 : ℝ) 1, Mix hi lo P t := by
  refine ⟨fun h => hs P h.1 h.2, ?_⟩
  rintro ⟨t, ht, hm⟩
  exact ⟨dlr_of_mix pub ht hm, of_mix hm pub.plusInvariant pub.minusInvariant⟩

/-- At and above the critical mass, the phase boundary identifies every
DLR state with the greatest one. This applies in particular to `lo`. -/
theorem eq_plus_of_critical_le (pub : Goel p K lo hi) (h : criticalMass p ≤ p.mass)
    (hp : DLR p K P) : P = hi :=
  (pub.phase.mpr h).unique hp pub.endpoints.2.1

theorem endpoints_eq_of_critical_le (pub : Goel p K lo hi) (h : criticalMass p ≤ p.mass) :
    hi = lo :=
  (eq_plus_of_critical_le pub h pub.endpoints.1).symm

/-- The uniqueness threshold is unchanged on restricting to translation
invariant laws, since both ordered endpoints are already invariant. -/
theorem unique_iff (pub : Goel p K lo hi) :
    (∃! P, DLR p K P ∧ Invariant P) ↔ criticalMass p ≤ p.mass := by
  constructor
  · intro hu
    exact le_of_not_gt fun hsub => distinct pub hsub
      (hu.unique ⟨pub.endpoints.2.1, pub.plusInvariant⟩ ⟨pub.endpoints.1, pub.minusInvariant⟩)
  · intro h
    exact ⟨hi, ⟨pub.endpoints.2.1, pub.plusInvariant⟩, fun _ hp =>
      eq_plus_of_critical_le pub h hp.1⟩

theorem segment_of_critical_le (pub : Goel p K lo hi) (h : criticalMass p ≤ p.mass) :
    Segment p K lo hi := by
  intro P hp _
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [eq_plus_of_critical_le pub h hp]
  simp [Mix]

theorem iff_mix_of_critical_le (pub : Goel p K lo hi) (h : criticalMass p ≤ p.mass) (P : State) :
    DLR p K P ∧ Invariant P ↔ ∃ t ∈ Icc (0 : ℝ) 1, Mix hi lo P t :=
  iff_mix_of_segment pub (segment_of_critical_le pub h) P

/-- It suffices to supply the two block estimates below the critical mass. -/
theorem segment_of_subcritical_estimates (pub : Goel p K lo hi)
    (below : p.mass < criticalMass p → ∃ w : Blocks, PeriodicBound p K w ∧ MeanLimit p K w) :
    Segment p K lo hi := by
  rcases lt_or_ge p.mass (criticalMass p) with hsub | h
  · obtain ⟨w, hm, hl⟩ := below hsub
    have hv := convex_of_trace pub.common ⟨hi, (pub.box hi).mpr pub.endpoints.2.1⟩ pub.comparison
    exact segment_of_ergodic pub.compact hv pub.endpoints
      (fun _ => endpoints_of_ergodic pub hsub hm hl)
  · exact segment_of_critical_le pub h

/-- Section 3 with the periodic estimate and mean limit for the same blocks. -/
theorem segment (pub : Goel p K lo hi) {w : Blocks}
    (hm : PeriodicBound p K w) (hl : MeanLimit p K w) : Segment p K lo hi :=
  segment_of_subcritical_estimates pub fun _ => ⟨w, hm, hl⟩

/-- The two directions of Theorem 3.1 at a fixed mass. -/
theorem iff_mix (pub : Goel p K lo hi) {w : Blocks}
    (hm : PeriodicBound p K w) (hl : MeanLimit p K w) (P : State) :
    DLR p K P ∧ Invariant P ↔ ∃ t ∈ Icc (0 : ℝ) 1, Mix hi lo P t :=
  iff_mix_of_segment pub (segment pub hm hl) P

/-- Theorem 3.1 for arbitrary mass. Only the subcritical branch needs
block estimates. In the other branch the two endpoints coincide. -/
theorem theorem_3_1 (pub : Goel p K lo hi)
    (below : p.mass < criticalMass p → ∃ w : Blocks, PeriodicBound p K w ∧ MeanLimit p K w) :
    (∀ P, DLR p K P ∧ Invariant P ↔ ∃ t ∈ Icc (0 : ℝ) 1, Mix hi lo P t) ∧
    (criticalMass p ≤ p.mass → hi = lo) :=
  ⟨iff_mix_of_segment pub (segment_of_subcritical_estimates pub below),
    endpoints_eq_of_critical_le pub⟩

end Ordered.Invariant
end
