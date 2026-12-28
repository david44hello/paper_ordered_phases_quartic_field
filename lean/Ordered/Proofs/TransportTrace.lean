-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TransportReference
public import Ordered.Proofs.Interior

/-! Identify traces via one-sided recovery on reference charts. The trace
coordinates in the two domains can use different dense test families.
In particular there is no requirement that a rotation permute a fixed
countable dense family. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter

namespace Ordered.Transport

/-- Meaning of the transported trace code on a source/target pair of reference
laws T and S. Read the destination trace from its open interior under S,
and evaluate that reader on transported observations under T. This avoids
evaluating an arbitrary version of the global trace on a rotated torus. -/
def TraceAction (K : Specification) (g : O) (h : E) (D : Domain)
    (T S : State) (τ : Trace → Trace) : Prop :=
  Measurable τ ∧ ∃ F : Inside D.val → Trace, Measurable F ∧
    F ∘ observe D.val =ᵐ[S.toMeasure] K.trace D ∧
    (F ∘ observe D.val) ∘ act g h =ᵐ[T.toMeasure] τ ∘ K.trace (source g h D)

variable {p : Parameters} {K : Specification} {g : O} {h : E} {D : Domain}
  {T S P : State} {s t : ℕ} {τ σ : Trace → Trace} {family family' : Set State}

/-- Existence uses the reference conditional law only on the source.
The two readings agree under S, hence under the transported T on their
common window. The exterior reading there is periodic-exterior measurable.
The source conditional equation then gives a Borel function of its trace. -/
theorem exists_traceAction (hr : ReferenceEquivalence p)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    (hc : conditionalLaw T (source g h D).val (periodicExterior s (source g h D).val)
      (K.trace (source g h D)) (K.inside (source g h D)))
    (hγ : SharpTrace D.val family (K.trace D)) (hin : S ∈ family) :
    ∃ τ, TraceAction K g h D T S τ := by
  obtain ⟨W,ho,hb,hD,hW,hW',hper⟩ := common_window g h D he he'
  obtain ⟨F,hf,hF⟩ := factor_read (hγ.2.1 S hin).1
  obtain ⟨v,hv,hv'⟩ := read_exterior hγ hin ho (frontier_subset_closure.trans hD)
  have hfw : Measurable[regionSigma W] (F ∘ observe D.val) :=
    hf.comp (Measurable.of_comap_le (regionSigma_mono (subset_closure.trans hD)))
  have hvw : Measurable[regionSigma W] v :=
    hv.mono (regionSigma_mono inter_subset_right) le_rfl
  have heq := transfer_eq (hr g h W ho hb s t T S hW ht hW' hs).1 hfw hvw (hF.trans hv')
  have hev : Measurable[regionSigma (periodicExterior s (source g h D).val)]
      (v ∘ act g h) :=
    (hv.comp (measurable_act_region g h _)).mono (regionSigma_mono hper) le_rfl
  have heq' : (F ∘ reindex g h D.val) ∘ observe (source g h D).val =ᵐ[T.toMeasure]
      v ∘ act g h :=
    ae_eq_comp (μ := T.toMeasure) (measurable_act g h).aemeasurable heq
  obtain ⟨τ,hm,hτ⟩ := factor_through_trace hc (hf.comp (measurable_reindex g h D.val)) hev heq'
  exact ⟨τ,hm,F,hf,hF,hτ⟩

/-- The choice of reader and the choice of the Borel factor are immaterial
for almost every reference trace. -/
theorem TraceAction.unique (hτ : TraceAction K g h D T S τ)
    (hσ : TraceAction K g h D T S σ) (hr : ReferenceEquivalence p)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    (hm : Measurable (K.trace (source g h D))) :
    τ =ᵐ[T.toMeasure.map (K.trace (source g h D))] σ := by
  obtain ⟨mτ,F,hf,hF,hτ⟩ := hτ
  obtain ⟨mσ,G,hg,hG,hσ⟩ := hσ
  have ho : Measurable[regionSigma D.val] (observe D.val) := Measurable.of_comap_le le_rfl
  have ha := (hr g h D.val D.property.1.1 D.property.2 s t T S he ht he' hs).1
  have heq := transfer_eq ha (hf.comp ho) (hg.comp ho) (hF.trans hG.symm)
  apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun mτ mσ)).mpr
  exact hτ.symm.trans ((ae_eq_comp (μ := T.toMeasure)
    (measurable_act g h).aemeasurable heq).trans hσ)

/-- The trace law of the transported code is the transported local
reading. It is equivalent to the trace law on the target torus. -/
theorem TraceAction.equivalent (hτ : TraceAction K g h D T S τ)
    (hr : ReferenceEquivalence p)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    (hm : Measurable (K.trace (source g h D))) :
    let μ := (T.toMeasure.map (K.trace (source g h D))).map τ
    let ν := S.toMeasure.map (K.trace D)
    μ ≪ ν ∧ ν ≪ μ := by
  obtain ⟨mτ,F,hf,hF,hτ⟩ := hτ
  obtain ⟨ha,hb⟩ := hr g h D.val D.property.1.1 D.property.2 s t T S he ht he' hs
  dsimp only
  rw [Measure.map_map mτ hm, ← Measure.map_congr hτ, ← Measure.map_congr hF,
    ← Measure.map_map (hf.comp (measurable_observe _)) (measurable_act g h),
    ← Measure.map_map hf (measurable_observe _),
    ← Measure.map_map hf (measurable_observe _)]
  exact ⟨ha.map hf, hb.map hf⟩

/-- Identify the trace from the two interior comparisons. Each pair of
laws must recover its code by the same one-sided smears. -/
theorem TraceAction.on_marginals (hτ : TraceAction K g h D T S τ)
    (ha : marginal P (source g h D).val ≪ marginal T (source g h D).val)
    (hb : marginal (P.map (act g h)) D.val ≪ marginal S D.val)
    (hγ : SharpTrace (source g h D).val family (K.trace (source g h D)))
    (hγ' : SharpTrace D.val family' (K.trace D))
    (hin : T ∈ family) (hin' : S ∈ family') (hP : P ∈ family)
    (hP' : P.map (act g h) ∈ family') :
    K.trace D ∘ act g h =ᵐ[P.toMeasure] τ ∘ K.trace (source g h D) := by
  obtain ⟨mτ,F,hf,hF,hτ⟩ := hτ
  have htgt := transfer_read hγ' hP' hin' hb hf hF
  have hsrc : (F ∘ reindex g h D.val) ∘ observe (source g h D).val =ᵐ[P.toMeasure]
      τ ∘ K.trace (source g h D) := by
    obtain ⟨G,hg,hGP,hGT⟩ := read_inside_pair hγ hP hin
    have ho : Measurable[regionSigma (source g h D).val] (observe (source g h D).val) :=
      Measurable.of_comap_le le_rfl
    have heq := transfer_eq ha ((hf.comp (measurable_reindex g h D.val)).comp ho)
      (mτ.comp (hg.comp ho)) (hτ.trans (hGT.symm.fun_comp τ))
    exact heq.trans (hGP.fun_comp τ)
  exact (ae_eq_comp (μ := P.toMeasure) (measurable_act g h).aemeasurable htgt).symm.trans hsrc

theorem TraceAction.on_normal (hτ : TraceAction K g h D T S τ)
    (hr : ReferenceEquivalence p) (hp : LocallyNormal p P)
    (he : Encloses (source g h D).val s) (ht : Reference p s T)
    (he' : Encloses D.val t) (hs : Reference p t S)
    (hγ : SharpTrace (source g h D).val family (K.trace (source g h D)))
    (hγ' : SharpTrace D.val family' (K.trace D))
    (hin : T ∈ family) (hin' : S ∈ family') (hP : P ∈ family)
    (hP' : P.map (act g h) ∈ family') :
    K.trace D ∘ act g h =ᵐ[P.toMeasure] τ ∘ K.trace (source g h D) :=
  hτ.on_marginals
    (hr.normal_ac hp (source g h D).property.1.1 (source g h D).property.2 he ht)
    (hr.normal_ac (hr.normal_act hp g h) D.property.1.1 D.property.2 he' hs)
    hγ hγ' hin hin' hP hP'

end Ordered.Transport
end
