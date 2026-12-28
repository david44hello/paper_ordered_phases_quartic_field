-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TransportSobolev
public import Ordered.Proofs.TransportConditional
public import Ordered.Proofs.Interior
public import QuarticField.Transfer

/-! Buffered chart comparison and one-sided readings. A transported
reference need not itself be a reference on the whole space. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology

namespace Ordered.Transport

/-- Local equivalence in Lemma 2.1. The charts on the two tori may have
different centers and side lengths. The observations on both sides of
each comparison are indexed by the tests of the target chart. -/
def ReferenceEquivalence (p : Parameters) : Prop :=
  ∀ (g : O) (h : E) (W : Set Space), IsOpen W → Bornology.IsBounded W →
    ∀ s t T S, Encloses (move g h ⁻¹' W) s → Reference p s T →
      Encloses W t → Reference p t S →
        marginal (T.map (act g h)) W ≪ marginal S W ∧
        marginal S W ≪ marginal (T.map (act g h)) W

variable {p : Parameters} {P T S : State} {s t : ℕ} {W : Set Space}

theorem ReferenceEquivalence.compare (hr : ReferenceEquivalence p)
    (ho : IsOpen W) (hb : Bornology.IsBounded W)
    (he : Encloses W s) (ht : Reference p s T)
    (he' : Encloses W t) (hs : Reference p t S) : marginal T W ≪ marginal S W := by
  let I : O := LinearIsometryEquiv.refl ℝ E
  have hi : (move I 0 : Space → Space) = id := by
    funext x
    simp [move_apply, I]
  have ha : act I 0 = id := by
    funext X f
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f (move I 0 x) = f x
    rw [hi]
    rfl
  have hc := (hr I 0 W ho hb s t T S (by rwa [hi, preimage_id]) ht he' hs).1
  rw [ha] at hc
  simpa only [marginal, ProbabilityMeasure.toMeasure_map, Measure.map_id] using hc

theorem ReferenceEquivalence.normal_ac (hr : ReferenceEquivalence p)
    (hp : LocallyNormal p P) (ho : IsOpen W) (hb : Bornology.IsBounded W)
    (he : Encloses W s) (ht : Reference p s T) : marginal P W ≪ marginal T W := by
  obtain ⟨t,S,he',hs,hp'⟩ := hp.2 W ho hb
  exact hp'.trans (hr.compare ho hb he' hs he ht)

theorem ReferenceEquivalence.normal_act (hr : ReferenceEquivalence p)
    (hp : LocallyNormal p P) (g : O) (h : E) : LocallyNormal p (P.map (act g h)) := by
  refine ⟨fieldLaw_act g h hp.1, ?_⟩
  intro U ho hb
  obtain ⟨s,T,he,ht,hac⟩ := hp.2 (move g h ⁻¹' U)
    (ho.preimage (move g h).continuous) (bounded_preimage g h hb)
  obtain ⟨t,S,he',hs,_⟩ := hp.2 U ho hb
  refine ⟨t,S,he',hs, Measure.AbsolutelyContinuous.trans ?_
    (hr g h U ho hb s t T S he ht he' hs).1⟩
  rw [marginal_act, marginal_act]
  exact hac.map (measurable_reindex g h U)

/-- The same one-sided approximations give a common reader on the open
interior itself, without extending it across the boundary. -/
theorem read_inside_pair {D : Set Space} {family : Set State} {γ : TraceMap}
    (hγ : SharpTrace D family γ) (hp : P ∈ family) (ht : T ∈ family) :
    ∃ F : Inside D → Trace, Measurable F ∧
      F ∘ observe D =ᵐ[P.toMeasure] γ ∧ F ∘ observe D =ᵐ[T.toMeasure] γ := by
  obtain ⟨f,_,hf⟩ := hγ.2.2
  have step (i : ℕ) : ∃ F : Inside D → ℝ, Measurable F ∧
      F ∘ observe D =ᵐ[P.toMeasure] (fun X => γ X i) ∧
      F ∘ observe D =ᵐ[T.toMeasure] (fun X => γ X i) := by
    obtain ⟨a,ha,hlim⟩ := hf i D (Or.inl rfl)
    exact common_read (Eventually.of_forall ha.1) (hlim P hp) (hlim T ht)
  choose F hm hP hT using step
  refine ⟨fun Y i => F i Y, Measurable.of_eval hm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hP] with X hx
    exact funext hx
  · filter_upwards [ae_all_iff.mpr hT] with X hx
    exact funext hx

/-- Transfer a selected reading, even if it was originally constructed
only under the enclosing reference. -/
theorem transfer_read {D : Set Space} {family : Set State} {γ : TraceMap}
    (hγ : SharpTrace D family γ) (hp : P ∈ family) (ht : T ∈ family)
    (hac : marginal P D ≪ marginal T D)
    {F : Inside D → Trace} (hf : Measurable F) (he : F ∘ observe D =ᵐ[T.toMeasure] γ) :
    F ∘ observe D =ᵐ[P.toMeasure] γ := by
  obtain ⟨G,hg,hP,hT⟩ := read_inside_pair hγ hp ht
  have ho : Measurable[regionSigma D] (observe D) := Measurable.of_comap_le le_rfl
  exact (transfer_eq hac (hf.comp ho) (hg.comp ho) (he.trans hT.symm)).trans hP

theorem trace_ac {D : Set Space} {family : Set State} {γ : TraceMap}
    (hγ : SharpTrace D family γ) (hp : P ∈ family) (ht : T ∈ family)
    (hac : marginal P D ≪ marginal T D) :
    P.toMeasure.map γ ≪ T.toMeasure.map γ := by
  obtain ⟨F,hf,hP,hT⟩ := read_inside_pair hγ hp ht
  rw [← Measure.map_congr hP, ← Measure.map_congr hT,
    ← Measure.map_map hf (measurable_observe _), ← Measure.map_map hf (measurable_observe _)]
  exact hac.map hf

/-- Two points in one open chart cannot differ by a nonzero period. -/
theorem periodic_exterior_of_chart {D : Set Space} {z : Space}
    (hz : closure D ⊆ Metric.ball z ((side s : ℝ) / 2)) :
    exterior D ∩ Metric.ball z ((side s : ℝ) / 2) ⊆ periodicExterior s D := by
  rintro x ⟨hx, hx'⟩ k hk
  let y : Space := fun i => x i + (side s : ℝ) * k i
  have hy : dist y z < (side s : ℝ) / 2 := hz hk
  have hd : dist y x < (side s : ℝ) := by
    have h := dist_triangle_right y x z
    have hh := Metric.mem_ball.mp hx'
    linarith
  have hzero : k = 0 := by
    funext i
    have hi : |(side s : ℝ) * k i| < (side s : ℝ) := by
      have hh := (dist_le_pi_dist y x i).trans_lt hd
      simpa [y, Real.dist_eq] using hh
    rw [abs_mul, Nat.abs_cast] at hi
    have hki : |(k i : ℝ)| < 1 := by
      exact lt_of_mul_lt_mul_left (by simpa using hi :
        (side s : ℝ) * |(k i : ℝ)| < (side s : ℝ) * 1) (by positivity)
    have hh : |k i| < 1 := by exact_mod_cast hki
    rw [abs_lt] at hh
    change k i = 0
    omega
  subst k
  simp at hk
  exact hx hk

/-- A shared window containing the whole surface, small enough in both
charts to compare readings and to use the periodic conditional law. -/
theorem common_window (g : O) (h : E) (D : Domain)
    (he : Encloses (source g h D).val s) (he' : Encloses D.val t) :
    ∃ W : Set Space, IsOpen W ∧ Bornology.IsBounded W ∧ closure D.val ⊆ W ∧
      Encloses (move g h ⁻¹' W) s ∧ Encloses W t ∧
      move g h ⁻¹' (exterior D.val ∩ W) ⊆ periodicExterior s (source g h D).val := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨w,hw⟩ := he'
  let U := Metric.ball z ((side s : ℝ) / 2)
  let V := Metric.ball w ((side t : ℝ) / 2)
  have hsub : closure D.val ⊆ (move g h).symm ⁻¹' U ∩ V := by
    refine subset_inter ?_ hw
    intro x hx
    apply hz
    change (move g h).symm x ∈ closure (move g h ⁻¹' D.val)
    rwa [← (move g h).preimage_closure, mem_preimage, Homeomorph.apply_symm_apply]
  obtain ⟨W,ho,hs,hc,hk⟩ := exists_open_between_and_isCompact_closure
    D.property.2.isCompact_closure
    ((Metric.isOpen_ball.preimage (move g h).symm.continuous).inter Metric.isOpen_ball) hsub
  have hi : closure (move g h ⁻¹' W) ⊆ U := by
    rw [← (move g h).preimage_closure]
    intro x hx
    simpa using (show (move g h).symm (move g h x) ∈ U from (hc hx).1)
  refine ⟨W, ho, hk.isBounded.subset subset_closure, hs, ⟨z,hi⟩,
    ⟨w,hc.trans inter_subset_right⟩, ?_⟩
  rw [preimage_inter, ← exterior_preimage]
  exact (inter_subset_inter_right _ (subset_closure.trans hi)).trans
    (periodic_exterior_of_chart hz)

end Ordered.Transport
end
