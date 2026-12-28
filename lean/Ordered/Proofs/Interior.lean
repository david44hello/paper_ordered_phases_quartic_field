-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Consistency
public import Ordered.Model
public import Ordered.Inputs.Published

/-! Restricting a whole-space state to an open ball does not require any
conditional equation at the outer boundary. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
namespace Ordered

theorem isOpen_ball (a : E) (r : ℝ) : IsOpen (ball a r) :=
  Metric.isOpen_ball.preimage coord.symm.continuous

/-- Read the trace on the part of the open exterior in W. -/
theorem read_exterior {P : State} {D W : Set Space} {family : Set State}
    {γ : TraceMap} (h : SharpTrace D family γ) (hp : P ∈ family)
    (ho : IsOpen W) (hs : frontier D ⊆ W) : ReadFrom P (exterior D ∩ W) γ := by
  obtain ⟨f, _, hf⟩ := h.2.2
  have step (i : ℕ) : ∃ F : Inside (exterior D ∩ W) → ℝ, Measurable F ∧
      F ∘ observe (exterior D ∩ W) =ᵐ[P.toMeasure] (fun X => γ X i) := by
    obtain ⟨g, hg, lim⟩ := hf i (exterior D) (Or.inr rfl)
    have support : ∀ᶠ n in atTop, g n ∈ regionTests (exterior D ∩ W) := by
      filter_upwards [hg.2.1 W ho (inter_subset_right.trans hs)] with n hn
      exact subset_inter (hg.1 n) hn
    obtain ⟨F, hm, he, _⟩ := common_read support (lim P hp) (lim P hp)
    exact ⟨F, hm, he⟩
  choose F hm he using step
  have obs : Measurable[regionSigma (exterior D ∩ W)] (observe (exterior D ∩ W)) :=
    Measurable.of_comap_le le_rfl
  have hm' : Measurable (fun Y : Inside (exterior D ∩ W) => fun i => F i Y) :=
    Measurable.of_eval hm
  refine ⟨fun X i => F i (observe (exterior D ∩ W) X), hm'.comp obs, ?_⟩
  filter_upwards [ae_all_iff.mpr he] with X hx
  exact funext fun i => (hx i).symm

theorem shrink_exterior {P : State} {D U V : Set Space} {γ : TraceMap}
    {k : InteriorKernel D} (hl : conditionalLaw P D V γ k)
    (hUV : U ⊆ V) (hr : ReadFrom P U γ) : conditionalLaw P D U γ k := by
  intro A hA
  let f : Field → ℝ := fun X => (k (γ X)).real A
  have he : AEStronglyMeasurable[regionSigma U] f P.toMeasure := by
    obtain ⟨z,hz,h⟩ := hr
    refine ⟨fun X => (k (z X)).real A,
      ((k.measurable_coe hA).ennreal_toReal.comp hz).stronglyMeasurable, ?_⟩
    filter_upwards [h] with X hx
    simp [f,hx]
  have hi : Integrable f P.toMeasure := integrable_condExp.congr (hl A hA).symm
  exact ((condExp_of_aestronglyMeasurable' (regionSigma_le U) he hi).symm.trans
    (condExp_congr_ae (hl A hA))).trans
      (condExp_condExp_of_le (regionSigma_mono hUV) (regionSigma_le V))

theorem whole_interior {p : Parameters} {K : Specification} {P : State}
    (hc : CommonTraceLaws p K) (hp : DLR p K P) (H : ℝ) : Interior p K H P := by
  refine ⟨fun W ho hb _ => hp.1.2 W ho hb, ?_⟩
  obtain ⟨s₀, _, hall⟩ := hc
  intro D _ hD
  have ht := (hall D).1
  have hm : P ∈ (referenceFamily p D s₀ ∪ {Q | BoxLimit p Q}) ∪
      {Q | LocallyNormal p Q} := Or.inr hp.1
  have hr := read_exterior ht hm (isOpen_ball 0 H) (frontier_subset_closure.trans hD)
  refine ⟨K.trace D, ⟨hr, ?_⟩, shrink_exterior (hp.2 D) inter_subset_left hr⟩
  intro W ho hs _
  filter_upwards [eventually_ge_atTop s₀] with s hss
  intro he T hT
  exact ht.read_pair hm (Or.inl (Or.inl ⟨s,hss,he,hT⟩)) ho hs

end Ordered
end
