-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Reading
public import Ordered.Proofs.Interior

/-! Independence of the constants from the choice of specification.
Two versions at fixed parameters have a common whole-space solution by
the box characterization. Compare their predictions there and transport
the identity to a finite ball by local absolute continuity. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
namespace Ordered

variable {p : Parameters} {K K' : Specification} {lo hi lo' hi' P : State} {H : ℝ}

theorem bounded_in_ball {W : Set Space} (hw : closure W ⊆ B H) :
    Bornology.IsBounded W := by
  have hm : H ≤ max H 1 := le_max_left _ _
  have hp : 0 < max H 1 := zero_lt_one.trans_le (le_max_right _ _)
  exact (Comparison.boundedDomain_B hp).2.subset ((subset_closure.trans hw).trans
    (preimage_mono (Metric.ball_subset_ball hm)))

/-- The open exterior and the upper bound on every chart are unchanged
when the selected trace coding and kernel versions are changed. -/
theorem Interior.change (h : Interior p K H P)
    (pub : Goel p K lo hi) (pub' : Goel p K' lo' hi') : Interior p K' H P := by
  have hh := pub.endpoints.2.1
  have hh' : DLR p K' hi := (pub'.box hi).mp ((pub.box hi).mpr hh)
  refine ⟨h.1,?_⟩
  intro D hball hD
  obtain ⟨γ,hγ,hcond⟩ := h.2 D hball hD
  obtain ⟨W,ho,hd,hw⟩ := normal_exists_closure_subset isClosed_frontier
    (isOpen_ball 0 H) (frontier_subset_closure.trans hD)
  obtain ⟨ha,r,hm,hr,hhi⟩ := common_chart pub h.1 hγ ho (bounded_in_ball hw) hd hw
  obtain ⟨s₀,_,htr⟩ := pub'.common
  have hin : hi ∈ (referenceFamily p D s₀ ∪ {Q | BoxLimit p Q}) ∪
      {Q | LocallyNormal p Q} := Or.inr hh'.1
  obtain ⟨r',hm',he⟩ := read_exterior (htr D).1 hin ho hd
  have hW : Measurable[regionSigma W] r' :=
    hm'.mono (regionSigma_mono inter_subset_right) le_rfl
  refine ⟨r',⟨⟨r',hm'.mono (regionSigma_mono
    (inter_subset_inter_right _ (subset_closure.trans hw))) le_rfl,EventuallyEq.rfl⟩,?_⟩,?_⟩
  · intro V hv hd' hv'
    filter_upwards [eventually_ge_atTop s₀] with s hs
    intro henc T hT
    obtain ⟨u,hu,hhu,htu⟩ := (htr D).1.read_pair hin
      (Or.inl (Or.inl ⟨s,hs,henc,hT⟩)) hv hd'
    have hiV : closure (W ∪ V) ⊆ B H := by rw [closure_union]; exact union_subset hw hv'
    have hc := (common_chart pub h.1 hγ (ho.union hv) (bounded_in_ball hiV)
      (hd.trans subset_union_left) hiV).1
    refine ⟨u,hu,transfer_local hc ?_ (hW.mono (regionSigma_mono subset_union_left) le_rfl)
      (hhu.trans he),htu⟩
    exact hu.comp (Measurable.of_comap_le (regionSigma_mono subset_union_right))
  · intro A hA
    have h₁ : Measurable[regionSigma W] (fun X => (K.inside D (r X)).real A) :=
      ((K.inside D).measurable_coe hA).ennreal_toReal.comp hm
    have h₂ : Measurable[regionSigma W] (fun X => (K'.inside D (r' X)).real A) :=
      ((K'.inside D).measurable_coe hA).ennreal_toReal.comp hW
    have e : (fun X => (K'.inside D (r' X)).real A) =ᵐ[hi.toMeasure]
        (fun X => (K.inside D (r X)).real A) :=
      (he.symm.fun_comp (fun y => (K'.inside D y).real A)).trans
        (((hh'.2 D A hA).trans (hh.2 D A hA).symm).trans
        (hhi.symm.fun_comp (fun y => (K.inside D y).real A)))
    exact (transfer_local ha h₂ h₁ e).trans
      ((hr.fun_comp (fun y => (K.inside D y).real A)).trans (hcond A hA))

/-- The constants precede every admissible choice of the specification
and the ordered endpoints. -/
def UniformQuantitative (p : Parameters) : Prop :=
  ∃ C r₀ : ℝ, 1 ≤ C ∧ 1 ≤ r₀ ∧ ∀ (K : Specification) (lo hi : State),
    Goel p K lo hi → Gradient p K C r₀ ∧ TranslationBound p K C r₀

theorem Quantitative.uniform (h : Quantitative p K) (pub : Goel p K lo hi) :
    UniformQuantitative p := by
  obtain ⟨C,r₀,hC,hr,hg,ht⟩ := h
  refine ⟨C,r₀,hC,hr,?_⟩
  intro K' lo' hi' pub'
  exact ⟨fun H P hp => hg H P (hp.change pub' pub),fun H P hp => ht H P (hp.change pub' pub)⟩

theorem UniformQuantitative.apply (h : UniformQuantitative p) (pub : Goel p K lo hi) :
    Quantitative p K := by
  obtain ⟨C,r₀,hC,hr,he⟩ := h
  exact ⟨C,r₀,hC,hr,he K lo hi pub⟩

end Ordered
end
