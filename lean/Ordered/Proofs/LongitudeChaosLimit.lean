-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChaos
public import Ordered.Proofs.LongitudeTail

/-! Section 9. The integral of the cutoff potential and its almost
sure limit belong to a common closed polynomial subspace. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped RealInnerProductSpace NNReal Topology
namespace Ordered.Longitude.GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction}
    {F : ℕ → GaussianSites T X}

theorem norm_gap (f g : Lp ℝ 2 X.μ) {u v : X.Ω → ℝ}
    (hu : ⇑f =ᵐ[X.μ] u) (hv : ⇑g =ᵐ[X.μ] v) :
    dist f g ^ 2 = ∫ z, |u z - v z|^2 ∂X.μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, eval_inner]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g,hu,hv] with z he h1 h2
  rw [sq_abs,sq]
  simp only [he,Pi.sub_apply,h1,h2]

theorem full_mem {C : ℝ} (hc : 0 < C) (ht : X.FiniteTail C)
    (hv : X.V =ᵐ[X.μ] X.cutoffValue)
    (hs : ∀ n, ∃ g ∈ (space F).topologicalClosure, ⇑g =ᵐ[X.μ] X.cut n) :
    ∃ g ∈ (space F).topologicalClosure, ⇑g =ᵐ[X.μ] X.V := by
  choose f hf he using hs
  have h : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => C * (1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using! summable_geometric_two.tendsto_atTop_zero.const_mul C
    obtain ⟨n,hn,hε'⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hε))).exists
    refine ⟨n,fun m hm => lt_of_le_of_lt ?_ hε'⟩
    have hb := (ht n hn m hm).2
    rw [← norm_gap (f m) (f n) (he m) (he n)] at hb
    exact le_of_sq_le_sq hb (by positivity)
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨g,(space F).isClosed_topologicalClosure.mem_of_tendsto hg
    (Eventually.of_forall hf),?_⟩
  obtain ⟨ns,hn,hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  filter_upwards [hsub,ae_all_iff.mpr he,ht.tendsto_ae hc,hv] with z hz h1 h2 h3
  rw [h3]
  exact tendsto_nhds_unique hz ((h2.comp hn.tendsto_atTop).congr'
    (Eventually.of_forall fun i => (h1 (ns i)).symm))

theorem RowBounds.hypercontractivity {B M : ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    (h : RowBounds ν F B M) (d : DegreeFour) (j : Joint F)
    (hb : ∀ n, ∃ a, (F n).dataBound a) (ha : ∀ n, X.cut n =ᵐ[X.μ] (F n).action ν)
    (hv : X.V =ᵐ[X.μ] X.cutoffValue) : X.Hypercontractive := by
  let C := 1 + Real.sqrt |100 * B^2 * M|
  have hc : 0 < C := by unfold C; positivity
  have hk : 100 * B^2 * M ≤ C^2 := by
    unfold C
    nlinarith [Real.sq_sqrt (abs_nonneg (100 * B^2 * M)), Real.sqrt_nonneg |100 * B^2 * M|,
      le_abs_self (100 * B^2 * M)]
  have ht := (h.nested hb hk).finiteTail hb ha
  have hl (n : ℕ) : ∃ g ∈ (space F).topologicalClosure, ⇑g =ᵐ[X.μ] X.cut n := by
    obtain ⟨a,hb'⟩ := hb n
    exact action_mem F ν n hb' (ha n)
  obtain ⟨g,hg,he⟩ := full_mem hc ht hv hl
  intro n _
  obtain ⟨f,hf,he'⟩ := hl n
  refine d F j _ ⟨g-f,(space F).topologicalClosure.sub_mem hg hf,?_⟩
  filter_upwards [Lp.coeFn_sub g f,he,he'] with z h1 h2 h3
  simp only [h1,Pi.sub_apply,h2,h3]

end Ordered.Longitude.GaussianSites
end
