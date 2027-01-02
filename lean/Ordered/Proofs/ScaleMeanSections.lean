-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlong

/-! L¹ convergence of sections and an integrable bound for their means give joint convergence. Completeness supplies the joint representative. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Along
variable {X T : Type} [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} {ν : Measure T} {f g : X → ℝ}

lemma distance_integral (hf : MemLp f 1 μ) (hg : MemLp g 1 μ) :
    dist (hf.toLp _) (hg.toLp _) = ∫ x, ‖f x - g x‖ ∂μ := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,dist_eq_norm]

lemma section_cauchy {u : ℕ → X → ℝ} (hu : Mean μ u) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖u p.1 x - u p.2 x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨U,_,h⟩ := hu
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h.mem _ h.limit).mpr h.norm
  exact (cauchySeq_iff_tendsto_dist_atTop_0.mp hl.cauchySeq).congr'
    (Eventually.of_forall fun p => distance_integral (h.mem p.1) (h.mem p.2))

lemma joint_mean [SFinite μ] [SFinite ν] {k : ℕ → X × T → ℝ}
    (hm : ∀ n, Measurable (k n))
    {D : T → ℝ} (hd : Integrable D ν)
    (hs : ∀ᵐ t ∂ν, Mean μ (fun n x => k n (x,t)))
    (hb : ∀ n, ∀ᵐ t ∂ν, (∫ x, ‖k n (x,t)‖ ∂μ) ≤ D t) :
    Mean (μ.prod ν) k := by
  have hi (n : ℕ) : ∀ᵐ t ∂ν, Integrable (fun x => k n (x,t)) μ := by
    filter_upwards [hs] with t ht
    obtain ⟨_,_,hh⟩ := ht
    exact memLp_one_iff_integrable.mp (hh.mem n)
  have hk (n : ℕ) : Integrable (k n) (μ.prod ν) := by
    refine (integrable_prod_iff' (hm n).aestronglyMeasurable).mpr ⟨hi n,?_⟩
    refine hd.mono' (hm n).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hb n] with t ht
    rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hmem (n : ℕ) := memLp_one_iff_integrable.mpr (hk n)
  let a := fun p : ℕ × ℕ => fun t => ∫ x, ‖k p.1 (x,t) - k p.2 (x,t)‖ ∂μ
  have hc : CauchySeq (fun n => (hmem n).toLp _) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have ht : Tendsto (fun p => ∫ t, a p t ∂ν) atTop (𝓝 (∫ _ : T, (0:ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F := a) (f := fun _ => 0)
        (fun t => D t + D t) (Eventually.of_forall fun p =>
          ((hk p.1).sub (hk p.2)).norm.integral_prod_right.aestronglyMeasurable)
          (Eventually.of_forall fun p => ?_) (hd.add hd) (hs.mono fun _ h => section_cauchy h)
      filter_upwards [hb p.1,hb p.2,hi p.1,hi p.2] with t hu hv hu' hv'
      unfold a
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_trans ?_ (add_le_add hu hv)
      erw [← integral_add hu'.norm hv'.norm]
      exact integral_mono (hu'.sub hv').norm (hu'.norm.add hv'.norm) (fun _ => norm_sub_le ..)
    rw [integral_zero] at ht
    refine ht.congr' (Eventually.of_forall fun p => ?_)
    refine Eq.trans ?_ (distance_integral (hmem p.1) (hmem p.2)).symm
    exact (integral_prod_symm _ ((hk p.1).sub (hk p.2)).norm).symm
  obtain ⟨K,hK⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨K,(Lp.stronglyMeasurable K).measurable,hm,hmem,Lp.memLp K,?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem _ (Lp.memLp K)).mp
  simpa only [Lp.toLp_coeFn] using! hK

end Along

end Ordered.ScaleEvolution
end
