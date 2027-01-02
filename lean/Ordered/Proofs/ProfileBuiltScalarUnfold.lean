-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarLine
public import Mathlib.MeasureTheory.Function.Floor

/-! Unfolding for a countable family of translations, used for pairs of points with two time images. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux

section Family
variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [Countable ι]

/-- Translations e i with one cell N: the integral over the space is the integral over N of the sum. -/
theorem unfold_family {e : ι → X → X} (he : ∀ i, MeasurePreserving (e i) μ μ)
    (hm : ∀ i, MeasurableEmbedding (e i)) {idx : X → ι} (hidx : ∀ i, MeasurableSet {x | idx x = i})
    {N : Set X} (hN : ∀ i x, idx (e i x) = i ↔ x ∈ N) {g : X → ℝ} (hg : Integrable g μ) :
    IntegrableOn (fun x => ∑' i, g (e i x)) N μ ∧
      (∫ x in N, ∑' i, g (e i x) ∂μ) = ∫ x, g x ∂μ := by
  let ν := μ.restrict N
  have hpre (i : ι) : e i ⁻¹' {x | idx x = i} = N := by
    ext x
    exact hN i x
  have hi (i : ι) : Integrable (fun x => g (e i x)) ν :=
    ((he i).integrable_comp_of_integrable hg).integrableOn
  have hs (f : X → ℝ) (i : ι) : (∫ x, f (e i x) ∂ν) = ∫ x in {x | idx x = i}, f x ∂μ := by
    unfold ν
    rw [← hpre i]
    exact (he i).setIntegral_preimage_emb (hm i) f _
  have hdis : Pairwise (Function.onFun Disjoint fun i => {x | idx x = i}) := fun i j hij =>
    Set.disjoint_left.mpr fun x hx hx' => hij (hx.symm.trans hx')
  have hcov : (⋃ i, {x | idx x = i}) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨idx x,rfl⟩
  have hn : HasSum (fun i => ∫ x, ‖g (e i x)‖ ∂ν) (∫ x, ‖g x‖ ∂μ) := by
    simp_rw [hs (fun x => ‖g x‖)]
    have h := hasSum_integral_iUnion hidx hdis hg.norm.integrableOn
    rwa [hcov,Measure.restrict_univ] at h
  have hv : HasSum (fun i => ∫ x, g (e i x) ∂ν) (∫ x, g x ∂μ) := by
    simp_rw [hs g]
    have h := hasSum_integral_iUnion hidx hdis hg.integrableOn
    rwa [hcov,Measure.restrict_univ] at h
  have hl : (∫⁻ x, ∑' i, ‖g (e i x)‖ₑ ∂ν) < ∞ := by
    rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.eNorm)]
    have h1 (i : ι) : (∫⁻ x, ‖g (e i x)‖ₑ ∂ν) = ENNReal.ofReal (∫ x, ‖g (e i x)‖ ∂ν) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hi i)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hn.summable]
    exact ENNReal.ofReal_lt_top
  have ha : ∀ᵐ x ∂ν, Summable (fun i => ‖g (e i x)‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum
      fun i => (hi i).aestronglyMeasurable.eNorm) hl.ne] with x hx
    simpa only [toReal_enorm] using ENNReal.summable_toReal hx.ne
  refine ⟨⟨AEMeasurable.aestronglyMeasurable ?_,?_⟩,
    (hasSum_integral_of_summable_integral_norm hi hn.summable).unique hv⟩
  · obtain ⟨s,hs'⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun k x => ∑ i ∈ s k, g (e i x))
      (fun k => (Finset.aestronglyMeasurable_fun_sum (s k) fun i _ => (hi i).aestronglyMeasurable).aemeasurable) ?_
    filter_upwards [ha] with x hx
    exact hx.of_norm.hasSum.comp hs'
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hl
    filter_upwards [ha] with x hx
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hx)).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hx]
    exact tsum_congr fun i => ofReal_norm _

end Family

section Pairs
variable {R T : ℝ}

/-- Two independent time images. -/
def turnPair (T : ℝ) (l : ℤ × ℤ) (p : Cyl R × Cyl R) : Cyl R × Cyl R := (turn T l.1 p.1,turn T l.2 p.2)

/-- The period of a point. -/
def periodOf (T : ℝ) (q : Cyl R) : ℤ := ⌊q.1/T⌋

theorem period_measurable (T : ℝ) : Measurable (periodOf (R := R) T) :=
  Int.measurable_floor.comp (measurable_fst.div_const T)

theorem period_turn (hT : 0 < T) (l : ℤ) (q : Cyl R) :
    periodOf T (turn T l q) = l ↔ q.1 ∈ Ico 0 T := by
  change ⌊(q.1+l*T)/T⌋ = l ↔ _
  rw [add_div,mul_div_cancel_right₀ _ hT.ne',Int.floor_add_intCast,add_eq_right,Int.floor_eq_zero_iff,
    mem_Ico,mem_Ico,le_div_iff₀ hT,zero_mul,div_lt_one hT]

theorem unfold_pairs (hT : 0 < T) {g : Cyl R × Cyl R → ℝ}
    (hg : Integrable g ((cylMeasure R).prod (cylMeasure R))) :
    let N : Set (Cyl R × Cyl R) := (Ico 0 T ×ˢ univ) ×ˢ (Ico 0 T ×ˢ univ)
    IntegrableOn (fun p => ∑' l : ℤ × ℤ, g (turnPair T l p)) N ((cylMeasure R).prod (cylMeasure R)) ∧
      (∫ p in N, ∑' l : ℤ × ℤ, g (turnPair T l p) ∂(cylMeasure R).prod (cylMeasure R)) =
        ∫ p, g p ∂(cylMeasure R).prod (cylMeasure R) := by
  intro N
  refine unfold_family (e := turnPair T) (idx := fun p => (periodOf T p.1,periodOf T p.2))
    (fun l => (turn_preserving T l.1).prod (turn_preserving T l.2))
    (fun l => (turn_embedding T l.1).prodMap (turn_embedding T l.2)) (fun l => ?_) (fun l p => ?_) hg
  · exact (((period_measurable T).comp measurable_fst).prodMk ((period_measurable T).comp measurable_snd))
      (measurableSet_singleton l)
  · change (periodOf T (turn T l.1 p.1),periodOf T (turn T l.2 p.2)) = l ↔ _
    rw [Prod.ext_iff]
    change periodOf T (turn T l.1 p.1) = l.1 ∧ periodOf T (turn T l.2 p.2) = l.2 ↔ _
    rw [period_turn hT,period_turn hT]
    simp [N]

end Pairs

end Ordered.Profile.Built
end
