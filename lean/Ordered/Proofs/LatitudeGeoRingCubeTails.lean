-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatCubes
public import Mathlib.Data.Finset.Functor

/-! Convergence in measure of series with a common summable tail, and strong convergence below a strongly convergent majorant. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Charts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

namespace Converges

variable {u v : ℕ → X → ℝ} {f g : X → ℝ}

omit [IsFiniteMeasure μ] in
theorem target (hu : Converges μ u f) (h : f =ᵐ[μ] g) : Converges μ u g :=
  ⟨hu.meas,hu.lim.congr_right h⟩

theorem finite_sum {I : Type*} (s : Finset I) {w : I → ℕ → X → ℝ} {F : I → X → ℝ}
    (h : ∀ i, Converges μ (w i) (F i)) :
    Converges μ (fun n x => ∑ i ∈ s, w i n x) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Converges.const μ 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

omit [IsFiniteMeasure μ] in
theorem upper (hu : Converges μ u f) {c : ℝ} (hc : ∀ n x, u n x ≤ c) : ∀ᵐ x ∂μ, f x ≤ c := by
  obtain ⟨s,-,hs⟩ := hu.lim.exists_seq_tendsto_ae
  filter_upwards [hs] with x hx
  exact le_of_tendsto hx (Eventually.of_forall fun n => hc _ x)

/-- Strong convergence in L¹ below a strongly convergent majorant. -/
theorem dominated (hu : Converges μ u f) (hv : Strong μ 1 v g)
    (hb : ∀ n x, |u n x| ≤ v n x) : Strong μ 1 u f := by
  have hi : UnifIntegrable u 1 μ := by
    refine (hv.ui le_rfl ENNReal.one_ne_top).ae_mono
      (fun n => (hu.meas n).aestronglyMeasurable) (fun n => ae_of_all _ fun x => ?_)
    simp only [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hb n x).trans (le_abs_self _))
  have hl : MemLp f 1 μ := by
    obtain ⟨s,hs,h1⟩ := hu.lim.exists_seq_tendsto_ae
    obtain ⟨t,ht,h2⟩ := ((hv.conv one_ne_zero).lim.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine hv.limit.of_le (hu.lim.aestronglyMeasurable fun n => (hu.meas n).aestronglyMeasurable) ?_
    filter_upwards [h1,h2] with x hx hy
    refine le_trans ?_ (le_abs_self (g x) |>.trans_eq (Real.norm_eq_abs _).symm)
    exact le_of_tendsto_of_tendsto' ((hx.comp ht.tendsto_atTop).norm) hy fun n => hb _ x
  exact ⟨hu.meas,fun n => (hv.mem n).of_le (hu.meas n).aestronglyMeasurable
    (ae_of_all _ fun x => (hb n x).trans (le_abs_self _)),hl,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n => (hu.meas n).aestronglyMeasurable) hl hi hu.lim⟩

end Converges

theorem tail_split {q a : ℤ → ℝ} (ha : Summable a) (ha0 : ∀ l, 0 ≤ a l) (hq : ∀ l, 0 ≤ q l)
    (hb : ∀ l : ℤ, 2 ≤ |l| → q l ≤ a l) (s : Finset ℤ) (hs : Finset.Icc (-1) 1 ⊆ s) :
    Summable q ∧ |(∑' l, q l) - ∑ l ∈ s, q l| ≤ ∑' l : {l // l ∉ s}, a l := by
  have hc (l : {l // l ∉ s}) : q l ≤ a l := by
    apply hb
    by_contra! h
    apply l.property (hs _)
    rw [Finset.mem_Icc]
    have := abs_lt.mp h
    omega
  have ha' : Summable (fun l : {l // l ∉ s} => a l) := ha.subtype _
  have hq' : Summable (fun l : {l // l ∉ s} => q l) := .of_nonneg_of_le (fun l => hq l) hc ha'
  have h : Summable q := s.summable_compl_iff.mp hq'
  refine ⟨h,?_⟩
  rw [← h.sum_add_tsum_subtype_compl s,add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun l => hq _)]
  exact hq'.tsum_le_tsum hc ha'

/-- A series over ℤ converges in measure when each term does and the far terms have a common summable bound. -/
theorem Converges.series {w : ℤ → ℕ → X → ℝ} {F : ℤ → X → ℝ} {a : ℤ → ℝ}
    (hm : ∀ n, Measurable (fun x => ∑' l, w l n x))
    (h : ∀ l, Converges μ (w l) (F l)) (ha : Summable a) (ha0 : ∀ l, 0 ≤ a l)
    (hw : ∀ l n x, 0 ≤ w l n x) (hF : ∀ l x, 0 ≤ F l x)
    (hb : ∀ l : ℤ, 2 ≤ |l| → ∀ n x, w l n x ≤ a l) :
    Converges μ (fun n x => ∑' l, w l n x) (fun x => ∑' l, F l x) := by
  classical
  have hg : ∀ᵐ x ∂μ, ∀ l : ℤ, 2 ≤ |l| → F l x ≤ a l := by
    rw [ae_all_iff]
    intro l
    by_cases hl : 2 ≤ |l|
    · filter_upwards [(h l).upper (hb l hl)] with x hx _
      exact hx
    · exact ae_of_all _ fun x e => absurd e hl
  let Z := {x | ∀ l : ℤ, 2 ≤ |l| → F l x ≤ a l}
  have he (f : X → ℝ) : f =ᵐ[μ] Z.indicator f := by
    filter_upwards [hg] with x hx
    exact (indicator_of_mem (show x ∈ Z from hx) f).symm
  refine Converges.target ?_ (he _).symm
  apply Converges.remove_tail hm
  intro η hη
  obtain ⟨s,hs⟩ := ((tendsto_order.mp (tendsto_tsum_compl_atTop_zero a)).2 η hη).exists_forall_of_atTop
  let t := s ∪ Finset.Icc (-1) 1
  have ht := hs t Finset.subset_union_left
  refine ⟨_,_,((Converges.finite_sum t h).target (he _)).lim,Eventually.of_forall fun n x => ?_,?_⟩
  · exact (tail_split ha ha0 (fun l => hw l n x) (fun l hl => hb l hl n x) t
      Finset.subset_union_right).2.trans ht.le
  · intro x
    by_cases hx : x ∈ Z
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact (tail_split ha ha0 (fun l => hF l x) hx t Finset.subset_union_right).2.trans ht.le
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,sub_zero,abs_zero]
      exact hη.le

end Ordered.Charts
end
