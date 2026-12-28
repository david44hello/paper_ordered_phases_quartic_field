-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCoupled
public import Ordered.Proofs.BulkProjective

/-! Removing the scale in two approximations at once. Each path space
carries a true law and a comparison law with specified marginal at q.
Their total variation bound follows from the stopped change of law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Ordered.ScaleMatching
open Scale

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  {q m n c d F L r : ℝ}

attribute [local instance] StoppedModel.meas StoppedModel.trueProb StoppedModel.trialProb

structure Trial (q m n c d r : ℝ) (μ ν : ProbabilityMeasure X) where
  fullLog : ℝ
  trialLog : ℝ
  S : StoppedModel q m n c d fullLog trialLog
  field : S.Path → X
  low : S.Path → X
  mf : Measurable field
  ml : Measurable low
  trueLaw : S.μ.map field = μ.toMeasure
  trialLaw : S.ν.map low = ν.toMeasure
  integrable : Integrable (fun ω => dist (field ω) (low ω) ^ 2) S.μ
  bound : (∫ ω, dist (field ω) (low ω) ^ 2 ∂S.μ) ≤ r

omit [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] in
theorem tv (S : StoppedModel q m n c d F L)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 1 ≤ q) (hs : powerTail d driftExponent q ≤ 1/4) (he : exceptional m n q < 1) :
    ∀ U, MeasurableSet U → |S.ν.real U - S.μ.real U| ≤ tvLoss m n c q := by
  cases S with
  | mk _ _ _ _ _ _ _ _ _ _ hj hsize ht hN hx hD hG h hr =>
    exact (stopped_comparison hm hn hc hd hq hs he hj hsize ht hN hx hD hG h hr).2

theorem Trial.distance {μ ν : ProbabilityMeasure X} (t : Trial q m n c d r μ ν)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 1 ≤ q) (hs : powerTail d driftExponent q ≤ 1/4) (he : exceptional m n q < 1)
    {f : X → ℝ} (hf : UnitTest f) :
    |avg μ f - avg ν f| ≤ Real.sqrt r + tvLoss m n c q := by
  have hme := hf.lip.continuous.measurable
  rw [avg,avg,← t.trueLaw,← t.trialLaw,
    integral_map t.mf.aemeasurable hme.aestronglyMeasurable,
    integral_map t.ml.aemeasurable hme.aestronglyMeasurable]
  refine smear_bound (tv t.S hm hn hc hd hq hs he)
    (unit_integrable _ (hme.comp t.mf) (fun ω => hf.1 _))
    (hme.comp t.ml) (fun ω => hf.1 _) t.integrable ?_ t.bound
  intro ω
  exact sq_le_sq.mpr ((hf.2 (t.field ω) (t.low ω)).trans (le_abs_self _))

variable {Ω : Type} [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ]
  {w : Sample Ω X} {μ ν : ℕ → ProbabilityMeasure X}

theorem Coupling.near (u : Coupling γ q w)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 1 ≤ q) (hs : powerTail d driftExponent q ≤ 1/4) (he : exceptional m n q < 1)
    (h : ∀ᶠ j in atTop, Nonempty
      (Trial q m n c d r (μ j) ((u.sample j).law (u.positive hq j))))
    {δ : ℝ} (hδ : Real.sqrt r + tvLoss m n c q < δ) : Near μ (w.law (u.limit_pos hq)) δ := by
  intro f hf
  have hb : ∃ C, ∀ x y, dist (f x) (f y) ≤ C := by
    refine ⟨1,fun x y => ?_⟩
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hf.1 x).1,(hf.1 x).2,(hf.1 y).1,(hf.1 y).2]
  have ht := tendsto_iff_forall_lipschitz_integral_tendsto.mp (u.law_limit hq) f hb ⟨1,hf.lip⟩
  filter_upwards [h,Metric.tendsto_nhds.mp ht _ (sub_pos.mpr hδ)] with j hj h'
  obtain ⟨t⟩ := hj
  rw [Real.dist_eq] at h'
  refine (abs_sub_le _ (avg ((u.sample j).law (u.positive hq j)) f) _).trans ?_
  exact (add_le_add (t.distance hm hn hc hd hq hs he hf) h'.le).trans_eq (by ring)

/-- A common fixed-scale Gaussian limit and stopping estimates. The
probability space may depend on q and on the list of observations. The
common errors are upper bounds for either family. -/
def Approximations (μ ν : ℕ → ProbabilityMeasure X) : Prop :=
  ∃ (m n c d : ℝ) (e : ℝ → ℝ), 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ c ∧ 0 ≤ d ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ q : ℝ in atTop, ∀ hq : 1 ≤ q, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (γ : ProbabilityMeasure Ω) (w : Sample Ω X)
      (u v : Coupling γ.toMeasure q w),
      (∀ᶠ j in atTop, Nonempty
        (Trial q m n c d (e q) (μ j) ((u.sample j).law (u.positive hq j)))) ∧
      ∀ᶠ j in atTop, Nonempty
        (Trial q m n c d (e q) (ν j) ((v.sample j).law (v.positive hq j)))

theorem Approximations.share (h : Approximations μ ν) : Share μ ν := by
  obtain ⟨m,n,c,d,e,hm,hn,hc,hd,h0,h⟩ := h
  intro δ hδ
  have hlim : Tendsto (fun q => Real.sqrt (e q) + tvLoss m n c q) atTop (𝓝 0) := by
    simpa using h0.sqrt.add (losses_zero m n c).2
  obtain ⟨q,h,⟨hq,hs,he⟩,hδ'⟩ :=
    (h.and ((eventually_admissible m n d).and (hlim.eventually_lt_const hδ))).exists
  obtain ⟨Ω,mΩ,γ,w,u,v,hu,hv⟩ := h hq
  exact ⟨_,u.near hm hn hc hd hq hs he hu hδ',v.near hm hn hc hd hq hs he hv hδ'⟩

open WeakSlabs Bulk QuarticField

theorem common {r t : ℕ → RingLaw} {U : Set Space}
    (h : ∀ (d : ℕ) (f : Fin d → ↥(regionTests U)),
      Approximations (fun j => vector (r j) f) (fun j => vector (t j) f)) :
    CommonLimits r t U :=
  fun d f => (h d f).share.limit

end Ordered.ScaleMatching
end
