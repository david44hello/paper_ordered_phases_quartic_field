-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Paper.Statements

/-! Consequences and boundary trace conventions. In the first two theorems the hypotheses
are the precise conclusions of Theorems 1.1 and 25.1 respectively,
together with the endpoint data for the pure-state assertion. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi P : State}

/-- There are precisely two extreme Gibbs laws in the classified segment.
The uniqueness in Classification itself forces the endpoints to differ. -/
theorem Classification.pure (h : Classification p K lo hi) (e : Endpoints p K lo hi) :
    lo ≠ hi ∧ ∀ P : State, QuarticField.Extreme p K P ↔ P = lo ∨ P = hi := by
  obtain ⟨hl,hh⟩ := Orthants.extreme e
  constructor
  · intro he
    have hu := (h lo e.1).1
    have h01 : (0:ℝ) = 1 := hu.unique
      ⟨⟨le_rfl,zero_le_one⟩,by simp [Mix]⟩
      ⟨⟨zero_le_one,le_rfl⟩,by simp [Mix,he]⟩
    exact zero_ne_one h01
  intro P
  constructor
  · intro he
    obtain ⟨t,⟨⟨ht,h1⟩,hm⟩,_⟩ := (h P he.1).1
    rcases ht.eq_or_lt with h0|h0
    · left
      exact Subtype.ext (by simpa [Mix,← h0] using hm)
    rcases h1.eq_or_lt with hu|hu
    · right
      exact Subtype.ext (by simpa [Mix,hu] using hm)
    exact Or.inl (he.2 hi lo hh.1 hl.1 t ⟨h0,hu⟩ hm).2.symm
  · rintro (rfl|rfl)
    · exact hl
    · exact hh

/-- The threshold and constant may depend on the inner radius and
translation, and are independent of the law and the specification. -/
theorem UniformQuantitative.fixed (h : UniformQuantitative p) {r : ℝ}
    (hr : 0 < r) (u : E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℝ in atTop, ∀ (K : Specification) (lo hi : State),
      Goel p K lo hi → ∀ P, Interior p K H P →
      TVLe (marginal P (B r)) (marginal (P.map (shift u)) (B r))
        (D / Real.sqrt (Real.log H)) := by
  obtain ⟨C,r₀,hC,hr₀,hq⟩ := h
  have hc : 0 < C := zero_lt_one.trans_le hC
  let s := radius r₀ r u
  have hs : 1 ≤ s := hr₀.trans (le_max_left _ _)
  have hs' := zero_lt_one.trans_le hs
  refine ⟨2 * (C * ‖u‖),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (64*s),eventually_ge_atTop (s^2)] with H hH hH'
  have hH₀ : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hl : 0 < Real.log (H/s) := Real.log_pos ((lt_div_iff₀ hs').mpr (by linarith))
  have hd : 0 < Real.log H := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (pow_pos hs' 2) hH'
  rw [Real.log_pow] at hlog
  have h₁ : Real.sqrt (Real.log H) ≤ 2 * Real.sqrt (Real.log (H/s)) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hl.le,Real.log_div hH₀.ne' hs'.ne']
    norm_num at hlog
    linarith
  intro K lo hi pub P hP A hA
  apply ((hq K lo hi pub).2 H P hP r hr u hH A hA).trans
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr hd)]
  exact (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*‖u‖ by positivity)).trans_eq (by ring)

end Ordered

/-! Finite-ball trace recovery and box limits. -/
namespace Ordered
open Transport

variable {p : Parameters} {K : Specification} {lo hi P : State} {H : ℝ}
    {W : Set Space} {D : Domain} {γ γ' : TraceMap}

theorem NormalInside.absolutelyContinuous (h : NormalInside p P H) (pub : Goel p K lo hi)
    (ho : IsOpen W) (hw : closure W ⊆ B H) : marginal P W ≪ marginal hi W := by
  obtain ⟨s₀,ht,_⟩ := pub.common
  have hb := bounded_in_ball hw
  obtain ⟨s,hs,hj,he⟩ := encloses_large hb s₀
  obtain ⟨T,href⟩ := (ht s hs hj).exists
  have hh := (pub.box hi).mpr pub.endpoints.2.1
  have hp := (pub.comparison.normal_iff ⟨hi,hh⟩ ho hb he href).mp (h W ho hb hw)
  obtain ⟨c,_,hc⟩ := pub.comparison W ho hb s T he href
  exact hp.trans ((Measure.absolutelyContinuous_of_le (hc hi hh).2).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left c))

/-- One exterior reading of the trace of the greatest state on a
buffered neighborhood. This property contains no finite-ball law. -/
def LocalReading (K : Specification) (hi : State) (H : ℝ) (D : Domain) (r : TraceMap) :=
  ∃ W : Set Space, IsOpen W ∧ frontier D.val ⊆ W ∧ closure W ⊆ B H ∧
    Measurable[regionSigma (exterior D.val ∩ W)] r ∧
    K.trace D =ᵐ[hi.toMeasure] r

theorem Goel.reading (pub : Goel p K lo hi) (hD : closure D.val ⊆ B H) :
    ∃ r, LocalReading K hi H D r := by
  obtain ⟨W,ho,hd,hw⟩ := normal_exists_closure_subset isClosed_frontier
    (isOpen_ball 0 H) (frontier_subset_closure.trans hD)
  obtain ⟨s₀,_,htr⟩ := pub.common
  obtain ⟨r,hm,he⟩ := read_exterior (htr D).1 (Or.inr pub.endpoints.2.1.1) ho hd
  exact ⟨r,W,ho,hd,hw,hm,he⟩

def Goel.localTrace (pub : Goel p K lo hi) (hD : closure D.val ⊆ B H) : TraceMap :=
  (pub.reading hD).choose

theorem LocalReading.chart (h : LocalReading K hi H D γ)
    (pub : Goel p K lo hi) (hp : NormalInside p P H) : ChartTrace p K D H P γ := by
  obtain ⟨W,ho,hd,hw,hm,he⟩ := h
  have hW : Measurable[regionSigma W] γ := hm.mono (regionSigma_mono inter_subset_right) le_rfl
  refine ⟨⟨γ,hm.mono (regionSigma_mono
    (inter_subset_inter_right _ (subset_closure.trans hw))) le_rfl,EventuallyEq.rfl⟩,?_⟩
  obtain ⟨s₀,_,htr⟩ := pub.common
  intro V hv hd' hv'
  filter_upwards [eventually_ge_atTop s₀] with s hs
  intro henc T hT
  obtain ⟨u,hu,hhu,htu⟩ := (htr D).1.read_pair (Or.inr pub.endpoints.2.1.1)
    (Or.inl (Or.inl ⟨s,hs,henc,hT⟩)) hv hd'
  have hiV : closure (W ∪ V) ⊆ B H := by rw [closure_union]; exact union_subset hw hv'
  have hc := hp.absolutelyContinuous pub (ho.union hv) hiV
  refine ⟨u,hu,transfer_local hc ?_ (hW.mono (regionSigma_mono subset_union_left) le_rfl)
    (hhu.trans he),htu⟩
  exact hu.comp (Measurable.of_comap_le (regionSigma_mono subset_union_right))

theorem Goel.localTrace_chart (pub : Goel p K lo hi) (hD : closure D.val ⊆ B H)
    (hp : NormalInside p P H) : ChartTrace p K D H P (pub.localTrace hD) :=
  (pub.reading hD).choose_spec.chart pub hp

theorem ChartTrace.unique (h : ChartTrace p K D H P γ) (h' : ChartTrace p K D H P γ')
    (pub : Goel p K lo hi) (hp : NormalInside p P H) (hD : closure D.val ⊆ B H) :
    γ =ᵐ[P.toMeasure] γ' := by
  obtain ⟨W,ho,hd,hw⟩ := normal_exists_closure_subset isClosed_frontier
    (isOpen_ball 0 H) (frontier_subset_closure.trans hD)
  obtain ⟨ha,r,hm,he,hr⟩ := common_chart pub hp h ho (bounded_in_ball hw) hd hw
  obtain ⟨_,s,hn,hs,ht⟩ := common_chart pub hp h' ho (bounded_in_ball hw) hd hw
  exact he.symm.trans ((transfer_local ha hm hn (hr.trans ht.symm)).trans hs)

/-- No compatibility or trace recovery hypothesis on P is needed in
addition to the equations evaluated at the local boundary trace. -/
theorem interior_iff_local (pub : Goel p K lo hi) :
    Interior p K H P ↔ NormalInside p P H ∧
      ∀ D : Domain, IsBall D → ∀ hD : closure D.val ⊆ B H,
        conditionalLaw P D.val (exterior D.val ∩ B H) (pub.localTrace hD) (K.inside D) := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun D hb hD => ?_⟩
    obtain ⟨r,hr,he⟩ := h D hb hD
    have eq := (pub.localTrace_chart hD hp).unique hr pub hp hD
    exact fun A ha => (eq.fun_comp (fun z => (K.inside D z).real A)).trans (he A ha)
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun D hb hD => ⟨_,pub.localTrace_chart hD hp,h D hb hD⟩⟩

theorem Classification.of_box (h : Classification p K lo hi) (pub : Goel p K lo hi)
    (hp : BoxLimit p P) :
    (∃! α : ℝ, α ∈ Icc (0:ℝ) 1 ∧ Mix hi lo P α) ∧ Euclidean P :=
  h P ((pub.box P).mp hp)

end Ordered
end
