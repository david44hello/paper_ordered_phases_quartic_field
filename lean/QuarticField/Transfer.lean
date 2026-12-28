-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Consistency
public import Mathlib.Topology.UniformSpace.Uniformizable
public import QuarticField.Boundary
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
-- Modified for eventwise conditional laws and chosen one-sided trace approximations.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
open scoped NNReal

section Local
variable {D W : Set Space} {P Q : State} {γ : TraceMap} {family : Set State}

/-- Read a common sequence of local observations on two laws. Taking
successive subsequences retains the first almost-sure limit. -/
theorem common_read {g : ℕ → Test} {u : Field → ℝ}
    (hs : ∀ᶠ n in atTop, g n ∈ regionTests W)
    (hp : TendstoInMeasure P.toMeasure (fun n X => X (g n)) atTop u)
    (hq : TendstoInMeasure Q.toMeasure (fun n X => X (g n)) atTop u) :
    ∃ f : Inside W → ℝ, Measurable f ∧
      f ∘ observe W =ᵐ[P.toMeasure] u ∧ f ∘ observe W =ᵐ[Q.toMeasure] u := by
  obtain ⟨a, ha, hpa⟩ := hp.exists_seq_tendsto_ae
  obtain ⟨b, hb, hqb⟩ := (hq.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  let read (n : ℕ) (Y : Inside W) :=
    if h : g (a (b n)) ∈ regionTests W then Y ⟨g (a (b n)), h⟩ else (0 : ℝ)
  have hm (n : ℕ) : Measurable (read n) := by
    by_cases h : g (a (b n)) ∈ regionTests W
    · simp only [read, dite_eq_left h]; exact measurable_pi_apply _
    · simp only [read, dite_eq_right h]; exact measurable_const
  have ht (X : Field) : (fun n => read n (observe W X)) =ᶠ[atTop]
      fun n => X (g (a (b n))) := by
    filter_upwards [(ha.tendsto_atTop.comp hb.tendsto_atTop).eventually hs] with n h
    change g (a (b n)) ∈ regionTests W at h
    simp [read, h, observe]
  refine ⟨fun Y => limsup (fun n => read n Y) atTop, Measurable.limsup hm, ?_, ?_⟩
  · filter_upwards [hpa] with X hX
    exact ((hX.comp hb.tendsto_atTop).congr' (ht X).symm).limsup_eq
  · filter_upwards [hqb] with X hX
    exact (hX.congr' (ht X).symm).limsup_eq

/-- When W contains the surface, the same measurable function of the
restriction to W reads the trace almost surely under both laws. -/
theorem SharpTrace.read_pair (h : SharpTrace D family γ) (hp : P ∈ family)
    (hq : Q ∈ family) (hw : IsOpen W) (hs : frontier D ⊆ W) :
    ∃ f : Inside W → Trace, Measurable f ∧
      f ∘ observe W =ᵐ[P.toMeasure] γ ∧ f ∘ observe W =ᵐ[Q.toMeasure] γ := by
  obtain ⟨f, _, hf⟩ := h.2.2
  have step (i : ℕ) : ∃ F : Inside W → ℝ, Measurable F ∧
      F ∘ observe W =ᵐ[P.toMeasure] (fun X => γ X i) ∧
      F ∘ observe W =ᵐ[Q.toMeasure] (fun X => γ X i) := by
    obtain ⟨g, hg, lim⟩ := hf i D (Or.inl rfl)
    exact common_read (hg.2.1 W hw (inter_subset_right.trans hs))
      (lim P hp) (lim Q hq)
  choose F hm hp' hq' using step
  refine ⟨fun Y i => F i Y, Measurable.of_eval hm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hp'] with X hX
    exact funext hX
  · filter_upwards [ae_all_iff.mpr hq'] with X hX
    exact funext hX

theorem SharpTrace.transfer (h : SharpTrace D family γ) (hp : P ∈ family)
    (hq : Q ∈ family) (hw : IsOpen W) (hs : frontier D ⊆ W)
    (hac : marginal P W ≪ marginal Q W) :
    P.toMeasure.map γ ≪ Q.toMeasure.map γ := by
  obtain ⟨F, hm, hP, hQ⟩ := h.read_pair hp hq hw hs
  rw [← Measure.map_congr hP, ← Measure.map_congr hQ, ← Measure.map_map hm (measurable_observe W),
    ← Measure.map_map hm (measurable_observe W)]
  exact hac.map hm

end Local

section Densities
variable {p : Parameters} {U : Set Space}

theorem UniformDensities.compare (h : UniformDensities p) (hex : ∃ P, BoxLimit p P)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {s t : ℕ} {T S : State} (hs : Encloses U s) (ht : Encloses U t)
    (hT : Reference p s T) (hS : Reference p t S) :
    ∃ C : ℝ≥0, 0 < C ∧ marginal T U ≤ C • marginal S U ∧ marginal S U ≤ C • marginal T U := by
  obtain ⟨P, hP⟩ := hex
  obtain ⟨a, ha, h₁⟩ := h U ho hb s T hs hT
  obtain ⟨b, hb', h₂⟩ := h U ho hb t S ht hS
  refine ⟨a*b, mul_pos ha hb', ?_, ?_⟩
  · rw [mul_smul]
    refine (h₁ P hP).2.trans ?_
    intro A
    exact mul_le_mul_right (α := ENNReal) ((h₂ P hP).1 A) a
  · rw [mul_comm, mul_smul]
    refine (h₂ P hP).2.trans ?_
    intro A
    exact mul_le_mul_right (α := ENNReal) ((h₁ P hP).1 A) b

theorem UniformDensities.normal_iff (h : UniformDensities p) (hex : ∃ P, BoxLimit p P)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) {s : ℕ} {T P : State}
    (hs : Encloses U s) (hT : Reference p s T) :
    (∃ t S, Encloses U t ∧ Reference p t S ∧ marginal P U ≪ marginal S U) ↔
    marginal P U ≪ marginal T U := by
  refine ⟨?_, fun hp => ⟨s, T, hs, hT, hp⟩⟩
  rintro ⟨t, S, ht, hS, hp⟩
  obtain ⟨C, _, _, hST⟩ := h.compare hex ho hb hs ht hT hS
  exact hp.trans ((Measure.absolutelyContinuous_of_le hST).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left C))

theorem LocallyNormal.trace_ac {D : Domain} {s : ℕ} {T P : State} {γ : TraceMap}
    {family : Set State} (hp : LocallyNormal p P) (h : UniformDensities p)
    (hex : ∃ Q, BoxLimit p Q) (hs : Encloses D.val s) (hT : Reference p s T)
    (hγ : SharpTrace D.val family γ) (hin : P ∈ family) (hTin : T ∈ family) :
    P.toMeasure.map γ ≪ T.toMeasure.map γ := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨W, hw, hDW, hW, hcomp⟩ := exists_open_between_and_isCompact_closure
    D.property.2.isCompact_closure Metric.isOpen_ball hz
  have hb := hcomp.isBounded.subset subset_closure
  exact hγ.transfer hin hTin hw (frontier_subset_closure.trans hDW)
    ((h.normal_iff hex hw hb ⟨z, hW⟩ hT).mp (hp.2 W hw hb))

/-- The choice of an enclosing torus does not affect the local trace law
up to absolute continuity. Both directions follow by exchanging T and S. -/
theorem UniformDensities.trace_ac {D : Domain} {s t : ℕ} {T S : State} {γ : TraceMap}
    {family : Set State} (h : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    (hs : Encloses D.val s) (ht : Encloses D.val t)
    (hT : Reference p s T) (hS : Reference p t S)
    (hγ : SharpTrace D.val family γ) (hin : T ∈ family) (hSin : S ∈ family) :
    T.toMeasure.map γ ≪ S.toMeasure.map γ := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨w, hw⟩ := ht
  obtain ⟨W, ho, hDW, hW, hcomp⟩ := exists_open_between_and_isCompact_closure
    D.property.2.isCompact_closure (Metric.isOpen_ball.inter Metric.isOpen_ball)
    (subset_inter hz hw)
  have hb := hcomp.isBounded.subset subset_closure
  obtain ⟨C, _, hTS, _⟩ := h.compare hex ho hb ⟨z, hW.trans inter_subset_left⟩
    ⟨w, hW.trans inter_subset_right⟩ hT hS
  exact hγ.transfer hin hSin ho (frontier_subset_closure.trans hDW)
    ((Measure.absolutelyContinuous_of_le hTS).trans (Measure.AbsolutelyContinuous.rfl.smul_left C))


theorem encloses_large (hb : Bornology.IsBounded U) (s₀ : ℕ) :
    ∃ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) ∧ Encloses U s := by
  obtain ⟨r, hr⟩ := hb.closure.subset_closedBall (0 : Space)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max r (s₀ : ℝ)) (show (1 : ℝ) < 2 by norm_num)
  have hj' : s₀ < 2 ^ j := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hj)
  have eq : 2^j - 1 + 1 = (2:ℕ)^j := by omega
  refine ⟨2^j-1, by omega, ⟨j+1, ?_⟩, 0, ?_⟩
  · rw [side, eq, pow_succ, mul_comm]
  · refine hr.trans (Metric.closedBall_subset_ball ?_)
    rw [side, eq]
    push_cast
    linarith [lt_of_le_of_lt (le_max_left _ _) hj]

theorem BoxLimit.fieldLaw {P : State} (hp : BoxLimit p P) : FieldLaw P := by
  obtain ⟨_, _, _, _, _, h⟩ := hp
  exact h.1

end Densities

end QuarticField
end
