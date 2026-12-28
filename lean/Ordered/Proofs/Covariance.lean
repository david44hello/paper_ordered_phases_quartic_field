-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.AcrossMasses
public import Ordered.Proofs.Disintegrate
public import Ordered.Proofs.AllMasses
public import Ordered.Proofs.Transport

/-! Section 2. A shared sequence of large masses suffices. The lower
cutoff on enclosing tori may be different for each of those masses. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology

namespace Ordered.Across
open Transport

variable {p : Parameters} {K : Specification} {lo hi : State}

/-- An invariant high-mass solution of the common equations. -/
def High (p : Parameters) : Prop :=
  ∀ᶠ m : ℝ in atTop, ∃ s₀ : ℕ, Nonempty (Phase p m s₀)

/-- No local uniformity of the torus cutoff in the mass is needed. Take
a bounded interval of high masses and use countability of the cutoffs. -/
theorem sequence (hh : High p) :
    ∃ (m : ℕ → ℝ) (a : ℝ) (s₀ : ℕ),
      Tendsto m atTop (𝓝 a) ∧ (∃ᶠ k in atTop, m k ≠ a) ∧
      ∀ k, Nonempty (Phase p (m k) s₀) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hh
  let S (n : ℕ) := {x ∈ Icc B (B+1) | Nonempty (Phase p x n)}
  have inf : ∃ n, (S n).Infinite := by
    by_contra! h
    have hc : (Icc B (B+1)).Countable := by
      refine (countable_iUnion (t := S) (fun i => (h i).countable)).mono ?_
      intro x hx
      obtain ⟨s,hs⟩ := hB x hx.1
      exact mem_iUnion.mpr ⟨s,hx,hs⟩
    have he := hc.measure_zero (volume : Measure ℝ)
    rw [Real.volume_Icc] at he
    simp at he
  obtain ⟨s,hs⟩ := inf
  let f := Set.Infinite.natEmbedding (S s) hs
  obtain ⟨a,_,σ,hσ,hl⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => (f i).val) (fun i => (f i).property.1)
  refine ⟨_,a,s,hl,?_,fun k => (f (σ k)).property.2⟩
  apply Tilt.frequently_ne_of_injective
  exact (Subtype.val_injective.comp f.injective).comp hσ.injective

theorem make_chart (hj : JointFamily p) {s₀ n₀ : ℕ}
    (hc : OnCharts p K n₀) (D : Domain) (bound : ℕ) :
    ∃ T ∈ referenceFamily p D bound, ∃ r : ChartTilt D,
      r.Moments K T ∧ r.Represents (T.toMeasure.map (K.trace D)) (K.inside D) 0 p.mass ∧
      ∀ m : ℝ, ∀ a : Phase p m s₀,
        marginal T D.val ≪ marginal a.P D.val ∧ r.Conditional K a.P 0 m := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hj
  obtain ⟨s,hs,hpow,he⟩ := encloses_large D.property.2 (max (max n bound) (max n₀ s₀))
  obtain ⟨J⟩ := hn s (by omega) hpow
  have hs₀ : n₀ ≤ s := by omega
  have href : Reference p s (J.law p.mass) := J.reference p.mass
  obtain ⟨r,hm,hrep⟩ := Disintegrate.exists_chartTilt D K (hc D).1.1 J rfl
  have := (hc D).2.2
  obtain ⟨hr,hk⟩ := (hc D).2.1 s hs₀ he _ href
  refine ⟨J.law p.mass,⟨s,by omega,he,href⟩,r,hm,hrep p.mass _ hr hk,?_⟩
  intro m a
  exact ⟨(a.ac_at J he).2, a.conditional hj J hc hs₀ (by omega) he
    (fun μ k _ h₁ h₂ => hrep μ k h₁ h₂)⟩

theorem conditional_ratios (hc : CommonTraceLaws p K) (hj : JointFamily p) (hh : High p) :
    ConditionalRatios p K := by
  obtain ⟨n₀,_,hk⟩ := hc
  obtain ⟨m,a,s₀,hl,hf,hs⟩ := sequence hh
  intro g h D bound
  obtain ⟨T,ht,L,hm,hkL,hL⟩ :=
    make_chart (n₀ := n₀) (s₀ := s₀) hj hk (source g h D) bound
  obtain ⟨S,hu,U,hm',hkU,hU⟩ :=
    make_chart (n₀ := n₀) (s₀ := s₀) hj hk D bound
  refine ⟨T,ht,S,hu,⟨L,U,0,a,m,hl,hf,hm,hm',hkL,hkU,?_⟩⟩
  intro k
  obtain ⟨w⟩ := hs k
  exact ⟨w.P,w.invariant g h,w.normal_at hj,(hL _ w).1,(hL _ w).2,(hU _ w).2⟩

theorem covariant (pub : Goel p K lo hi) (hj : JointFamily p) (hh : High p) :
    Covariant p K := by
  obtain ⟨m,s,⟨w⟩⟩ := hh.exists
  have he := reference_equivalence_of_tilt pub.comparison
    ⟨hi,(pub.box hi).mpr pub.endpoints.2.1⟩ w.hd w.box w.invariant hj
  exact covariant_of_ratios pub.common he (conditional_ratios pub.common hj hh)

/-- Fixed-volume consequences needed from [G] Lemma 3.1 and Proposition
3.2, at sufficiently large dyadic sides. -/
def Tori (p : Parameters) : Prop :=
  ∀ᶠ s : ℕ in atTop, (∃ j : ℕ, side s = 2^j) →
    Mesh.Diagonal p s ∧ ∀ m : ℝ, ∃ T, Reference (atMass p m) s T

theorem joint_family (hz : p.field = 0) (ht : Tori p) : JointFamily p := by
  filter_upwards [ht] with s hs
  intro hpow
  exact Mesh.joint_torus hz (hs hpow).1 (hs hpow).2

theorem covariance_of_high (pub : Goel p K lo hi) (ht : Tori p) (hh : High p) :
    Covariant p K :=
  covariant pub (joint_family pub.zeroField ht) hh

end Ordered.Across
end
