-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.AllMasses
public import Ordered.Proofs.Transport
public import Ordered.Proofs.ReferenceTilt
public import Ordered.Proofs.TransportTilt

/-! Section 2. The input trace maps at different masses are allowed to
use different determining coordinates. Factor each high-mass reading
through the target one using the conditional equation on the target torus. -/
@[expose] public section
noncomputable section

open MeasureTheory QuarticField Filter Set
namespace Ordered.Across
open Transport

def OnCharts (p : Parameters) (K : Specification) (s₀ : ℕ) : Prop :=
  ∀ D : Domain,
    SharpTrace D.val ((referenceFamily p D s₀ ∪ {P | BoxLimit p P}) ∪
        {P | LocallyNormal p P}) (K.trace D) ∧
    (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
      ReadFrom P (periodicExterior s D.val) (K.trace D) ∧
      conditionalLaw P D.val (periodicExterior s D.val) (K.trace D) (K.inside D)) ∧
    ProbabilityTheory.IsMarkovKernel (K.inside D)

def JointFamily (p : Parameters) : Prop :=
  ∀ᶠ s : ℕ in atTop, (∃ j : ℕ, side s = 2^j) → Nonempty (JointTorus p s 0)

/-- Data at one high mass. Local comparison and the Gibbs specification
are conclusions of [G]. The comparison law is Euclidean invariant. -/
structure Phase (p : Parameters) (m : ℝ) (s₀ : ℕ) where
  P : State
  L : Specification
  normal : DLR (atMass p m) L P
  box : BoxLimit (atMass p m) P
  hd : UniformDensities (atMass p m)
  charts : OnCharts (atMass p m) L s₀
  invariant : Euclidean P

variable {p : Parameters} {K : Specification} {P T : State} {s₀ s n₀ : ℕ}
    {D : Domain} {m : ℝ}

theorem Phase.normal_at (hh : Phase p m s₀) (hj : JointFamily p) :
    LocallyNormal p hh.P := by
  refine ⟨hh.normal.1.1,?_⟩
  intro U ho hb
  obtain ⟨n,hn⟩ := eventually_atTop.mp hj
  obtain ⟨s,hs,hpow,he⟩ := encloses_large hb n
  obtain ⟨J⟩ := hn s hs hpow
  have href : Reference p s (J.law p.mass) := J.reference p.mass
  have hx := (box_reference_equiv hh.hd hh.box ho hb he (J.reference m)).2
  exact ⟨s,J.law p.mass,he,href,hx.trans ((J.ac m p.mass).map (measurable_observe _))⟩

theorem Phase.ac_at (hh : Phase p m s₀) (J : JointTorus p s 0)
    (he : Encloses D.val s) :
    marginal hh.P D.val ≪ marginal (J.law p.mass) D.val ∧
      marginal (J.law p.mass) D.val ≪ marginal hh.P D.val := by
  obtain ⟨ha,hb⟩ := box_reference_equiv hh.hd hh.box D.property.1.1 D.property.2 he (J.reference m)
  exact ⟨hb.trans ((J.ac m p.mass).map (measurable_observe _)),
    ((J.ac p.mass m).map (measurable_observe _)).trans ha⟩

theorem read_ac {U : Set Space} {γ : TraceMap}
    (h : ReadFrom T U γ) (hpt : P.toMeasure ≪ T.toMeasure) : ReadFrom P U γ := by
  obtain ⟨v,hm,he⟩ := h
  exact ⟨v,hm,hpt.ae_eq he⟩

/-- Two different coordinate systems need no pointwise common version.
Here the equality uses a measurable recoding for one fixed pair of masses. -/
theorem Phase.recode (hh : Phase p m s₀) (hj : JointFamily p)
    (J : JointTorus p s 0) (hc : OnCharts p K n₀) (hs : n₀ ≤ s) (hs' : s₀ ≤ s)
    (he : Encloses D.val s) :
    ∃ τ : Trace → Trace, Measurable τ ∧
      hh.L.trace D =ᵐ[(J.law m).toMeasure] τ ∘ K.trace D ∧
      hh.L.trace D =ᵐ[hh.P.toMeasure] τ ∘ K.trace D := by
  have href : Reference p s (J.law p.mass) := J.reference p.mass
  have hT : J.law p.mass ∈ (referenceFamily p D n₀ ∪ {P | BoxLimit p P}) ∪
      {P | LocallyNormal p P} := Or.inl (Or.inl ⟨s,hs,he,href⟩)
  have hS : J.law m ∈ (referenceFamily (atMass p m) D s₀ ∪ {P | BoxLimit (atMass p m) P}) ∪
      {P | LocallyNormal (atMass p m) P} := Or.inl (Or.inl ⟨s,hs',he,J.reference m⟩)
  have hi := (hc D).1
  have hi' := (hh.charts D).1
  obtain ⟨F,hf,hfS,hfP⟩ := read_inside_pair hi' hS (Or.inr hh.normal.1)
  obtain ⟨G,hg,hgT,hgP⟩ := read_inside_pair hi hT (Or.inr (hh.normal_at hj))
  obtain ⟨v,hv,hev⟩ := ((hh.charts D).2.1 s hs' he _ (J.reference m)).1
  obtain ⟨τ,hτ,ht⟩ := factor_through_trace ((hc D).2.1 s hs he _ href).2 hf hv
    ((J.ac p.mass m).ae_eq (hfS.trans hev))
  have hac := (hh.ac_at J he).1
  have heq : F ∘ observe D.val =ᵐ[hh.P.toMeasure] τ ∘ G ∘ observe D.val := by
    have obs : Measurable[regionSigma D.val] (observe D.val) := Measurable.of_comap_le le_rfl
    exact transfer_eq hac (hf.comp obs) (hτ.comp (hg.comp obs))
      (ht.trans (hgT.fun_comp τ).symm)
  exact ⟨τ,hτ,hfS.symm.trans ((J.ac m p.mass).ae_eq ht),
    hfP.symm.trans (heq.trans (hgP.fun_comp τ))⟩

/-- A disintegrated joint law provides the ratio representation at every
mass whose conditional kernel is expressed in the target trace coordinates. -/
def Projected (J : JointTorus p s 0) (D : Domain) (K : Specification) (r : ChartTilt D) : Prop :=
  ∀ (m : ℝ) (k : InteriorKernel D.val) [ProbabilityTheory.IsMarkovKernel k],
    ReadFrom (J.law m) (periodicExterior s D.val) (K.trace D) →
    conditionalLaw (J.law m) D.val (periodicExterior s D.val) (K.trace D) k →
    r.Represents ((J.law p.mass).toMeasure.map (K.trace D)) k 0 m

theorem Phase.conditional (hh : Phase p m s₀) (hj : JointFamily p)
    (J : JointTorus p s 0) (hc : OnCharts p K n₀) (hs : n₀ ≤ s) (hs' : s₀ ≤ s)
    (he : Encloses D.val s) {r : ChartTilt D} (hr : Projected J D K r) :
    r.Conditional K hh.P 0 m := by
  have href : Reference p s (J.law p.mass) := J.reference p.mass
  obtain ⟨τ,hτ,ht,hp⟩ := hh.recode hj J hc hs hs' he
  have hread := read_ac ((hc D).2.1 s hs he _ href).1 (J.ac m p.mass)
  let k := (hh.L.inside D).comap τ hτ
  have := (hh.charts D).2.2
  have hk : conditionalLaw (J.law m) D.val (periodicExterior s D.val) (K.trace D) k := by
    intro A hA
    refine EventuallyEq.trans ?_ (((hh.charts D).2.1 s hs' he _ (J.reference m)).2 A hA)
    filter_upwards [ht] with X hx
    rw [hx]
    rfl
  have hac := trace_ac (hc D).1 (Or.inr (hh.normal_at hj))
    (Or.inl (Or.inl ⟨s,hs,he,href⟩)) (hh.ac_at J he).1
  intro A hA
  refine EventuallyEq.trans ?_ (hh.normal.2 D A hA)
  filter_upwards [hp, ae_of_ae_map (hc D).1.1.aemeasurable
    (hac.ae_le (hr m k hread hk A hA))] with X hx hu
  rw [hx]
  exact hu.symm

end Ordered.Across
end
