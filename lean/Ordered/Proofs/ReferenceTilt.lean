-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TransportReference
public import Ordered.Proofs.Tilt

/-! The change of mass is performed on a joint law. It does not require
that the centered quadratic energy be a function of the continuum field. -/
@[expose] public section
noncomputable section

open QuarticField MeasureTheory Filter Set
namespace Ordered
open Transport _root_.Ordered.Tilt

def atMass (p : Parameters) (m : ℝ) : Parameters := {p with mass := m}

/-- Joint limit at b, with the projected law after every real tilt.
This is the target of the lattice change of mass, not an assumption of [G]. -/
structure JointTorus (p : Parameters) (s : ℕ) (b : ℝ) where
  joint : ProbabilityMeasure (Field × ℝ)
  law : ℝ → State
  moments : HasAllExpMoments joint.toMeasure Prod.snd
  reference : ∀ m : ℝ, Reference (atMass p m) s (law m)
  projected : ∀ m : ℝ, (law m).toMeasure =
    (normalizedTiltedMeasure joint.toMeasure Prod.snd b m).map Prod.fst

variable {p : Parameters} {s : ℕ} {b : ℝ} {P T : State} {W : Set Space}

theorem JointTorus.ac (J : JointTorus p s b) (m k : ℝ) :
    (J.law m).toMeasure ≪ (J.law k).toMeasure := by
  rw [J.projected, J.projected]
  exact ((normalizedTiltedMeasure_absolutelyContinuous _ _ _ _).trans
    (absolutelyContinuous_normalizedTiltedMeasure J.moments measurable_snd _ _)).map measurable_fst

theorem box_reference_equiv (hd : UniformDensities p) (hp : BoxLimit p P)
    (ho : IsOpen W) (hb : Bornology.IsBounded W) (he : Encloses W s)
    (ht : Reference p s T) :
    marginal T W ≪ marginal P W ∧ marginal P W ≪ marginal T W := by
  obtain ⟨a,_,h⟩ := hd W ho hb s T he ht
  have ac {μ ν : Measure (Inside W)} (hl : μ ≤ a • ν) : μ ≪ ν :=
    (Measure.absolutelyContinuous_of_le hl).trans (Measure.AbsolutelyContinuous.rfl.smul_left a)
  exact ⟨ac (h P hp).2, ac (h P hp).1⟩

theorem bridge_mass (hd : UniformDensities p) (hex : ∃ Q, BoxLimit p Q)
    (hd' : UniformDensities (atMass p b)) (hp : BoxLimit (atMass p b) P)
    (hj : ∀ᶠ t : ℕ in atTop, (∃ j : ℕ, side t = 2^j) → Nonempty (JointTorus p t 0))
    (ho : IsOpen W) (hb : Bornology.IsBounded W) (he : Encloses W s)
    (ht : Reference p s T) :
    marginal T W ≪ marginal P W ∧ marginal P W ≪ marginal T W := by
  obtain ⟨s₀,h₀⟩ := eventually_atTop.mp hj
  obtain ⟨t,ht₀,hpow,het⟩ := encloses_large hb s₀
  obtain ⟨J⟩ := h₀ t ht₀ hpow
  have ref : Reference p t (J.law p.mass) := J.reference p.mass
  have het₁ := (hd.normal_iff hex ho hb he ht (P := J.law p.mass)).mp
    ⟨t,J.law p.mass,het,ref,Measure.AbsolutelyContinuous.rfl⟩
  have het₂ := (hd.normal_iff hex ho hb het ref (P := T)).mp
    ⟨s,T,he,ht,Measure.AbsolutelyContinuous.rfl⟩
  obtain ⟨h₁,h₂⟩ := box_reference_equiv hd' hp ho hb het (J.reference b)
  exact ⟨het₂.trans (((J.ac p.mass b).map (measurable_observe W)).trans h₁),
    h₂.trans (((J.ac b p.mass).map (measurable_observe W)).trans het₁)⟩

/-- Local equivalence after transport at arbitrary mass, using only one
isometry-invariant comparison state at b and fixed-side joint tilts. -/
theorem reference_equivalence_of_tilt (hd : UniformDensities p)
    (hex : ∃ Q, BoxLimit p Q) (hd' : UniformDensities (atMass p b))
    (hp : BoxLimit (atMass p b) P) (hi : Euclidean P)
    (hj : ∀ᶠ t : ℕ in atTop, (∃ j : ℕ, side t = 2^j) → Nonempty (JointTorus p t 0)) :
    ReferenceEquivalence p := by
  intro g h W ho hb s t T S he ht he' hs
  obtain ⟨htp,hpt⟩ := bridge_mass hd hex hd' hp hj (ho.preimage (move g h).continuous)
    (bounded_preimage g h hb) he ht
  obtain ⟨hsp,hps⟩ := bridge_mass hd hex hd' hp hj ho hb he' hs
  have e : (marginal P (move g h ⁻¹' W)).map (reindex g h W) = marginal P W := by
    rw [← marginal_act, hi]
  rw [marginal_act]
  have h₁ := htp.map (measurable_reindex g h W)
  have h₂ := hpt.map (measurable_reindex g h W)
  rw [e] at h₁ h₂
  exact ⟨h₁.trans hps, hsp.trans h₂⟩

end Ordered
end
