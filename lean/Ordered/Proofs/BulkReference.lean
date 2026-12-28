-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkLimit
public import Ordered.Proofs.TransportSobolev
public import Ordered.Proofs.Classification

/-! The two comparisons use a common fixed dyadic reference, but may
take two unrelated fine-mesh subsequences. The upper comparison with
the torus also realizes the annular law on actual distributions. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

open Ordered.Comparison Ordered.Surface

variable {p : Parameters} {K : Specification} {lo hi P Q T : State}
  {U : Set Space} {s : ℕ} {κ b R : ℝ}

/-- Realize all the given smear coordinates at once by a genuine random
distribution. Pull the density back to the Sobolev realization of T, so
no Borel image assertion about an uncountable product is necessary. -/
theorem field_law (hT : FieldLaw T) (hac : marginal Q U ≪ marginal T U) :
    ∃ S, FieldLaw S ∧ marginal S U = marginal Q U := by
  obtain ⟨ν,rfl⟩ := hT
  let f : SobolevField → Inside U := observe U ∘ Subtype.val
  have hf : Measurable f := (measurable_observe U).comp measurable_subtypeVal
  rw [marginal,marginal,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_observe U) measurable_subtypeVal] at hac
  change marginal Q U ≪ ν.toMeasure.map f at hac
  have : IsProbabilityMeasure (marginal Q U) := (Q.map (observe U)).property
  let d := (marginal Q U).rnDeriv (ν.toMeasure.map f)
  let μ := ν.toMeasure.withDensity (d ∘ f)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have he : μ.map f = marginal Q U := by
    refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq _ _ hac)
    ext A hA
    rw [withDensity_apply _ hA,setLIntegral_map hA hd hf,
      Measure.map_apply hf hA,withDensity_apply _ (hf hA)]
    rfl
  have hp : IsProbabilityMeasure μ := by
    constructor
    simpa only [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]
      using congrArg (fun ρ : Measure (Inside U) => ρ Set.univ) he
  let L : ProbabilityMeasure SobolevField := ⟨μ,hp⟩
  refine ⟨L.map Subtype.val,⟨L,rfl⟩,?_⟩
  rw [marginal,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_observe U) measurable_subtypeVal]
  exact he

/-- The cost of the outer box comparison, enlarged to side 128 R, plus
the cost of the two layers on the common torus. -/
def bound (b : ℝ) := 24*b*128^2 + b*area

theorem bound_nonneg (hb : 0 ≤ b) : 0 ≤ bound b := by
  have := area_nonneg
  unfold bound
  positivity

theorem inclusion (hR : 4 ≤ R) (hs : 64*R ≤ (side s : ℝ)) :
    annulus 0 R ⊆ inner s := by
  intro x hx
  rw [Surface.inner,Metric.mem_ball,dist_zero_right]
  change dist (coord.symm x) 0 ∈ Ioo _ _ at hx
  rw [dist_zero_right] at hx
  exact (norm_le_euclidean _).trans_lt (hx.2.trans (by linarith))

/-- Apply the cube comparison of Lemma 3.2 to a box limit. -/
theorem box_to_torus (hR : 4 ≤ R) (hs : 64*R ≤ (side s : ℝ))
    (hu : (side s : ℝ) ≤ 128*R) (hκ : 0 < κ) (ht : Cutoff p κ)
    (hb : 0 ≤ b) (hd : Surface.FixedDistance p b) (hp : BoxLimit p P) (hr : Reference p s T) :
    Dominated P T 0 R (24*b*128^2) := by
  have he := (of_boxLimit (by linarith : 8 ≤ (side s : ℝ)) hκ ht hb hd hp hr).2
  have ha : (24*b)*(side s : ℝ)^2 ≤ (24*b*128^2)*R^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
      (by positivity : 0 ≤ 24*b)).trans_eq (by ring)
  refine (shrink_bound (inclusion hR hs) he).trans ?_
  intro A
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ha)) _

/-- Translation in physical units, acting on the output coordinates. -/
def place (Q : State) (c : E) := Q.map (act (LinearIsometryEquiv.refl ℝ E) c)

theorem preimage (c : E) (R : ℝ) :
    move (LinearIsometryEquiv.refl ℝ E) c ⁻¹' annulus c R = annulus 0 R := by
  ext x
  simp [annulus,Transport.move_apply,dist_eq_norm]

theorem place_bound (c : E) (h : Dominated P Q 0 R b) :
    Dominated (place P c) (place Q c) c R b := by
  unfold Dominated place
  rw [Transport.marginal_act,Transport.marginal_act]
  refine Measure.le_iff.mpr fun A ha => ?_
  rw [smul_apply,Measure.map_apply (Transport.measurable_reindex _ _ _) ha,
    Measure.map_apply (Transport.measurable_reindex _ _ _) ha]
  have ht : marginal P (move (LinearIsometryEquiv.refl ℝ E) c ⁻¹' annulus c R) ≤
      ENNReal.ofReal (Real.exp (b*R^2)) •
        marginal Q (move (LinearIsometryEquiv.refl ℝ E) c ⁻¹' annulus c R) := by
    rw [preimage]
    exact h
  exact ht _

theorem place_hi (pub : Goel p K lo hi) (c : E) : place hi c = hi := by
  rw [place,Motion.act_refl_eq_shift]
  exact pub.plusInvariant _

/-- The [G] endpoint uses only translation invariance. For a general
DLR solution, use surjectivity in the covariance lemma. -/
theorem place_dlr (cov : Covariant p K) (c : E) (hp : DLR p K P)
    (h : ∀ S, DLR p K S → Dominated S Q 0 R b) : Dominated P (place Q c) c R b := by
  obtain ⟨S,hS,rfl⟩ := (cov (LinearIsometryEquiv.refl ℝ E) c).2 hp
  exact place_bound c (h S hS)

theorem place_cancel (Q : State) (c : E) : place (place Q (-c)) c = Q := by
  apply Subtype.ext
  change (Q.toMeasure.map (act (LinearIsometryEquiv.refl ℝ E) (-c))).map
    (act (LinearIsometryEquiv.refl ℝ E) c) = Q.toMeasure
  rw [Measure.map_map (measurable_act _ _) (measurable_act _ _)]
  have he : act (LinearIsometryEquiv.refl ℝ E) c ∘
      act (LinearIsometryEquiv.refl ℝ E) (-c) = id :=
    funext (Transport.act_inverse (LinearIsometryEquiv.refl ℝ E) c)
  rw [he,Measure.map_id]

theorem place_marginal {S : State} (c : E)
    (h : marginal S (annulus 0 R) = marginal Q (annulus 0 R)) :
    marginal (place S c) (annulus c R) = marginal (place Q c) (annulus c R) := by
  have ht : marginal S (move (LinearIsometryEquiv.refl ℝ E) c ⁻¹' annulus c R) =
      marginal Q (move (LinearIsometryEquiv.refl ℝ E) c ⁻¹' annulus c R) := by
    rw [preimage,h]
  rw [place,place,Transport.marginal_act,Transport.marginal_act,ht]

/-- A centered physical realization and domination for any box limit.
The full torus sequence converges for this one side, so there is no
requirement that the two approximations share mesh indices. -/
theorem through_reference (a : Sequence p R) (hR : 4 ≤ R)
    (hs : 64*R ≤ (side s : ℝ)) (hu : (side s : ℝ) ≤ 128*R)
    (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hr : Reference p s T) (hm : a.Moments) (hq : a.Matches Q) :
    (∃ S, FieldLaw S ∧ marginal S (annulus 0 R) = marginal Q (annulus 0 R)) ∧
    ∀ P, BoxLimit p P → Dominated P Q 0 R (bound b) := by
  obtain ⟨h₁,h₂⟩ := a.reference_bounds hR hs hκ ht hb hd hr (a.loss_tendsto hR hm) hq
  refine ⟨field_law hr.2.1 (ac_of_bound h₂),fun P hp => ?_⟩
  have hx := box_to_torus hR hs hu hκ ht hb hd hp hr
  rw [Dominated,bound,add_mul]
  exact combine_bound hx h₁

/-- The uniform radius threshold and area coefficient depend only on [G]
and the two lattice estimates. The moment constant is local to a single
fixed graph sequence and is removed before taking large radii. -/
theorem uniform_moments (pub : Goel p K lo hi) (inputs : Surface.Inputs p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ a : Sequence p R, a.Moments →
      ∀ Q, a.Matches Q →
      (∃ S, FieldLaw S ∧ marginal S (annulus 0 R) = marginal Q (annulus 0 R)) ∧
      ∀ P, DLR p K P → Dominated P Q 0 R B := by
  obtain ⟨κ,hκ,ht⟩ := inputs.tail
  obtain ⟨b,hb,hd⟩ := inputs.distance
  obtain ⟨s₀,href,_⟩ := pub.common
  refine ⟨bound b,bound_nonneg hb,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (s₀:ℝ)] with R hR hl
  obtain ⟨s,hlarge,hpow,hs,hu⟩ := dyadic_side (by linarith : 1 ≤ R) hl
  obtain ⟨T,hr⟩ := (href s hlarge hpow).exists
  intro a hm Q hq
  obtain ⟨hS,hP⟩ := through_reference a hR hs hu hκ ht hb hd hr hm hq
  exact ⟨hS,fun P hp => hP P ((pub.box P).mpr hp)⟩

end Ordered.Bulk
end
