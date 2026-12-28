-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Reading
public import Ordered.Proofs.Kernel
public import Ordered.Proofs.Quantitative
public import Ordered.Proofs.Classification
public import Ordered.Proofs.SlabGeometry

/-! Derive the common before-and-after versions on the slab. This uses
isometry invariance only of the greatest state, and transfers one equality
at a time. No extension of the finite-ball state is made. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi P : State} {F : Field → ℝ}
  {W : Set Space} {D : Domain} {H r R b : ℝ} {γ : TraceMap} {c : E} {g : O}

theorem simultaneous_prediction (pub : Goel p K lo hi)
    (hγ : ChartTrace p K D H P γ)
    (hp : conditionalLaw P D.val (exterior D.val ∩ B H) γ (K.inside D))
    (read : TraceMap) (hm : Measurable[regionSigma W] read)
    (hr : read =ᵐ[P.toMeasure] γ) (ht : read =ᵐ[hi.toMeasure] K.trace D)
    (hf : Measurable[regionSigma D.val] F) (hb : ∀ X, |F X| ≤ b) :
    ∃ f : Field → ℝ, Measurable[regionSigma W] f ∧ (∀ X, |f X| ≤ b) ∧
      f =ᵐ[P.toMeasure] P.toMeasure[F | outside H D.val] ∧
      f =ᵐ[hi.toMeasure] hi.toMeasure[F | regionSigma (exterior D.val)] := by
  obtain ⟨_,_,hk⟩ := pub.common
  have := (hk D).2.2
  obtain ⟨v,hv,hvb,rfl⟩ :=
    Kernel.exists_bounded_factor hf ((abs_nonneg _).trans (hb 0)) hb
  have he := pub.endpoints.2.1
  have hout := ((hk D).1.2.1 hi (Or.inr he.1)).2
  refine ⟨Kernel.value (K.inside D) v ∘ read,
    (Kernel.measurable_value _ hv).comp hm, fun _ => Kernel.abs_value_le _ hvb _, ?_, ?_⟩
  · exact (hr.fun_comp _).trans (Kernel.value_ae_eq_condExp hγ.1 hp hv hvb)
  · exact (ht.fun_comp _).trans (Kernel.value_ae_eq_condExp hout (he.2 D) hv hvb)

theorem rotated_version (pub : Goel p K lo hi) (he : Euclidean hi)
    (hn : NormalInside p P H) (hγ : ChartTrace p K D H P γ)
    (hp : conditionalLaw P D.val (exterior D.val ∩ B H) γ (K.inside D))
    (ho : IsOpen W) (hw : Bornology.IsBounded W) (hs : frontier D.val ⊆ W)
    (hH : closure W ⊆ B H)
    (hd : move g (c-g c) ⁻¹' D.val = D.val)
    (hd' : move g.symm (c-g.symm c) ⁻¹' D.val = D.val)
    (hW : move g (c-g c) ⁻¹' W = W)
    (hf : Measurable[regionSigma D.val] F) (hb : ∀ X, |F X| ≤ b) :
    ∃ f : Field → ℝ, Measurable[regionSigma W] f ∧ (∀ X, |f X| ≤ b) ∧
      f =ᵐ[P.toMeasure] P.toMeasure[F | outside H D.val] ∧
      f ∘ rotate c g =ᵐ[P.toMeasure] P.toMeasure[F ∘ rotate c g | outside H D.val] := by
  obtain ⟨ha,read,hm,hr,ht⟩ := common_chart pub hn hγ ho hw hs hH
  obtain ⟨f,hfm,hfb,hfP,hfT⟩ := simultaneous_prediction pub hγ hp read hm hr ht hf hb
  obtain ⟨u,hum,_,huP,huT⟩ := simultaneous_prediction pub hγ hp read hm hr ht
    (hf.comp (rotate_region hd)) (fun x => hb _)
  have preserve : MeasurePreserving (rotate c g) hi.toMeasure hi.toMeasure := by
    refine ⟨measurable_act _ _,?_⟩
    rw [← ProbabilityMeasure.toMeasure_map]
    exact congrArg ProbabilityMeasure.toMeasure (he _ _)
  have hme := hf.mono (regionSigma_le _) le_rfl
  have hiF : Integrable F hi.toMeasure := Integrable.of_bound hme.aestronglyMeasurable b
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hext : move g (c-g c) ⁻¹' exterior D.val = exterior D.val := by
    rw [← Transport.exterior_preimage,hd]
  have hext' : move g.symm (c-g.symm c) ⁻¹' exterior D.val = exterior D.val := by
    rw [← Transport.exterior_preimage,hd']
  have eq : f ∘ rotate c g =ᵐ[hi.toMeasure] u :=
    (preserve.quasiMeasurePreserving.ae_eq_comp hfT).trans
      ((rotate_prediction he hme hiF hext hext').trans huT.symm)
  exact ⟨f,hfm,hfb,hfP,(transfer_local ha (hfm.comp (rotate_region hW)) hum eq).trans huP⟩

set_option maxHeartbeats 800000 in
theorem readings_of_covariance (pub : Goel p K lo hi) (cov : Covariant p K)
    (hr₀ : 1 ≤ r) : RotationReadings p K r := by
  intro H P hp u hu _ F hf R _ hur hRH v a c hc n hn
  have hR : 0 < R := by linarith
  obtain ⟨b,hb⟩ := hf.2.1
  obtain ⟨q,hq,hf'⟩ := hf.1
  have one (j : ℕ) (hj : j ≤ n) :
      ∃ f : Field → ℝ, Measurable[regionSigma (slab c R n j)] f ∧
        (∀ X, |f X| ≤ b) ∧ f =ᵐ[P.toMeasure] prediction P F H R c n j ∧
        f ∘ rotate c (a.rotation (angle n)) =ᵐ[P.toMeasure]
          P.toMeasure[F ∘ rotate c (a.rotation (angle n)) | ringExterior H R c n j] := by
    have hρ : 0 < sphereRadius R n j := lt_of_lt_of_le (by positivity) (sphere_bounds hR hn hj).1
    let D : Domain := ⟨ball c (sphereRadius R n j),ball_domain c hρ⟩
    obtain ⟨hs,hD,hw,hbd⟩ := sphere_placement hR hn hj hc hRH
    obtain ⟨γ,hγ,hcond⟩ := hp.2 D ⟨c,_,hρ,rfl⟩ hD
    have inc : B q ⊆ D.val :=
      (preimage_mono (Metric.ball_subset_ball (by linarith : q ≤ R))).trans hs
    exact rotated_version (D := D) (W := slab c R n j) (c := c) (g := a.rotation (angle n))
      (F := F) (b := b) pub (fixed_endpoints cov pub.endpoints).2 hp.1 hγ hcond
      (isOpen_slab c R n j) hbd (slab_frontier hR hn hj) hw
      (preimage_ball c _ (sphereRadius R n j)) (preimage_ball c _ (sphereRadius R n j))
      (preimage_slab c _ R n j)
      (hf'.mono (regionSigma_mono inc) le_rfl) hb
  choose! f fm fb fP fU using one
  exact ⟨f,fun j hj => ⟨fm j hj,b,fb j hj⟩, fP, fun j hj => fU j hj.le⟩

end Ordered
end
