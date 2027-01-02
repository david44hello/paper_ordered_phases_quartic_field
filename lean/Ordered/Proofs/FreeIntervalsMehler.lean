-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsInnovation

/-! §22. Conditional expectation on the canonical free line. The sole
operator input is the ordinary (static) Mehler formula for the Wiener–Itô
isometry. No kernel norm or regression on path space is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

open MeridianDensity SlabTransfer MeridianDensity.Rings

section
variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure B} [IsProbabilityMeasure Q]

/-- Condition on a history by integrating the independent noise. -/
theorem condition {X : Ω → A} {Y : Ω → B} (hx : Measurable X)
    (hy : MeasurePreserving Y P Q) (h : IndepFun X Y P)
    (f : A × B → ℂ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    P[(fun ω => f (X ω,Y ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => ∫ z, f (X ω,z) ∂Q := by
  have hxy := hx.prodMk hy.measurable
  have he := h.map_prod_eq_prod_map_map hx.aemeasurable hy.measurable.aemeasurable
  rw [hy.map_eq] at he
  have hp : Integrable f ((P.map X).prod Q) := by
    rw [← he]
    exact (integrable_map_measure hf.aestronglyMeasurable hxy.aemeasurable).mpr hi
  let g := fun a => ∫ z, f (a,z) ∂Q
  have hg : StronglyMeasurable g := hf.stronglyMeasurable.integral_prod_right'
  have hj : Integrable (g ∘ X) P :=
    (integrable_map_measure hg.aestronglyMeasurable hx.aemeasurable).mp hp.integral_prod_left
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hi
    (fun _ _ _ => hj.integrableOn) ?_
    (hg.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  rintro _ ⟨s,hs,rfl⟩ _
  have hout := setIntegral_map (hs.prod MeasurableSet.univ)
    hf.aestronglyMeasurable (hxy.aemeasurable (μ := P))
  rw [he,setIntegral_prod f hp.integrableOn,Measure.restrict_univ] at hout
  have hset : (fun ω => (X ω,Y ω)) ⁻¹' (s ×ˢ (univ : Set B)) = X ⁻¹' s := by ext; simp
  rw [hset] at hout
  exact (setIntegral_map hs hg.aestronglyMeasurable hx.aemeasurable).symm.trans hout

end

variable (R : Rate) {a b : ℝ}

def average (d : ℝ) (g : H μ) (u : State) := ∫ v, g (update R d u v) ∂μ

theorem regression (h : a < b) (g : H μ) :
    law[(⇑g ∘ x R b) | past R a] =ᵐ[law] average R (b-a) g ∘ x R a := by
  let f := fun p : History × State => g (update R (b-a) (current a p.1) p.2)
  have hf : Measurable f := (Lp.stronglyMeasurable g).measurable.comp
    ((update_meas R _).comp (((current_meas a).comp measurable_fst).prodMk measurable_snd))
  have he : (fun ω => f (history R a ω, fresh R a b ω)) = ⇑g ∘ x R b := by
    funext ω
    change g (update R _ ((current a ∘ history R a) ω) _) = _
    rw [current_history,evolve R h]
    rfl
  have hi := (stationary R b).integrable_comp_of_integrable
    ((Lp.memLp g).integrable (by norm_num))
  rw [← he] at hi ⊢
  refine (condition (history_meas R a) (fresh_law R h) (independent R h) f hf hi).trans ?_
  refine ae_of_all _ fun ω => ?_
  change (∫ v, g (update R (b-a) ((current a ∘ history R a) ω) v) ∂μ) = _
  rw [current_history]
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The usual Gaussian second-quantization formula on a product of
standard normals. This concerns just two independent copies of the slice. -/
def MehlerFormula (P : Rings E) (N : Enumeration E) (J : Space E ≃ₗᵢ[ℂ] H μ) : Prop :=
  ∀ d : ℝ, ∀ hd : 0 < d, ∀ g : H μ,
    average (N.frequencies P) d g =ᵐ[μ] untwisted P J hd g

/-- The whole canonical stationary line, including the past filtration. -/
def line (P : Rings E) (N : Enumeration E) (J : Space E ≃ₗᵢ[ℂ] H μ)
    (hJ : MehlerFormula P N J) : Mehler P law μ where
  J := J
  x := x (N.frequencies P)
  stationary := stationary _
  past := past _
  sub := sub _
  mono := mono _
  adapted := adapted _
  regress a _b h g := (regression _ h g).trans
    ((stationary _ a).quasiMeasurePreserving.ae_eq_comp (hJ _ (sub_pos.mpr h) g))
  N := N
  z := eval
  meas := eval_meas
  generates := eval_generates
  modes _ hd := modes _ hd

end OU

end Ordered.MeridianApprox.FreeIntervals
end
