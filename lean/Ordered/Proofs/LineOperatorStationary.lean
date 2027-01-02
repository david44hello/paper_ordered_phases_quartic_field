-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorModes
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.CategoryTheory.Countable

/-! Section 22. For standardized harmonics of a stationary line,
one Gaussian covariance computation supplies both endpoint laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Oscillator
open ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : Measure (X × X)} {z : ℕ → X → ℝ} {r : ℕ → ℝ}

theorem pair_gen (hz : ∀ k, Measurable (z k))
    (hgen : (⨆ k, MeasurableSpace.comap (z k) inferInstance) = m) :
    (⨆ k, MeasurableSpace.comap (z k ∘ Prod.fst) inferInstance ⊔
      MeasurableSpace.comap (z k ∘ Prod.snd) inferInstance) =
      (inferInstance : MeasurableSpace (X × X)) := by
  refine le_antisymm (iSup_le fun k => sup_le
    ((hz k).comp measurable_fst).comap_le ((hz k).comp measurable_snd).comap_le) ?_
  change MeasurableSpace.comap Prod.fst m ⊔ MeasurableSpace.comap Prod.snd m ≤ _
  refine sup_le ?_ ?_
  · conv => lhs; rw [← hgen,MeasurableSpace.comap_iSup]
    refine iSup_le fun k => le_iSup_of_le k ?_
    rw [MeasurableSpace.comap_comp]
    exact le_sup_left
  · conv => lhs; rw [← hgen,MeasurableSpace.comap_iSup]
    refine iSup_le fun k => le_iSup_of_le k ?_
    rw [MeasurableSpace.comap_comp]
    exact le_sup_right

private theorem gaussian_prod (hz : ∀ k, Measurable (z k)) (hg : IsGaussianProcess z μ) :
    IsGaussianProcess (Sum.elim (fun k => z k ∘ Prod.fst) (fun k => z k ∘ Prod.snd))
      (μ.prod μ) := by
  constructor
  intro I
  let index := Sum.elim (id : ℕ → ℕ) id
  let f := fun a : X => fun i : ↥I => z (index i.val) a
  have hf : Measurable f := Measurable.of_eval fun _ => hz _
  have h : HasGaussianLaw f μ := (hg.comp_right index).hasGaussianLaw I
  have hl : HasGaussianLaw (fun p : X × X => f p.1) (μ.prod μ) := by
    refine ⟨(hf.comp measurable_fst).aemeasurable,?_⟩
    change IsGaussian ((μ.prod μ).map (f ∘ Prod.fst))
    rw [← Measure.map_map hf measurable_fst,measurePreserving_fst.map_eq]
    exact h.isGaussian_map
  have hr : HasGaussianLaw (fun p : X × X => f p.2) (μ.prod μ) := by
    refine ⟨(hf.comp measurable_snd).aemeasurable,?_⟩
    change IsGaussian ((μ.prod μ).map (f ∘ Prod.snd))
    rw [← Measure.map_map hf measurable_snd,measurePreserving_snd.map_eq]
    exact h.isGaussian_map
  let L : ((↥I → ℝ) × (↥I → ℝ)) →L[ℝ] (↥I → ℝ) :=
    { toFun p i := if i.val.isLeft then p.1 i else p.2 i
      map_add' := by intro u v; ext i; simp; split <;> simp
      map_smul' := by intro c v; ext i; simp
      cont := by
        apply continuous_pi
        intro i
        by_cases hi : i.val.isLeft <;> simp [hi] <;> fun_prop }
  refine ((IndepFun.hasGaussianLaw hl hr (indepFun_prod hf hf)).map L).congr ?_
  refine ae_of_all _ fun p => ?_
  ext ⟨k,hk⟩
  cases k <;> rfl

/-- The stationary marginal determines the independent-endpoint
reference process. Cross covariances there vanish by product structure. -/
theorem independent_modes (hz : ∀ k, Measurable (z k))
    (hs : ρ.map Prod.fst = μ)
    (h : Modes ρ (fun k => z k ∘ Prod.fst) (fun k => z k ∘ Prod.snd) r) :
    Modes (μ.prod μ) (fun k => z k ∘ Prod.fst) (fun k => z k ∘ Prod.snd) (fun _ => 0) := by
  have hg : IsGaussianProcess z μ := by
    constructor
    intro I
    let f := fun a : X => fun i : ↥I => z i.val a
    have hf : Measurable f := Measurable.of_eval fun _ => hz _
    refine ⟨hf.aemeasurable,?_⟩
    have hh : HasGaussianLaw (f ∘ Prod.fst) ρ :=
      (h.gaussian.comp_right Sum.inl).hasGaussianLaw I
    have he : μ.map f = ρ.map (f ∘ Prod.fst) := by rw [← hs, Measure.map_map hf measurable_fst]
    exact he.symm ▸ hh.isGaussian_map
  have hm (k) : (∫ a, z k a ∂μ) = 0 := by
    rw [← hs,integral_map measurable_fst.aemeasurable (hz k).aestronglyMeasurable]
    exact h.mean₁ k
  have hc (i j) : covariance (z i) (z j) μ = if i=j then 1 else 0 := by
    rw [← hs,covariance_map (hz i).aestronglyMeasurable (hz j).aestronglyMeasurable
      measurable_fst.aemeasurable]
    exact h.xx i j
  refine ⟨gaussian_prod hz hg,fun k => ?_,fun k => ?_,fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · change (∫ p, z k p.1 ∂μ.prod μ) = 0
    rw [← integral_map measurable_fst.aemeasurable (hz k).aestronglyMeasurable,
      measurePreserving_fst.map_eq,hm]
  · change (∫ p, z k p.2 ∂μ.prod μ) = 0
    rw [← integral_map measurable_snd.aemeasurable (hz k).aestronglyMeasurable,
      measurePreserving_snd.map_eq,hm]
  · rw [← covariance_map (hz i).aestronglyMeasurable (hz j).aestronglyMeasurable
      measurable_fst.aemeasurable,measurePreserving_fst.map_eq,hc]
  · rw [← covariance_map (hz i).aestronglyMeasurable (hz j).aestronglyMeasurable
      measurable_snd.aemeasurable,measurePreserving_snd.map_eq,hc]
  · rw [ite_self]
    exact covariance_fst_snd_prod (hg.hasGaussianLaw_eval i).memLp_two
      (hg.hasGaussianLaw_eval j).memLp_two

end Oscillator
end Ordered.LineOperator
end
