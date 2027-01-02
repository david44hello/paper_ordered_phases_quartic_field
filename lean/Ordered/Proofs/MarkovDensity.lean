-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Markov

/-! Adjacent pair densities give a subprobability comparison on the support
of the tilted path law. No Markov property of the tilt is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Ordered.Markov
open PairEntropy

section Row

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : X × Y → ℝ}

/-- Integrating an adjacent density over the second coordinate recovers
the first marginal density. -/
theorem row_identity (hf : Measurable f) (hg : Measurable g)
    (hl : ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (g z))).fst =
      μ.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∀ᵐ x ∂μ, (∫⁻ y, ENNReal.ofReal (g (x,y)) ∂ν) = ENNReal.ofReal (f x) := by
  let k := fun z => ENNReal.ofReal (g z)
  have mk : Measurable k := hg.ennreal_ofReal
  refine (withDensity_eq_iff_of_sigmaFinite
    (mk.lintegral_prod_right (ν := ν)).aemeasurable hf.ennreal_ofReal.aemeasurable).mp ?_
  rw [← hl]
  refine Measure.ext fun A hA => ?_
  rw [withDensity_apply _ hA,Measure.fst_apply hA,withDensity_apply _ (measurable_fst hA)]
  have he : (Prod.fst : X × Y → X) ⁻¹' A = A ×ˢ univ := by ext; simp
  rw [he,setLIntegral_prod k mk.aemeasurable,Measure.restrict_univ]

theorem row_le (hf : Measurable f) (hg : Measurable g)
    (hl : ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (g z))).fst =
      μ.withDensity (fun x => ENNReal.ofReal (f x))) (hp : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, (∫⁻ y, ENNReal.ofReal (g (x,y) / f x) ∂ν) ≤ 1 := by
  filter_upwards [row_identity hf hg hl] with x hx
  rcases (hp x).eq_or_lt with h | h
  · simp [← h]
  have hm : Measurable (fun y => ENNReal.ofReal (g (x,y))) :=
    (hg.comp measurable_prodMk_left).ennreal_ofReal
  simp_rw [ENNReal.ofReal_div_of_pos h,div_eq_mul_inv]
  rw [lintegral_mul_const _ hm,hx]
  exact ENNReal.mul_inv_le_one _

end Row

theorem ofReal_prod {ι : Type} (s : Finset ι) (g : ι → ℝ) (h : ∀ i, 0 ≤ g i) :
    ENNReal.ofReal (∏ i ∈ s, g i) = ∏ i ∈ s, ENNReal.ofReal (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ENNReal.ofReal_mul (h i),ih]

variable {n : ℕ} {X : Fin (n+1) → Type} [∀ j, MeasurableSpace (X j)]
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]

/-- Relative to the independent slab bases, the Markov comparison
density integrates to at most one, even if some marginals vanish. -/
theorem chain_le (p : ∀ j, X j → ℝ) (g : ∀ i : Fin n, X i.castSucc × X i.succ → ℝ)
    (hp : ∀ j, Measurable (p j)) (hg : ∀ i, Measurable (g i))
    (hp₀ : ∀ j x, 0 ≤ p j x) (hg₀ : ∀ i x, 0 ≤ g i x)
    (hi : (∫⁻ x, ENNReal.ofReal (p 0 x) ∂μ 0) ≤ 1)
    (hl : ∀ i : Fin n, ((μ i.castSucc |>.prod (μ i.succ)).withDensity
      (fun z => ENNReal.ofReal (g i z))).fst =
        (μ i.castSucc).withDensity (fun x => ENNReal.ofReal (p i.castSucc x))) :
    (∫⁻ ω : Path X, ENNReal.ofReal (p 0 (ω 0) *
      ∏ i : Fin n, g i (ω i.castSucc, ω i.succ) / p i.castSucc (ω i.castSucc))
      ∂Measure.pi μ) ≤ 1 := by
  let w : Step X := fun i x y => ENNReal.ofReal (g i (x,y) / p i.castSucc x)
  have h (i : Fin n) : Measurable (uncurry (w i)) :=
    ((hg i).div ((hp _).comp measurable_fst)).ennreal_ofReal
  have aux (ω : Path X) :
      ENNReal.ofReal (p 0 (ω 0) *
        ∏ i : Fin n, g i (ω i.castSucc, ω i.succ) / p i.castSucc (ω i.castSucc)) =
      ENNReal.ofReal (p 0 (ω 0)) * ∏ i, w i (ω i.castSucc) (ω i.succ) := by
    rw [ENNReal.ofReal_mul (hp₀ _ _),ofReal_prod _ _ (fun i => div_nonneg (hg₀ _ _) (hp₀ _ _))]
  simp_rw [aux]
  exact markov_le μ (hp 0).ennreal_ofReal h hi
    (fun i => row_le (hp _) (hg _) (hl i) (hp₀ _))

end Ordered.Markov
end
