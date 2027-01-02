-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond
public import Ordered.Proofs.PhysicalSpinHigh
public import Ordered.Proofs.TruePairLaplacian
public import Ordered.Proofs.SkeletonInputs

/-! The heat equation and free resolvent of the concrete scale path
in the thermal Markov convention. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

namespace ReferenceMarkov

/-- Agreement at nonnegative times determines the derivative even at
zero when both functions are differentiable there. -/
lemma deriv_congr_Ici {f g : ℝ → ℝ} {a b t : ℝ} (ht : 0 ≤ t)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (h : ∀ s ≥ 0, f s = g s) : HasDerivAt f b t := by
  have hw : HasDerivWithinAt f b (Ici 0) t := by
    refine hg.hasDerivWithinAt.congr ?_ (h t ht)
    intro s hs
    exact h s hs
  have hu := uniqueDiffOn_Ici (0:ℝ) t ht
  have he : a = b :=
    (hf.hasDerivWithinAt.derivWithin hu).symm.trans (hw.derivWithin hu)
  rw [← he]
  exact hf

variable {I : Type} [Fintype I] [DecidableEq I] {d q A : ℝ}
  (B : Concrete I d q) {L : I → I → ℝ}

/-- Transfer the second-variable heat equation from the transposed
kernel to the given heat kernel throughout the closed half-line. -/
theorem heat_equation (hj : Laplacian.Bonds B.a.J L B.a.ref.w)
    (hp : Thermal.MarkovHeatSemigroup B.a.ref.w L B.heat.H A) :
    HeatEquation B.heat := by
  obtain ⟨p,he,heq⟩ := Laplacian.of_markov (g := B.a.model) hj B.heat.H
    hp.p_zero hp.nonneg hp.symm hp.markov hp.hasDeriv
  refine ⟨?_,?_⟩
  · intro i j
    rw [← heq 0 le_rfl i j]
    exact he.initial i j
  · intro i j t ht
    have hd := he.evolve i j t ht
    simp only [heq t ht] at hd
    have hf := (B.heat.diff i j t).hasDerivAt.const_mul (B.a.model.w j)
    refine deriv_congr_Ici ht hf hd ?_
    intro s hs
    exact congrArg (B.a.model.w j * ·) (heq s hs i j).symm

theorem resolvent (hj : Laplacian.Bonds B.a.J L B.a.ref.w)
    (hp : Thermal.MarkovHeatSemigroup B.a.ref.w L B.heat.H A)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    B.path.C τ = Thermal.freeResolvent B.heat.H (1+τ) := by
  have hv : 0 < 1+τ := by linarith
  refine Laplacian.identify hτ B.path hj ?_
  exact Thermal.freeResolvent_eq hp hv

theorem of_markov (hj : Laplacian.Bonds B.a.J L B.a.ref.w)
    (hp : Thermal.MarkovHeatSemigroup B.a.ref.w L B.heat.H A) :
    HeatEquation B.heat ∧
      ∀ τ ≥ 1, B.path.C τ = Thermal.freeResolvent B.heat.H (1+τ) :=
  ⟨heat_equation B hj hp,fun _ hτ => resolvent B hj hp hτ⟩

end ReferenceMarkov

end Ordered.ScaleEvolution
end
