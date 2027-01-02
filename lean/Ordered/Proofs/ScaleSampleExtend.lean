-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCoupled

/-! Extend eventually valid coupled inputs to a coupling by replacing the
exceptional samples with one valid sample. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open ScaleMatching

namespace Extension
variable {Ω X : Type} [MeasurableSpace Ω] [NormedAddCommGroup X]
  [MeasurableSpace X] [BorelSpace X] {γ : Measure Ω} [IsProbabilityMeasure γ]
  {w : Sample Ω X} {q b c : ℝ}

omit [BorelSpace X] [IsProbabilityMeasure γ] in
theorem extend (hsmall : 16^128*c/q < 1) (u : ℕ → Sample Ω X)
    (hi : ∀ᶠ j in atTop, Scale.CoupledInput γ q b c (u j).M (u j).V)
    (hm : TendstoInMeasure γ (fun j => (u j).M) atTop w.M)
    (hv : TendstoInMeasure γ (fun j => (u j).V) atTop w.V)
    (hy : TendstoInMeasure γ (fun j => (u j).Y) atTop w.Y) :
    ∃ v : Coupling γ q w, ∀ᶠ j in atTop, v.sample j = u j := by
  let good (p : Sample Ω X) := Scale.CoupledInput γ q b c p.M p.V
  change ∀ᶠ j in atTop, good (u j) at hi
  obtain ⟨k,hk⟩ := hi.exists
  let s (j : ℕ) := if good (u j) then u j else u k
  have hs (j : ℕ) : good (s j) := by
    unfold s
    split
    · assumption
    · exact hk
  have he : ∀ᶠ j in atTop, s j = u j := by
    filter_upwards [hi] with j hj
    simp [s,hj]
  have eq {E : Type} (f : Sample Ω X → Ω → E) :
      ∀ᶠ j in atTop, f (u j) =ᵐ[γ] f (s j) := by
    filter_upwards [he] with j hj
    exact ae_of_all _ fun ω => congrArg (fun p => f p ω) hj.symm
  exact ⟨⟨b,c,hsmall,s,hs,hm.congr' (eq Sample.M) EventuallyEq.rfl,
    hv.congr' (eq Sample.V) EventuallyEq.rfl,
    hy.congr' (eq Sample.Y) EventuallyEq.rfl⟩,he⟩

end Extension

end Ordered.ScaleEvolution
end
