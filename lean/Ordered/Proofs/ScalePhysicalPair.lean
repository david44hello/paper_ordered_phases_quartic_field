-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleThirdLimit
public import Ordered.Proofs.ScaleConstructProbe

/-! The geometric comparison can be posed on a single sequence containing both families, with both scale observables evaluated on the constructed white noise. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open ScaleMatching

structure Comparison (α β : ℕ → ProbabilityMeasure (Fin l → ℝ)) where
  X : Type
  [meas : MeasurableSpace X]
  ν : Measure X
  [fin : IsFiniteMeasure ν]
  d : ℝ
  a : ℝ
  b : ℝ
  G : ℕ → Grid ν d a b
  P : ℝ → X × X → ℝ
  heat : Grid.HeatLimit G P
  coefficients : Grid.Coefficients G
  U : ∀ n, Fin l → (G n).I → ℝ
  limit : Fin l → Lp ℝ 2 ν
  strong : ∀ i, Tendsto (fun n => CellModes.lift (G n).cells (U n i)) atTop (𝓝 (limit i))
  continuum : Grid.Motion ν P
  first : Grid.Observed G U α
  second : Grid.Observed G U β

attribute [instance] Comparison.meas Comparison.fin

namespace Comparison
variable {α β : ℕ → ProbabilityMeasure (Fin l → ℝ)} (C : Comparison α β)

include C in
theorem graph : GraphPair α β :=
  Grid.pair C.G (Grid.joint C.G) C.heat C.limit C.strong
    (Grid.approximation C.G C.heat C.continuum C.strong C.first)
    (Grid.approximation C.G C.heat C.continuum C.strong C.second)
    (Eventually.of_forall fun _ hq =>
      ⟨Grid.cutoff_limit C.G (Grid.joint C.G) C.heat hq,
       Grid.centered_limit C.G (Grid.joint C.G) C.heat C.coefficients hq
         (Grid.r_limit C.G (Grid.joint C.G) C.heat C.coefficients hq).hasLimit
         (Grid.s_limit C.G (Grid.joint C.G) C.heat C.coefficients hq).hasLimit⟩)

end Comparison

def MeshPair (α β : ℕ → ProbabilityMeasure (Fin l → ℝ)) : Prop :=
  Nonempty (Comparison α β)

theorem MeshPair.coupled {α β : ℕ → ProbabilityMeasure (Fin l → ℝ)}
    (h : MeshPair α β) (T : Calculus) : Coupled α β := by
  exact h.some.graph.coupled T

end Ordered.ScaleEvolution
end
