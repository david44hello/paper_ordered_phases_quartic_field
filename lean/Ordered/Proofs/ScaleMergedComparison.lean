-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSeparateGrids
public import Ordered.Proofs.ScalePhysicalPair

/-! Interleaving gives the common fixed-scale construction from two sequences matched only at their continuum limits. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b : ℝ} {P : ℝ → X × X → ℝ} {lam₀ m₀ : X → ℝ} {v : Fin l → Lp ℝ 2 ν}
    {α β : ℕ → ProbabilityMeasure (Fin l → ℝ)}

namespace Grid

namespace Tested
open Alternate
variable {U W : ℕ → Tested ν d a b l}

def comparison (T : Motion ν P) (hl : Measurable lam₀) (hm : Measurable m₀)
    (hU : Sequence U P lam₀ m₀ v α) (hW : Sequence W P lam₀ m₀ v β) :
    Comparison α β where
  X := X
  ν := ν
  d := d
  a := a
  b := b
  G n := (Alternate.combine U W n).graph
  P := P
  heat := alternateHeat hU.heat hW.heat
  coefficients := ⟨lam₀,m₀,hl,hm,
    measured (A := U) (B := W) (fun Q x => Q.graph.mesh.k (Q.graph.cells.site x))
      hU.quarticLimit hW.quarticLimit,
    measured (A := U) (B := W) (fun Q x => Q.graph.mesh.residual (Q.graph.cells.site x) / 2)
      hU.massLimit hW.massLimit⟩
  U n := (Alternate.combine U W n).test
  limit := v
  continuum := T
  strong i := mapped (u := U) (v := W) (fun Q => CellModes.lift Q.graph.cells (Q.test i))
    (hU.tests i) (hW.tests i)
  first := by
    refine ⟨fun n => 2*n,tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id,?_⟩
    change ∀ᶠ n in atTop, (Alternate.combine U W (2*n)).law = (α n).toMeasure
    simpa only [even] using! hU.exactLaw
  second := by
    refine ⟨fun n => 2*n+1,tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id,?_⟩
    change ∀ᶠ n in atTop, (Alternate.combine U W (2*n+1)).law = (β n).toMeasure
    simpa only [odd] using! hW.exactLaw

theorem coupled (T : Motion ν P) (hl : Measurable lam₀) (hm : Measurable m₀)
    (hU : Sequence U P lam₀ m₀ v α) (hW : Sequence W P lam₀ m₀ v β) (S : Calculus) :
    ScaleMatching.Coupled α β :=
  (comparison T hl hm hU hW).graph.coupled S

end Tested
end Grid

end Ordered.ScaleEvolution
end
