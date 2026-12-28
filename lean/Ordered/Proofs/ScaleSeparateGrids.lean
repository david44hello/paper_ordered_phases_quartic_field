-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlternate
public import Ordered.Proofs.ScaleVarianceLimit

/-! A test list and a graph constitute one approximation. Alternate separate families without requiring compatible dimensions or partitions. -/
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

structure Tested (ν : Measure X) (d a b : ℝ) (l : ℕ) where
  graph : Grid ν d a b
  test : Fin l → graph.I → ℝ

namespace Tested

variable (Q : Tested ν d a b l)

def vector (x : Q.graph.I → ℝ) (i : Fin l) :=
  smear Q.graph.mesh.G.w (Q.test i) x

def law : Measure (Fin l → ℝ) := Q.graph.mesh.law.map Q.vector

structure Sequence (F : ℕ → Tested ν d a b l) (P : ℝ → X × X → ℝ)
    (lam₀ m₀ : X → ℝ) (v : Fin l → Lp ℝ 2 ν)
    (α : ℕ → ProbabilityMeasure (Fin l → ℝ)) where
  heat : HeatLimit (fun n => (F n).graph) P
  quarticLimit : Converges ν (quartic (fun n => (F n).graph)) lam₀
  massLimit : Converges ν (mass (fun n => (F n).graph)) m₀
  tests : ∀ i, Tendsto (fun n => CellModes.lift (F n).graph.cells ((F n).test i)) atTop (𝓝 (v i))
  exactLaw : ∀ᶠ n in atTop, (F n).law = (α n).toMeasure

variable {U W : ℕ → Tested ν d a b l}

open Alternate
def alternateHeat (hU : HeatLimit (fun n => (U n).graph) P)
    (hW : HeatLimit (fun n => (W n).graph) P) :
    HeatLimit (fun n => (Alternate.combine U W n).graph) P where
  D := hU.D + hW.D
  pos := add_nonneg hU.pos hW.pos
  lower := by
    refine each ?_ ?_
    · intro n
      rw [even]
      exact fun i => (hU.lower n i).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hW.pos) ((U n).graph.cells.density_pos (U n).graph.mesh.valid i).le)
    · intro n
      rw [odd]
      exact fun i => (hW.lower n i).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hU.pos) ((W n).graph.cells.density_pos (W n).graph.mesh.valid i).le)
  upper := by
    refine each ?_ ?_
    · intro n
      rw [even]
      exact fun i => (hU.upper n i).trans (le_add_of_nonneg_right hW.pos)
    · intro n
      rw [odd]
      exact fun i => (hW.upper n i).trans (le_add_of_nonneg_left hU.pos)
  densities x := mapped (u := U) (v := W)
    (fun Q => Q.graph.cells.density (Q.graph.cells.site x)) (hU.densities x) (hW.densities x)
  meas := hU.meas
  heat t ht := squared (A := U) (B := W)
    (fun Q => (Q.graph.cells.embedded t).val) (hU.heat t ht) (hW.heat t ht)

end Tested
end Grid

end Ordered.ScaleEvolution
end
