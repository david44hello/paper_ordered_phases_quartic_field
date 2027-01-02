-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCommonGrid

/-! Couple the increments by a single family of white readings. The squared displacement of the embedded fields costs at most the scale increment times the squared resolvent distance. -/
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
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : A → Grid ν d a b) (F : Realization G)

def field (n : A) (s t : ℝ) (z : Sample G) :=
  CellModes.lift (G n).cells (noise G n s t z)

theorem increments (n m : A) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    let D := fun z => ‖field G n s (s+h) z - field G m s (s+h) z‖^2
    Integrable D F.prob.toMeasure ∧ (∫ z, D z ∂F.prob.toMeasure) ≤
      h * ‖(G n).resolvent s - (G m).resolvent s‖^2 := by
  dsimp only [field,noise,resolvent]
  rw [← CellModes.distance _ _ (G n).mesh.valid (G m).mesh.valid (G n).ortho (G m).ortho]
  simp_rw [CellModes.noise]
  exact Overlap.second_bound (G n).orthonormal (G m).orthonormal (F.mem n) (F.mem m)
    (F.second n n) (F.second m m) (F.second n m) (G n).system (G m).system hs hh

theorem low_distance (n m : A) (hq : 0 ≤ q) :
    let D := fun z => ‖field G n 0 q z - field G m 0 q z‖^2
    Integrable D F.prob.toMeasure ∧ (∫ z, D z ∂F.prob.toMeasure) ≤
      q * ‖(G n).resolvent 0 - (G m).resolvent 0‖^2 := by
  simpa only [zero_add] using increments G F n m (le_refl (0:ℝ)) hq

end Grid

end Ordered.ScaleEvolution
end
