-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFreePositive
public import Ordered.Proofs.ScaleGraphModes

/-! The mode system is chosen from the mass-one covariance before any field samples or observations are specified. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

structure GraphData (I : Type) [Fintype I] (d q : ℝ) where
  data : Reference.Data I d
  heat : Heat data.model
  start : 1 ≤ q

namespace GraphData
variable (G : GraphData I d q)

theorem expansion : ∃ M : Modes (I → ℝ) I, M.Orthonormal G.data.model.w ∧
    M.kernel 0 = G.data.model.C :=
  GraphModes.exists_modes _ (FreePositive.positive G.data.model)

def realize : Concrete I d q where
  a := G.data
  heat := G.heat
  M := G.expansion.choose
  ortho := G.expansion.choose_spec.1
  massOne := G.expansion.choose_spec.2
  hq := G.start

end GraphData

end Ordered.ScaleEvolution
end
