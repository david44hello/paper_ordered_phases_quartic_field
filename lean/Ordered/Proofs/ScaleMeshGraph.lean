-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMeshBlocks
public import Ordered.Proofs.ScaleWindowEnergy
public import Ordered.Proofs.ScaleGradientUniform

/-! Construct the scale comparison on the physical mesh at arbitrary stopping scale. All heat blocks are at the fixed reference mass. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ m : ℝ}

namespace Physical
open Charts TruePair
variable {a b : ℝ}

namespace Data
variable (F : Data I d a b)

def blocks : F.graph.HeatBlocks (allowance a d) :=
  F.blocks_of_energy (fun n => Windows.energy F.valid F.heat n F.k)

def concrete (hq : 1 ≤ q) : Concrete I (allowance a d) q :=
  (F.atScale F.blocks hq).realize

theorem physical_law (hq : 1 ≤ q) : (F.concrete hq).a.model.law = F.law :=
  F.physical F.blocks

def actual (hq : 1 ≤ q) : ReferenceFamily.Geometry (F.concrete hq) a b :=
  F.geometry F.blocks hq

theorem estimates (hq : 1 ≤ q) :
    (F.concrete hq).Gradients (Concrete.polynomialCost (allowance a d))
      (Smoothing.smoothingCost (allowance a d)) :=
  (F.concrete hq).gradients (F.actual hq).equation

end Data

end Physical

end Ordered.ScaleEvolution
end
