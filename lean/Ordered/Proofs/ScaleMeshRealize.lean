-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMesh

/-! Construct the graph law from the volume Laplacian, residual mass and site quartics. Its heat trajectories and Gibbs measure use the same bonds. -/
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

variable (H : F.graph.HeatBlocks (allowance a d))

def pathHeat : TruePair.Block.Heat (F.reference H).model where
  H := F.G.kernel
  nonneg := F.heat.nonneg
  stochastic := F.heat.markov
  sym := F.heat.symm
  start i j h := by rw [F.heat.p_zero,ite_eq_right h]
  diff i j t := (F.heat.hasDeriv i j t).differentiableAt

def atScale (hq : 1 ≤ q) : GraphData I (allowance a d) q where
  data := F.reference H
  heat := F.pathHeat H
  start := hq

def geometry (hq : 1 ≤ q) : ReferenceFamily.Geometry (F.atScale H hq).realize a b where
  L := F.G.matrix
  bond := rfl
  heat := F.heat
  lower := F.lower
  lam := F.lam

def law := PhysicalSpin.gas F.G.w F.k F.r F.G.matrix 0 0

theorem physical : (F.reference H).model.law = F.law := by
  have hz : TruePair.Field.field F.G.w 0 = 0 := by ext i; simp [TruePair.Field.field]
  have h0 : TruePair.Interpolate.coeff (PhysicalSpin.quad F.G.w F.r F.G.matrix) F.G.w 0 =
      PhysicalSpin.quad F.G.w F.r F.G.matrix := by
    ext i
    simp [TruePair.Interpolate.coeff]
  rw [law,PhysicalSpin.gas,hz,h0]
  rfl

end Data

end Physical

end Ordered.ScaleEvolution
end
