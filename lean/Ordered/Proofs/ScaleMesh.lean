-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindow
public import Ordered.Proofs.ScaleGraphData
public import Ordered.Proofs.LatitudeHeatBounds
public import Ordered.Proofs.LatitudeHeatTail

/-! Physical data of a finite graph for the stopped comparison. Bounds on the volume, coefficients and quartic energy are uniform in the mesh. -/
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

def allowance (a d : ℝ) := 4 + 8*a + d + 32*d + 100*a*d

structure Data (I : Type) [Fintype I] (d a b : ℝ) where
  G : Mesh I
  valid : G.Valid
  heat : Thermal.MarkovHeatSemigroup G.w G.matrix G.kernel a
  k : I → ℝ
  residual : I → ℝ
  lower : 0 < b
  lam : ∀ i, b ≤ k i
  upper : ∀ i, k i ≤ d
  mass : ∀ i, |residual i| ≤ d
  vol : ∑ i, G.w i ≤ d
  energy : G.energy k ≤ d

namespace Data
variable (F : Data I d a b)

def graph := F.G.scale F.valid.C F.k F.residual F.valid.C_symm
def bonds := PhysicalSpin.bond F.G.w F.G.matrix
def r := F.G.bare F.valid.C F.k F.residual

theorem positive (i : I) : 0 < F.k i := F.lower.trans_le (F.lam i)

include F in
theorem base_nonneg : 0 ≤ d :=
  (Finset.sum_nonneg (s := Finset.univ) fun i _ => (F.valid.pos i).le).trans F.vol

include F in
theorem slack : 4 ≤ allowance a d ∧ 8*a ≤ allowance a d ∧ d ≤ allowance a d ∧
    32*d ≤ allowance a d ∧ 100*a*d ≤ allowance a d := by
  have ha := F.heat.hA₀
  have hd := F.base_nonneg
  have h := mul_nonneg ha.le hd
  unfold allowance
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem bounds : F.graph.Bounds (allowance a d) := by
  have hv := F.slack.2.2.1
  refine ⟨F.base_nonneg.trans hv,fun i => (F.valid.pos i).le,F.vol.trans hv,?_,?_⟩
  · intro i
    change |F.k i| ≤ _
    rw [abs_of_pos (F.positive i)]
    exact (F.upper i).trans hv
  · intro i
    simp only [Scale.Graph.beta,Scale.Graph.D,Scale.Graph.Q,graph,Mesh.scale,
      sub_self,mul_zero,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [F.mass i,F.base_nonneg]

theorem free :
    Bulk.Pair.Resolvent F.bonds F.G.w F.valid.C := by
  have hj := PhysicalSpin.laplacian F.valid.pos F.heat.hL
  have h := Laplacian.resolvent hj (Thermal.freeResolvent_eq F.heat zero_lt_one)
  simpa only [one_mul,Mesh.Valid.free_eq F.heat F.valid] using! h

theorem bare (i : I) : PhysicalSpin.quad F.G.w F.r F.G.matrix i =
    Bulk.bare F.graph F.bonds i := by
  simp only [PhysicalSpin.quad,graph,bonds,r,Mesh.bare,Mesh.row,Mesh.scale,Bulk.bare,
    Scale.single,mul_assoc]
  ring

def reference (H : F.graph.HeatBlocks (allowance a d)) : Reference.Data I (allowance a d) where
  J := F.bonds
  sym := PhysicalSpin.bond_symm F.heat.hL
  ferro := PhysicalSpin.bond_nonneg F.valid.pos F.heat.hL
  ref := F.graph
  heat := H
  volume := F.valid.pos
  coupling := F.positive
  free := F.free
  r := PhysicalSpin.quad F.G.w F.r F.G.matrix
  l := PhysicalSpin.quart F.G.w F.k
  quadratic := F.bare
  quartic _ := rfl

end Data

end Physical

end Ordered.ScaleEvolution
end
