-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSeparateGrids
public import Ordered.Proofs.Bulk

/-! Exact lattice sites and the cubic counterterms on a physical mesh determine the full Gibbs law used by the bulk argument. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open QuarticField
open LatticeGibbs.Quartic
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b R : ℝ} {p : Parameters} {n : ℕ} {D : Finset Site}

namespace Grid

structure Window (H : Grid ν d a b) (p : Parameters) (n : ℕ) (D : Finset Site) where
  chart : Bulk.Grid n D H.mesh.bonds
  volume : ∀ i : ↥D, H.mesh.G.w (chart.node i.val) = QuarticField.mesh n ^ 3
  coupling : ∀ i : ↥D, H.mesh.k (chart.node i.val) = p.coupling
  mass : ∀ i : ↥D, H.mesh.residual (chart.node i.val) =
    Bulk.remainder p n H.mesh.graph (chart.node i.val)

namespace Window
variable {H : Grid ν d a b} (W : Window H p n D)

def model (hz : p.field = 0) : Bulk.Cubic p n D H.mesh.bonds H.mesh.graph where
  grid := W.chart
  sym := PhysicalSpin.bond_symm H.mesh.heat.hL
  nonneg := PhysicalSpin.bond_nonneg H.mesh.valid.pos H.mesh.heat.hL
  positive i := mul_pos (H.mesh.valid.pos i) (H.mesh.positive i)
  zero := hz
  volume := W.volume
  physical := W.coupling
  match_mass i := by
    change 2*(H.mesh.residual _/2) = _
    rw [W.mass i]
    ring

omit [IsFiniteMeasure ν] in
theorem law (hz : p.field = 0) :
    (W.model hz).graph.law.toMeasure = H.mesh.law := by
  rw [← H.mesh.physical_law (le_refl (1:ℝ))]
  change gibbsMeasure H.mesh.bonds 0 (Bulk.bare H.mesh.graph H.mesh.bonds)
      (PhysicalSpin.quart H.mesh.G.w H.mesh.k) =
    gibbsMeasure H.mesh.bonds 0 (PhysicalSpin.quad H.mesh.G.w H.mesh.r H.mesh.G.matrix)
      (PhysicalSpin.quart H.mesh.G.w H.mesh.k)
  rw [funext H.mesh.bare]

def restrict (c : E) (f : QuarticField.Test) (i : H.I) :=
  ∑ j : ↥D, if W.chart.node j.val = i then f (point n j.val + coord c) else 0

omit [IsFiniteMeasure ν] in
theorem restrict_smear (hz : p.field = 0) (c : E) (f : QuarticField.Test) (x : H.I → ℝ) :
    smear H.mesh.G.w (W.restrict c f) x =
      act (LinearIsometryEquiv.refl ℝ E) c ((W.model hz).graph.smears.lift x) f := by
  rw [(W.model hz).volume_eval]
  unfold smear restrict
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

def tested (c : E) {U : Set Space} (f : Fin l → ↥(regionTests U)) : Tested ν d a b l :=
  ⟨H,fun i => W.restrict c (f i).val⟩

end Window
end Grid

end Ordered.ScaleEvolution
end
