-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatApplication

/-! Relabel finite meshes, preserving heat kernels and their isometric embeddings. Diagonal conductances make no contribution. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.Charts

variable {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X] {ν : Measure X}
    {G : Mesh I} {H : Mesh J} {e : I ≃ J}

structure Relabel (G : Mesh I) (H : Mesh J) (e : I ≃ J) : Prop where
  mass : ∀ i, G.w i = H.w (e i)
  off : ∀ i j, i ≠ j → G.c i j = H.c (e i) (e j)

namespace Relabel
variable (r : Relabel G H e)
include r

omit [Fintype I] [Fintype J] in
theorem change (f : J → ℝ) : Relabel (G.change (f ∘ e)) (H.change f) e where
  mass i := by simp [Mesh.change,r.mass]
  off i j hij := by simp [Mesh.change,r.off i j hij]

theorem lap (x : J → ℝ) (i : I) : G.lap (x ∘ e) i = H.lap x (e i) := by
  rw [Mesh.lap,Mesh.lap,r.mass,← e.sum_comp]
  refine congrArg (· / H.w (e i)) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases he : i = j
  · simp [he]
  · rw [r.off i j he]; rfl

theorem kernel (hg : G.Valid) (t : ℝ) (i j : I) :
    G.kernel t i j = H.kernel t (e i) (e j) := by
  let y := fun s => H.flow s (H.delta (e i)) ∘ e
  have hi : y 0 = G.delta i := by
    funext k
    change H.kernel 0 (e i) (e k) = G.delta i k
    rw [H.kernel_zero,Equiv.apply_eq_iff_eq,← r.mass,← G.kernel_zero,Mesh.kernel,G.flow_zero]
  have hd (s : ℝ) (k : I) : HasDerivAt (fun t => y t k) (-G.lap (y s) k) s := by
    unfold y
    rw [r.lap]
    exact H.flow_deriv _ _ _
  exact (hg.flow_unique y hd t j).trans (congrArg (fun u => G.flow t u j) hi) |>.symm

omit [Fintype I] [Fintype J] in
def cells (Q : Cells ν H) : Cells ν G where
  site x := e.symm (Q.site x)
  density i := Q.density (e i)
  measurable i := by
    simp only [Equiv.symm_apply_eq]
    exact Q.measurable _
  mass i := by
    simp only [Equiv.symm_apply_eq,r.mass,Q.mass]

theorem embedded (hg : G.Valid) (Q : Cells ν H) (t : ℝ) :
    ((r.cells Q).embedded t).val = (Q.embedded t).val := by
  funext x
  simp only [Cells.embedded,Cells.siteKernel,cells,r.kernel hg,Equiv.apply_symm_apply]

end Relabel

end Ordered.Charts
end
