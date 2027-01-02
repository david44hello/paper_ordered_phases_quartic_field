-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartRelabel

/-! Pass the resolvent and the cubic difference rows through relabeling by uniqueness of the finite elliptic equation. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.Charts

variable {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X] {ν : Measure X}
    {G : Mesh I} {H : Mesh J} {e : I ≃ J}

namespace Relabel
variable (r : Relabel G H e)
include r

theorem pot (f : J → ℝ) (i : I) :
    G.pot (f ∘ e) i = H.pot f (e i) := by
  have he := r.lap (fun j => √(f j)) i
  unfold Mesh.pot
  erw [he]
  rfl

theorem inverse (hg : G.Valid) (hh : H.Valid) (i j : I) :
    hg.C i j = hh.C (e i) (e j) := by
  have he : hg.iso.symm (G.delta j) = hh.iso.symm (H.delta (e j)) ∘ e := by
    apply hg.injective
    rw [hg.solve]
    let y := hh.iso.symm (H.delta (e j))
    funext k
    change G.delta j k = y (e k) + G.lap (y ∘ e) k
    rw [r.lap y k]
    have hδ : G.delta j k = H.delta (e j) (e k) := by
      simp only [Mesh.delta,Equiv.apply_eq_iff_eq,r.mass]
    exact hδ.trans (congrFun (hh.solve (H.delta (e j))) (e k)).symm
  exact congrFun he i

theorem increment (hg : G.Valid) (hh : H.Valid) (k : J → ℝ) (i : I) :
    G.increment hg.C (k ∘ e) i = H.increment hh.C k (e i) := by
  rw [Mesh.increment,Mesh.increment,← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r.mass,r.inverse hg hh]
  rfl

end Relabel

end Ordered.Charts
end
