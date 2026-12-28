-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetricResidual

/-! Relate the potential and the weighted cube increment on the actual finite labels to their physical product-mesh forms. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}
    {cylinder : Cylinder R} (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour)
    {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {d h k : ℝ}

open Charts
attribute [local instance] gridTime gridAngle gridRings

variable {A} (M : A.MetricData d h k) (j : ℕ → ℕ)
namespace MetricData

variable (hr : ∀ i y, |M.remnant i (j i) y| ≤ d)

abbrev ring (i : ℕ) := A.metric.ringModel M.factor (A.count i) (angles A j i) (times A j i)
abbrev label (A : Data B L hl R b D cylinder) (j : ℕ → ℕ) (i : ℕ) :=
  A.metric.label (A.count i) (angles A j i) (times A j i)

theorem potential_eq (i : ℕ) (x : Coordinates) :
    M.potential j hr i x = (M.ring j i).V (label A j i x) := by
  let e := Model.position A.metric (A.auxiliary i (j i)) (A.count i)
  have he := Model.native_relabel A.metric (A.fixed i) (A.auxiliary i (j i))
  exact (he.pot (M.ring j i).f (e.symm (label A j i x))).trans
    (congrArg (M.ring j i).V (e.apply_symm_apply _))

theorem move_eq (i : ℕ) (x : Coordinates) :
    M.move j hr i x = (M.ring j i).deltaRow A.metric
      (fun u => A.metric.profile (A.metric.instant u.1)) (label A j i x) := by
  let g := A.auxiliary i (j i)
  let e := Model.position A.metric g (A.count i)
  let H := (M.atGraph j hr i).mesh
  let r := M.ring j i
  let u := fun z : ZMod (times A j i) × Charts.Latitude.Sites (A.count i) (angles A j i) =>
    A.metric.profile (A.metric.instant z.1)
  have hk : H.k = (r.k A.metric u) ∘ e := by
    funext y
    change lam * clipped R (Model.timeAt g y) / (M.timed i (j i)).factor y =
      A.metric.k (A.metric.profile (A.metric.instant (Thermal.Varying.cyclicIndex g.N y.1)))
        ((M.timed i (j i)).factor y)
    rw [clipped_eq (A.fixed i).pos _ (Model.timeRange g y),Model.instant_eq g A.metric rfl]
    rfl
  have he := Model.changed_relabel A.metric (A.fixed i) g M.pos M.small
  change H.G.increment H.valid.C H.k (e.symm (label A j i x)) = _
  rw [hk]
  exact (he.increment H.valid r.ok (r.k A.metric u) (e.symm (label A j i x))).trans
    (congrArg (r.deltaRow A.metric u) (e.apply_symm_apply _))

end MetricData

end Ordered.Profile.Annular.Data
end
