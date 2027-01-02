-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeProbeCells

/-! A shrinking label box controls every observation in its support. The boundary of the meridian cell is harmless. -/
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

lemma angles_atTop (A : Data B L hl R b D cylinder) (hj : Tendsto j atTop atTop) :
    Tendsto (angles A j) atTop atTop :=
  tendsto_atTop_mono (fun i => show j i ≤ j i + 2 by omega) hj

lemma label_id (i : ℕ) (x : Coordinates)
    (z : Labels (A.count i) (Collars.period R))
    (hz : Model.label (A.auxiliary i (j i)) (times A j i) z = M.vertex j hr i x) :
    Model.position A.metric (A.auxiliary i (j i)) (A.count i)
        (Model.label (A.auxiliary i (j i)) (times A j i) z) =
      A.metric.label (A.count i) (angles A j i) (times A j i) x := by
  rw [hz]
  exact (Model.position A.metric (A.auxiliary i (j i)) (A.count i)).apply_symm_apply _

lemma close_labels (h : A.Bands cells) (hj : Tendsto j atTop atTop)
    (x : Coordinates) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ z : Labels (A.count i) (Collars.period R),
      Model.label (A.auxiliary i (j i)) (times A j i) z = M.vertex j hr i x →
      ∀ᵐ s ∂(cells i).cell z.1,
        dist (z.2.1.val,s,z.2.2.val) (A.representative x) < δ := by
  have ht := CellRead.nearby A.metric.period_pos (times_atTop j A hj) x.1 hδ
  have ha := CellRead.nearby (by positivity : 0 < 2*Real.pi) (angles_atTop j A hj) x.2.2 hδ
  have hb := CellRead.band_near A.metric.latLength_pos h.many x.2.1 hδ
  filter_upwards [ht,ha,hb] with i hi hi' hb'
  intro z hz
  have he := M.label_id j hr i x z hz
  have hw : z.1 = AxisCells.band A.metric.latLength (A.count i) x.2.1 :=
    congrArg (fun y => y.2.1) he
  have ho : ((Sample.bin (angles A j i) (NeZero.pos _) z.2.2).val : ZMod (angles A j i)) =
      AxisCells.tick (2*Real.pi) (angles A j i) x.2.2 := by
    have hi'' := congrArg (fun y => y.2.2) he
    change ZMod.finEquiv (angles A j i) (Sample.bin _ _ z.2.2) = _ at hi''
    refine Eq.trans ?_ hi''
    rw [← RingModes.fin_val,ZMod.natCast_zmod_val]
  filter_upwards [h.located i z.1] with s hs
  rw [representative,Prod.dist_eq,Prod.dist_eq]
  exact max_lt (hi z.2.1 (congrArg Prod.fst he))
    (max_lt (hb' s hs.1 (hs.2.trans hw)) (hi' z.2.2 ho))

end MetricData

end Ordered.Profile.Annular.Data
end
