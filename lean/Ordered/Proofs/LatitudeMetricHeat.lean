-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetric

/-! Derive the density bounds, convergence and the positive-time heat limits for the physical ring sequence from convergence of the operators at positive time. -/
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

abbrev angles (A : Data B L hl R b D cylinder) (j : ℕ → ℕ) (i : ℕ) := (A.auxiliary i (j i)).m
abbrev times (A : Data B L hl R b D cylinder) (j : ℕ → ℕ) (i : ℕ) := (A.auxiliary i (j i)).N

theorem times_atTop (A : Data B L hl R b D cylinder) (hj : Tendsto j atTop atTop) :
    Tendsto (times A j) atTop atTop := by
  refine tendsto_atTop_mono (fun i => ?_) hj
  change j i ≤ 2*(j i+2)
  omega

variable (hr : ∀ i y, |M.remnant i (j i) y| ≤ d)

abbrev meshes (i : ℕ) := A.changedGrid M.caps (M.loc i (j i) (hr i))

lemma cell_density (i : ℕ) (x : Coordinates) :
    (M.meshes j hr i).cells.density ((M.meshes j hr i).cells.site x) =
      (A.metric.partition M.pos M.small (A.count i) (angles A j i) (times A j i)).density
        (A.metric.label (A.count i) (angles A j i) (times A j i) x) := by
  let e := Model.position A.metric (A.auxiliary i (j i)) (A.count i)
  let Q := A.metric.partition M.pos M.small (A.count i) (angles A j i) (times A j i)
  exact congrArg Q.density (e.apply_symm_apply (Q.site x))

variable (P : ℝ → Heat.Kernel Coordinates)

def kernelLimit (hj : Tendsto j atTop atTop)
    (hm : Measurable (fun x : (Coordinates × Coordinates) × ℝ => (P x.2).val x.1))
    (hs : ∀ s > 0, ((P s).mix (P s) M.measure).val = (P (s+s)).val)
    (ho : A.metric.HeatApproximation M.pos M.small A.count (angles A j) (times A j) P) :
    ScaleEvolution.Grid.HeatLimit (M.meshes j hr) (fun t => (P t).val) where
  D := 25^3
  pos := by positivity
  lower i y := (A.metric.partition_bounds M.pos M.small
    (Model.position A.metric (A.auxiliary i (j i)) (A.count i) y)).1
  upper i y := by
    have h := (A.metric.partition_bounds M.pos M.small
      (Model.position A.metric (A.auxiliary i (j i)) (A.count i) y)).2
    exact Real.sqrt_le_iff.mpr ⟨by positivity,h.trans (by norm_num)⟩
  densities x := (A.metric.partition_density M.pos M.small (n' := A.count)
    (m' := angles A j) (times_atTop j A hj) x).congr
      (fun i => (M.cell_density j hr i x).symm)
  meas := hm
  heat t ht := by
    have he := (A.metric.coordinate_heat M.pos M.small (m := angles A j) A.two
      (times_atTop j A hj) P hs ho t ht).1
    have h : (fun i => ((M.meshes j hr i).cells.embedded t).val) =
        (fun i => ((A.metric.partition M.pos M.small (A.count i)
          (angles A j i) (times A j i)).embedded t).val) :=
      funext fun i => M.embedded i (j i) (hr i) t
    rw [h]
    exact he

end MetricData

end Ordered.Profile.Annular.Data
end
