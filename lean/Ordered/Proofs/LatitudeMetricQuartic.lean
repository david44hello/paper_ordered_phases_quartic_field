-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetricHeat

/-! The physical quartic on all ring meshes converges pointwise after cell extension, even at the seam of the piecewise profile. -/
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

def coupling (x : Coordinates) :=
  A.parameters.a.k (A.metric.clock x) / M.factor.f (A.metric.clock x)

lemma at_cell (i : ℕ) (x : Coordinates) :
    let t := A.metric.instant (A.metric.label (A.count i)
      (angles A j i) (times A j i) x).1
    ScaleEvolution.Grid.quartic (M.meshes j hr) i x = A.parameters.a.k t / M.factor.f t := by
  intro t
  let g := A.auxiliary i (j i)
  let e := Model.position A.metric g (A.count i)
  let z := A.metric.label (A.count i) (angles A j i) (times A j i) x
  let y := e.symm z
  have he : Thermal.Varying.cyclicIndex g.N y.1 = z.1 :=
    congrArg Prod.fst (e.apply_symm_apply z)
  have ht : (y.1.val:ℝ)*g.e = t := by
    rw [← Model.instant_eq g A.metric rfl,he]
  change A.parameters.a.k (y.1.val*g.e) /
    M.factor.f (A.metric.instant (Thermal.Varying.cyclicIndex g.N y.1)) = _
  rw [ht,he]

theorem coupling_limit (hj : Tendsto j atTop atTop) :
    Converges M.measure (ScaleEvolution.Grid.quartic (M.meshes j hr)) M.coupling := by
  refine Converges.ae (fun i => (M.meshes j hr i).cells.step _) (ae_of_all _ fun x => ?_)
  have ht := A.metric.sampled_time (n' := A.count) (m' := angles A j) (times_atTop j A hj) x
  have hc : Continuous M.factor.f := M.factor.continuous.pow 2
  refine ((A.parameters.a.cont.continuousAt.tendsto.comp ht).div
    (hc.continuousAt.tendsto.comp ht) (M.factor.positive _).ne').congr ?_
  exact fun i => (M.at_cell j hr i x).symm

end MetricData

end Ordered.Profile.Annular.Data
end
