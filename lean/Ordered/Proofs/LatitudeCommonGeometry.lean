-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeCanonicalTest
public import Ordered.Proofs.ScaleOperatorHeat

/-! Use one metric volume and heat kernel on the two approximations. At the observable comparison the only remaining convergence inputs concern free objects. -/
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

structure SpaceData where
  kernel : ℝ → Charts.Heat.Kernel Coordinates
  measurable : Measurable (fun x : (Coordinates × Coordinates) × ℝ => (kernel x.2).val x.1)
  half : ∀ s > 0, ((kernel s).mix (kernel s) M.measure).val = (kernel (s+s)).val
  motion : ScaleEvolution.Grid.Motion M.measure (fun t => (kernel t).val)
  diag : Coordinates → ℝ
  cube : Coordinates → ℝ
  meas_coupling : Measurable M.coupling
  meas_mass : Measurable (M.limitingMass kernel diag cube)

variable (S : M.SpaceData) (hB : A.Bands cells)

def continuum : Continuum M.measure c R where
  P t := (S.kernel t).val
  motion := S.motion
  lam := M.coupling
  mass := M.limitingMass S.kernel S.diag S.cube
  quartic_meas := S.meas_coupling
  mass_meas := S.meas_mass
  test := M.target a c cells hB

structure RingInput where
  bound : ∀ i y, |M.remnant i (j i) y| ≤ d
  operators : A.metric.HeatApproximation M.pos M.small A.count (angles A j) (times A j) S.kernel
  diagonal : Converges M.measure (M.diagDiff j bound) S.diag
  cube : Converges M.measure (M.cubeDiff j bound) S.cube


def surface (hj : Tendsto j atTop atTop) (H : M.RingInput j S) :
    A.SurfaceLimit a c cells (M.continuum a c cells S hB) M.caps j where
  loc i := M.loc i (j i) (H.bound i)
  limit := {
    heat := M.kernelLimit j H.bound S.kernel hj S.measurable S.half H.operators
    coupling := M.coupling_limit j H.bound hj
    residual := M.residual_limit j H.bound S.kernel hj S.measurable S.half H.operators
      H.diagonal H.cube
    tests := fun f => M.strong_test a c cells j H.bound hB hj
      (M.kernelLimit j H.bound S.kernel hj S.measurable S.half H.operators)
      f _ (M.target_ae a c cells hB f) }

end MetricData

end Ordered.Profile.Annular.Data
end
