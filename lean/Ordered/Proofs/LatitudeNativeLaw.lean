-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRefinement
public import Ordered.Proofs.RingModesChangedMesh
public import Ordered.Proofs.ScaleCartesianFamily
public import Ordered.Proofs.ScaleMergedComparison

/-! Read the tested physical configurations in their original coordinates. Transform the ring measure, the site tests and both interaction coefficients to the same physical metric. -/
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


local instance grid_ne {b R : ℝ} (g : Longitude.Grid b R) : NeZero g.N := ⟨g.hN.ne'⟩

abbrev parameters := variableMass A.kernel hl mu
abbrev auxiliary (i j : ℕ) := full (A.fixed i).pos j

def spatialMesh (i j : ℕ) := (A.fixed i).native (A.auxiliary i j)

variable (H : Model.ChartCaps R lam d h k)
    {i j l : ℕ}

structure Location (ν : Measure X) (i j : ℕ) where
  chart : Model.Clock (A.auxiliary i j) H.L
  coordinates : Charts.Cells ν ((A.spatialMesh i j).change chart.factor)
  residual : ∀ y, |Model.physicalResidual A.kernel hl mu (A.fixed i) (A.auxiliary i j)
    chart (steps_full (A.fixed i).pos j) y| ≤ d

variable (Q : A.Location H ν i j)

abbrev transformed :=
  Model.changed A.kernel hl mu (A.fixed i) (A.auxiliary i j)
    (steps_full (A.fixed i).pos j) H Q.chart Q.residual

def changedGrid : ScaleEvolution.Grid ν d h k where
  I := Model.IndexAt (A.count i) (A.auxiliary i j)
  mesh := (A.transformed H Q).data
  cells := Q.coordinates

def testVertex (f : ↥(regionTests (annulus c R))) :=
  ScaleEvolution.Conformal.test Q.chart.factor
    ((A.fixed i).probeVector (A.auxiliary i j) (A.probe a c cells i f))

def tested (f : Fin l → ↥(regionTests (annulus c R))) : ScaleEvolution.Grid.Tested ν d h k l :=
  ⟨A.changedGrid H Q,fun r => A.testVertex a c cells H Q (f r)⟩

omit [IsFiniteMeasure ν] in
theorem tested_law (f : Fin l → ↥(regionTests (annulus c R))) :
    (A.tested a c cells H Q f).law = (Bulk.vector (A.sampled a c cells hc i j) f).toMeasure := by
  let g := A.auxiliary i j
  let p := A.probe a c cells i
  let u := fun r => (A.fixed i).probeVector g (p (f r))
  refine Eq.trans ((A.transformed H Q).observed u) ?_
  erw [(A.fixed i).native_gas A.parameters false g (steps_full (A.fixed i).pos j)
    (Model.period_one A.kernel.K.hR)]
  exact (A.fixed i).vector_law A.parameters false (fine_full (A.fixed i).pos)
    (steps_full (A.fixed i).pos) p hc (Model.period_one A.kernel.K.hR) j f

end Ordered.Profile.Annular.Data
end
