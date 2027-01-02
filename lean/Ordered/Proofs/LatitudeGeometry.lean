-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeWindowRecovery

/-! The physical Cartesian mesh and the smooth conformal product share the limit operator. Positivity, the normalizations and the law comparisons are consequences. -/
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

structure Geometry (p : Parameters) where
  d : ℝ
  h : ℝ
  k : ℝ
  metric : A.MetricData d h k
  space : metric.SpaceData
  cartesian : ScaleEvolution.Grid.Cartesian metric.measure d h k R p
  operators : ScaleEvolution.Grid.OperatorLimit cartesian.grids space.kernel
  coupling : ∀ x, Tendsto (fun i => ScaleEvolution.Grid.quartic cartesian.grids i x)
    atTop (𝓝 (metric.coupling x))
  rows : metric.Rows cartesian space
  centers : ∀ᵐ x ∂metric.measure,
    Tendsto (fun i => cartesian.centers c i x) atTop (𝓝 (A.placedPoint a c cells x))
  lower : ℕ → ℕ
  rings : ∀ j : ℕ → ℕ, (∀ i, lower i ≤ j i) → Tendsto j atTop atTop →
    Nonempty (metric.RingInput j space)

namespace Geometry
variable {A a c cells} {p : Parameters} (Y : A.Geometry a c cells p)

def joint (hp : p.coupling = lam) (hm : p.mass = mu) (hB : A.Bands cells) : A.Joint a c cells p where
  X := Coordinates
  ν := Y.metric.measure
  d := Y.d
  h := Y.h
  k := Y.k
  limit := Y.metric.continuum a c cells Y.space hB
  caps := Y.metric.caps
  bulk := Y.cartesian
  free := {
    heat := Y.operators.heat _ Y.space.measurable Y.space.half
    coupling := Converges.ae (fun i => (Y.cartesian.grids i).cells.step _)
      (ae_of_all _ Y.coupling)
    residual := Y.metric.mass_limit Y.cartesian Y.space Y.rows
      (Y.metric.region_of_centers a c cells Y.cartesian Y.centers) hp hm Y.operators Y.coupling
    tests := fun f => Y.cartesian.test_limit
      (Y.operators.heat _ Y.space.measurable Y.space.half)
      c (A.fixed 0).pos Y.centers f _ (Y.metric.target_mem a c cells hB f).coeFn_toLp }
  lower := Y.lower
  rings := fun j h hj => ⟨Y.metric.surface a c cells j Y.space hB hj (Y.rings j h hj).some⟩

theorem observations (hp : p.coupling = lam) (hm : p.mass = mu) (hB : A.Bands cells) (C : ScaleEvolution.Calculus) :
    Bulk.CommonLimits (Y.cartesian.family.sequence.placed c) (A.law a c cells hc) (annulus c R) :=
  Joint.common A a c cells hc (Y.joint hp hm hB) C

end Geometry

end Ordered.Profile.Annular.Data
end
