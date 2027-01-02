-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeNativeLaw

/-! Separate the geometric data of the two charts from the Gaussian and Gibbs arguments. The heat, coefficients and tests here are unweighted by the interaction. -/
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


open ScaleEvolution.Grid

structure Continuum (ν : Measure X) (c : E) (R : ℝ) where
  P : ℝ → X × X → ℝ
  motion : ScaleEvolution.Grid.Motion ν P
  lam : X → ℝ
  mass : X → ℝ
  quartic_meas : Measurable lam
  mass_meas : Measurable mass
  test : ↥(regionTests (annulus c R)) → Lp ℝ 2 ν

structure FreeLimits (T : Continuum ν c R) (G : ℕ → ScaleEvolution.Grid ν d h k)
    (u : ∀ n, ↥(regionTests (annulus c R)) → (G n).I → ℝ) where
  heat : HeatLimit G T.P
  coupling : Charts.Converges ν (ScaleEvolution.Grid.quartic G) T.lam
  residual : Charts.Converges ν (ScaleEvolution.Grid.mass G) T.mass
  tests : ∀ f, Tendsto (fun i => ScaleEvolution.CellModes.lift (G i).cells (u i f)) atTop
    (𝓝 (T.test f))

variable {p : Parameters}

structure SurfaceLimit (T : Continuum ν c R) (H : Model.ChartCaps R lam d h k) (j : ℕ → ℕ) where
  loc : ∀ i, A.Location H ν i (j i)
  limit : FreeLimits c T (fun i => A.changedGrid H (loc i))
    (fun i => A.testVertex a c cells H (loc i))

structure Joint (p : Parameters) where
  X : Type
  [meas : MeasurableSpace X]
  ν : Measure X
  [finite : IsFiniteMeasure ν]
  d : ℝ
  h : ℝ
  k : ℝ
  limit : Continuum ν c R
  caps : Model.ChartCaps R lam d h k
  bulk : ScaleEvolution.Grid.Cartesian ν d h k R p
  free : FreeLimits c limit bulk.grids (fun i f => (bulk.patch i).restrict c f.val)
  lower : ℕ → ℕ
  rings : ∀ j : ℕ → ℕ, (∀ i, lower i ≤ j i) → Tendsto j atTop atTop →
    Nonempty (A.SurfaceLimit a c cells limit caps j)

attribute [instance] Joint.meas Joint.finite

end Ordered.Profile.Annular.Data
end
