-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeJointLaw
public import Ordered.Proofs.RingModesPhysicalClock

/-! Use the physical coordinate box and the same smooth conformal factor at all mesh counts. -/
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
local instance gridTime {b R : ℝ} (g : Longitude.Grid b R) : NeZero g.N := ⟨g.hN.ne'⟩
local instance gridAngle {b R : ℝ} (g : Longitude.Grid b R) : NeZero g.m := ⟨g.hm.ne'⟩
local instance gridRings (i : ℕ) : NeZero (A.count i) := ⟨by have := A.two i; omega⟩

abbrev metric : Charts.Physical :=
  ⟨R,lam,mu,A.kernel.K.BR1,A.kernel.K.JR1,A.kernel.K.hR,hl⟩

structure MetricData (d h k : ℝ) where
  width : ℝ
  pos : 0 < width
  small : 20*width < A.metric.period
  heat : 8 * Real.sqrt (ScaleEvolution.Conformal.costNash
    (4*16*Charts.Latitude.spatialConstant)) ≤ h
  volume : 25^3 * (Collars.period R * (4*Real.pi*R^2)) ≤ d
  lower : 0 < k
  base : k*25 ≤ lam
  upper : lam*5 ≤ d
  energy : 25 * (Model.slope lam (Model.slopeBound A.metric pos small) ^ 2 *
    (Collars.period R * (4*Real.pi*R^2))) ≤ d

variable {A} (M : A.MetricData d h k)
namespace MetricData

abbrev factor := A.metric.smoothFactor M.width M.pos M.small
abbrev measure := A.metric.coordMeasure M.factor

def caps : Model.ChartCaps R lam d h k :=
  ⟨_,M.heat,M.volume,M.lower,M.base,M.upper,M.energy⟩

def timed (i j : ℕ) : Model.Clock (A.auxiliary i j) M.caps.L :=
  Model.physicalClock A.metric (A.auxiliary i j) M.pos M.small

def remnant (i j : ℕ) :=
  Model.physicalResidual A.kernel hl mu (A.fixed i) (A.auxiliary i j)
    (M.timed i j) (steps_full (A.fixed i).pos j)

def loc (i j : ℕ) (hres : ∀ y, |M.remnant i j y| ≤ d) : A.Location M.caps M.measure i j where
  chart := M.timed i j
  coordinates := Model.placement A.metric (A.fixed i) (A.auxiliary i j) M.pos M.small
  residual := hres

lemma embedded (i j : ℕ) (hres : ∀ y, |M.remnant i j y| ≤ d) (t : ℝ) :
    (((M.loc i j hres).coordinates).embedded t).val =
      ((A.metric.partition M.pos M.small (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N).embedded t).val :=
  Model.embedded_eq A.metric (A.fixed i) (A.auxiliary i j) M.pos M.small
    (steps_full (A.fixed i).pos j) t

end MetricData

end Ordered.Profile.Annular.Data
end
