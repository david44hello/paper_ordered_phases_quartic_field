-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetricQuartic
public import Ordered.Proofs.ChartGreenRelabel

/-! Split the physical residual into the potential, the diagonal difference, the difference of unweighted cube rows and the integrable quartic increment. -/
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

lemma mass_value (A : Data B L hl R b D cylinder) (z : ℝ) :
    Ordered.Profile.Annular.d A.kernel lam mu z = A.metric.dR z := by
  unfold Ordered.Profile.Annular.d
  rw [Profile.mass_eq]
  simp only [Charts.Physical.dR,Charts.Physical.B,Charts.Physical.J,Collars.dFlat]
  ring

variable (hr : ∀ i y, |M.remnant i (j i) y| ≤ d)

abbrev atGraph (i : ℕ) := M.meshes j hr i
abbrev vertex (i : ℕ) (x : Coordinates) := (M.atGraph j hr i).cells.site x

def scaleAt (i : ℕ) (x : Coordinates) :=
  A.metric.instant (A.metric.label (A.count i) (angles A j i) (times A j i) x).1

lemma time_eq (i : ℕ) (x : Coordinates) :
    Model.timeAt (A.auxiliary i (j i)) (M.vertex j hr i x) = scaleAt (A := A) j i x := by
  let g := A.auxiliary i (j i)
  let e := Model.position A.metric g (A.count i)
  let z := A.metric.label (A.count i) (angles A j i) (times A j i) x
  exact (Model.instant_eq g A.metric rfl (e.symm z).1).symm.trans
    (congrArg (fun y => A.metric.instant y.1) (e.apply_symm_apply z))

def diagDiff (i : ℕ) (x : Coordinates) :=
  let y := M.vertex j hr i x
  let g := A.auxiliary i (j i)
  (M.atGraph j hr i).mesh.valid.C y y - ((A.fixed i).S g).v y.2 /
    (M.timed i (j i)).factor y

def cubeDiff (i : ℕ) (x : Coordinates) :=
  let y := M.vertex j hr i x
  let g := A.auxiliary i (j i)
  let H := (M.atGraph j hr i).mesh
  (A.fixed i).Jg g RingModes.unitWeight y.2.1 0 - H.G.row H.valid.C 1 y

def move (i : ℕ) (x : Coordinates) :=
  let H := (M.atGraph j hr i).mesh
  H.G.increment H.valid.C H.k (M.vertex j hr i x)

def potential (i : ℕ) (x : Coordinates) :=
  (A.spatialMesh i (j i)).pot (M.timed i (j i)).factor (M.vertex j hr i x)

lemma factor_eq (i : ℕ) (x : Coordinates) :
    (M.timed i (j i)).factor (M.vertex j hr i x) = M.factor.f (scaleAt (A := A) j i x) := by
  let g := A.auxiliary i (j i)
  let e := Model.position A.metric g (A.count i)
  let z := A.metric.label (A.count i) (angles A j i) (times A j i) x
  let y := e.symm z
  have he : Thermal.Varying.cyclicIndex g.N y.1 = z.1 := congrArg Prod.fst (e.apply_symm_apply z)
  change M.factor.f (A.metric.instant (Thermal.Varying.cyclicIndex g.N y.1)) = _
  rw [he]
  rfl

end MetricData

end Ordered.Profile.Annular.Data
end
