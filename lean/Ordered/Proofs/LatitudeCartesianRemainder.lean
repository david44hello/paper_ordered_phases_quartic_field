-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeCommonGeometry

/-! Express the exact cubic reference subtraction with the same quartic increment row that enters the ring limit. -/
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

variable {A} (M : A.MetricData d h k)
namespace MetricData

variable {p : Parameters} (U : ScaleEvolution.Grid.Cartesian M.measure d h k R p)
    (S : M.SpaceData)


def inside (i : ℕ) : Set Coordinates :=
  {x | ∃ z : ↥(U.sites i), (U.patch i).chart.node z.val = (U.grids i).cells.site x}

lemma inside_meas (i : ℕ) : MeasurableSet (M.inside U i) := by
  have he : M.inside U i =
      ⋃ z : ↥(U.sites i), {x | (U.grids i).cells.site x = (U.patch i).chart.node z.val} := by
    ext x
    simp [inside,eq_comm]
  rw [he]
  exact MeasurableSet.iUnion fun z => (U.grids i).cells.measurable _

def delta (i : ℕ) (x : Coordinates) :=
  let y := (U.grids i).cells.site x
  (U.grids i).mesh.valid.C y y - QuarticField.green (U.index i) 0

def cube (i : ℕ) (x : Coordinates) :=
  let H := (U.grids i).mesh
  QuarticField.mesh (U.index i)^3 * (∑' z : QuarticField.Site, QuarticField.green (U.index i) z ^ 3) -
    H.G.row H.valid.C 1 ((U.grids i).cells.site x)

def increment (i : ℕ) (x : Coordinates) :=
  let H := (U.grids i).mesh
  H.G.increment H.valid.C H.k ((U.grids i).cells.site x)

lemma interior_eq (i : ℕ) (x : Coordinates) (hx : x ∈ M.inside U i) :
    ScaleEvolution.Grid.mass U.grids i x =
      (p.mass + 12*p.coupling*M.delta U i x +
        96*Charts.Physical.bracket p.coupling (M.cube U i x) (M.increment U i x)) / 2 := by
  obtain ⟨z,hz⟩ := hx
  let H := (U.grids i).mesh
  let y := (U.grids i).cells.site x
  have h₁ : H.k y = p.coupling := (congrArg H.k hz.symm).trans ((U.patch i).coupling z)
  have h₂ : H.residual y = Bulk.remainder p (U.index i) H.graph y := by
    have he := (U.patch i).mass z
    rw [hz] at he
    exact he
  change H.residual y / 2 = _
  let B := QuarticField.mesh (U.index i)^3 * (∑' z : QuarticField.Site, QuarticField.green (U.index i) z ^ 3)
  have he := H.G.split_bracket H.valid.C H.k y B
  rw [h₁] at he
  change _ = (p.mass + 12*p.coupling*(H.valid.C y y-QuarticField.green (U.index i) 0) +
    96*Charts.Physical.bracket p.coupling (B-H.G.row H.valid.C 1 y) (H.G.increment H.valid.C H.k y))/2
  rw [← he,h₂]
  simp only [Bulk.remainder,ScaleEvolution.Physical.Data.graph,Mesh.scale,Scale.single,
    Mesh.row,B,mul_assoc]

def zone (A : Data B L hl R b D cylinder) := {x : Coordinates | A.metric.profile (A.metric.clock x) ∈ Ioo (8/5:ℝ) 4 ∧
  A.metric.clock x < A.metric.period/2}

def wave (A : Data B L hl R b D cylinder) (x : Coordinates) := A.metric.profile (A.metric.clock x)

def innerValue (u z w : ℝ) := (mu + 12*lam*u + 96*Charts.Physical.bracket lam z w)/2

theorem limiting_inside (x : Coordinates) (hx : x ∈ zone A) :
    M.limitingMass S.kernel S.diag S.cube x = innerValue (lam := lam) (mu := mu)
      (S.diag x - A.metric.B (wave A x) / wave A x) (S.cube x + A.metric.J (wave A x))
      (M.correction S.kernel x) := by
  let t := A.metric.clock x
  let r := wave A x
  have hp : 0 < r := Real.exp_pos _
  have ht : t < A.metric.period/2 := hx.2
  have he : r = rise R t := by
    change Real.exp (min t (A.metric.period-t) / R) = _
    rw [min_eq_left (by linarith)]
    rfl
  have hr := M.near_arc t (show rise R t ∈ Ioo (8/5:ℝ) 4 from he ▸ hx.1)
  have hv : M.factor.potential t = A.metric.V r := by
    apply A.metric.smooth_potential M.pos M.small
    exact M.active_arc t (he ▸ hx.1)
  have hf : M.factor.f t = r := hr.trans he.symm
  change A.metric.ringE r (M.factor.f t) (M.factor.potential t) (S.diag x)
    (Charts.Physical.bracket (A.metric.k r (M.factor.f t)) (S.cube x)
      (M.correction S.kernel x))/2 = _
  rw [hv,hf,A.metric.match_finite_parts hp hp,A.metric.k_physical hp,
    Charts.Physical.cubicE,div_self hp.ne',A.metric.dInf_one]
  rw [A.metric.k_physical hp]
  unfold innerValue Charts.Physical.bracket
  change (mu + 12*lam*(S.diag x - A.metric.B r / r) +
    96*(lam ^ 2 * S.cube x + lam * M.correction S.kernel x + lam ^ 2*A.metric.J r))/2 = _
  unfold r
  ring

end MetricData

end Ordered.Profile.Annular.Data
end
