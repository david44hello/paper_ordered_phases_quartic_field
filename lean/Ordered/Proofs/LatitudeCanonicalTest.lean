-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeProbeMatch

/-! The common observable is the translated test on the exact Cartesian window, extended by zero in the remaining volume. It has a canonical L² representative. -/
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

open Charts Real
attribute [local instance] gridTime gridAngle gridRings

lemma representative_meas (A : Data B L hl R b D cylinder) : Measurable A.representative :=
  ((AxisCells.rep_measurable _).comp measurable_fst).prodMk
    (((AxisCells.rep_measurable _).comp measurable_snd.fst).prodMk
      ((AxisCells.rep_measurable _).comp measurable_snd.snd))

lemma placed_meas (h : A.Bands cells) : Measurable (A.placedPoint a c cells) := by
  have h₁ : Measurable (fun x : Coordinates => rise R (A.representative x).1) :=
    ((show Continuous (rise R) by unfold rise; fun_prop).measurable.comp A.representative_meas.fst)
  have h₂ : Continuous (fun x : Coordinates => (cells 0).point a c R x.1 x.2.2 x.2.1) := by
    have hm := h.continuous
    simp only [Latitude.Cells.point,Motion.Axes.rotation_apply,Motion.Axes.matrix_apply,rise]
    apply coord.continuous.comp
    fun_prop
  exact Measurable.ite (h₁ measurableSet_Ioo) (h₂.measurable.comp A.representative_meas) measurable_const

namespace MetricData
variable {A} (M : A.MetricData d h k) (hB : A.Bands cells)
include hB in
lemma target_mem (f : ↥(regionTests (annulus c R))) :
    MemLp (fun x => f.val (A.placedPoint a c cells x)) 2 M.measure := by
  obtain ⟨C,hC⟩ := f.val.hasCompactSupport.exists_bound_of_continuous f.val.contDiff.continuous
  exact MemLp.of_bound (f.val.contDiff.continuous.measurable.comp
    (A.placed_meas a c cells hB)).aestronglyMeasurable C (ae_of_all _ fun x => hC _)

def target (f : ↥(regionTests (annulus c R))) : Lp ℝ 2 M.measure :=
  (M.target_mem a c cells hB f).toLp _

theorem target_ae (f : ↥(regionTests (annulus c R))) :
    ⇑(M.target a c cells hB f) =ᵐ[M.measure] M.physicalTest a c cells f :=
  (M.target_mem a c cells hB f).coeFn_toLp.trans
    (ae_of_all _ fun x => (M.test_match a c cells f x).symm)

end MetricData

end Ordered.Profile.Annular.Data
end
