-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMassConvergence

/-! A single continuous meridian determines the bulk test. The annular support already enforces the time restriction on the first arc. -/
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

structure Bands : Prop where
  continuous : Continuous (cells 0).meridian
  same : ∀ i, (cells i).meridian = (cells 0).meridian
  mass : ∀ i r, ((cells i).cell r).real univ = Charts.Latitude.weight R r
  located : ∀ i r, ∀ᵐ s ∂(cells i).cell r, s ∈ Ico 0 A.metric.latLength ∧
    AxisCells.band A.metric.latLength (A.count i) s = r
  many : Tendsto A.count atTop atTop

def representative (x : Coordinates) : Coordinates :=
  (A.metric.clock x,AxisCells.rep A.metric.latLength x.2.1,AxisCells.rep (2*Real.pi) x.2.2)

def rising (f : ↥(regionTests (annulus c R))) (x : Coordinates) :=
  (rise R x.1) ^ ((5:ℝ)/2) *
    f.val ((cells 0).point a c R x.1 x.2.2 x.2.1)

theorem rising_cont (h : A.Bands cells) (f : ↥(regionTests (annulus c R))) :
    Continuous (A.rising a c cells f) := by
  have hm := h.continuous
  have hp : Continuous (fun x : Coordinates => (cells 0).point a c R x.1 x.2.2 x.2.1) := by
    simp only [Latitude.Cells.point,Motion.Axes.rotation_apply,Motion.Axes.matrix_apply,rise]
    apply coord.continuous.comp
    fun_prop
  exact ((show Continuous (fun x : Coordinates => rise R x.1) by unfold rise; fun_prop).rpow_const
    (fun x => Or.inl (Real.exp_pos _).ne')).mul (f.val.contDiff.continuous.comp hp)

theorem rising_zero (f : ↥(regionTests (annulus c R))) (x : Coordinates)
    (ht : x.1 ∉ Ioo 0 (halfTime R)) : A.rising a c cells f x = 0 := by
  have hr := (A.fixed 0).pos
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := (f.val : QuarticField.Space → ℝ)) ?_)
  intro h
  have hy := f.property h
  change dist (coord.symm ((cells 0).point a c R x.1 x.2.2 x.2.1)) c ∈
    Ioo (19/10*R) (31/10*R) at hy
  rw [Ordered.Latitude.Cells.radius _ hr] at hy
  apply ht
  constructor
  · by_contra! he
    have h0 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg he hr.le)
    unfold rise at hy
    nlinarith [hy.1]
  · by_contra! he
    have h5 : 5 ≤ Real.exp (x.1/R) := (Real.log_le_iff_le_exp (by norm_num)).mp
      ((le_div_iff₀ hr).mpr (by rw [mul_comm]; exact he))
    unfold rise at hy
    nlinarith [hy.2]

theorem probe_integral (h : A.Bands cells) (f : ↥(regionTests (annulus c R)))
    (i : ℕ) (z : Labels (A.count i) (Collars.period R)) :
    (A.probe a c cells i f).read z = Latitude.Regular.scale (A.fixed i) z.1 *
      ∫ s, A.rising a c cells f (z.2.1.val,s,z.2.2.val) ∂(cells i).cell z.1 := by
  change (cells i).sample a c f.val (A.fixed i) z = _
  unfold Latitude.Regular.sample Latitude.Regular.localValue
  by_cases ht : z.2.1.val ∈ Ioo 0 (halfTime R)
  · rw [indicator_of_mem ht]
    simp only [rising,integral_const_mul,Latitude.Cells.ringTest,Latitude.Cells.point,h.same i]
  · rw [indicator_of_notMem ht]
    simp_rw [show ∀ s, A.rising a c cells f (z.2.1.val,s,z.2.2.val) = 0 from fun _ =>
      A.rising_zero a c cells f _ ht,integral_zero,mul_zero]

end Ordered.Profile.Annular.Data
end
