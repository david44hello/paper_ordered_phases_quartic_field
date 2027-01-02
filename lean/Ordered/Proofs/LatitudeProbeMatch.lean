-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeProbeStrong
public import Ordered.Proofs.ScaleCartesianPosition

/-! In the observation window the physical factor is exactly the rising radius. This identifies the target test and cancels its field and volume weights. -/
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

def placedPoint (x : Coordinates) :=
  let z := A.representative x
  if rise R z.1 ∈ Ioo (8/5:ℝ) 4 then (cells 0).point a c R z.1 z.2.2 z.2.1 else coord c

namespace MetricData
variable {A} (M : A.MetricData d h k)

lemma active_arc (t : ℝ) (ht : rise R t ∈ Ioo (8/5:ℝ) 4) :
    t ∈ A.metric.arcs M.width := by
  have hr := A.metric.radius_pos
  change 0 < R at hr
  have hs : 20*M.width < 2*(R*log 5) := M.small
  have he : exp (M.width/R) < 6/5 := by
    by_contra! hh
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/5) hh 10
    rw [← Real.exp_natCast_mul] at hv
    have hk : (10:ℝ) * (M.width/R) < log 5 := by
      rw [← mul_div_assoc,div_lt_iff₀ hr]
      linarith
    have hu := Real.exp_lt_exp.mpr hk
    rw [Real.exp_log (by norm_num : (0:ℝ)<5)] at hu
    norm_num at hv
    linarith
  have hlo : M.width < t := by
    apply (div_lt_div_iff_of_pos_right hr).mp
    exact exp_lt_exp.mp (he.trans (lt_trans (by norm_num) ht.1))
  have hhi : t+M.width < R*log 5 := by
    rw [mul_comm,← div_lt_iff₀ hr,add_div]
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log (by norm_num : (0:ℝ)<5),exp_add]
    have hb : exp (t/R) < 4 := ht.2
    nlinarith [exp_pos (M.width/R)]
  have hw : t ∈ A.metric.arcs M.width := by
    left
    change t ∈ Ioo M.width (2*(R*log 5)/2-M.width)
    exact ⟨hlo,by linarith⟩
  exact hw

lemma near_arc (t : ℝ) (ht : rise R t ∈ Ioo (8/5:ℝ) 4) :
    M.factor.f t = rise R t := by
  have hw := M.active_arc t ht
  have hhi : t+M.width < R*log 5 := by
    have hh : t < R*log 5 := by
      have hp : 0 < R := (A.fixed 0).pos
      rw [mul_comm,← div_lt_iff₀ hp,← Real.exp_lt_exp,Real.exp_log (by norm_num : (0:ℝ)<5)]
      exact ht.2.trans (by norm_num)
    change t ∈ Ioo M.width (2*(R*log 5)/2-M.width) ∪
      Ioo (2*(R*log 5)/2+M.width) (2*(R*log 5)-M.width) at hw
    rcases hw with h|h <;> linarith [h.1,h.2,M.pos]
  rw [factor,A.metric.smooth_exact M.pos M.small hw]
  change exp (min t (2*(R*log 5)-t)/R) = _
  rw [min_eq_left (by linarith [M.pos])]
  rfl

theorem test_match (f : ↥(regionTests (annulus c R))) (x : Coordinates) :
    M.physicalTest a c cells f x = f.val (A.placedPoint a c cells x) := by
  let z := A.representative x
  let y := (cells 0).point a c R z.1 z.2.2 z.2.1
  let r := rise R z.1
  have hr := (A.fixed 0).pos
  change r ^ ((5:ℝ)/2) * f.val y / (M.factor.f z.1 ^ 2 * √(M.factor.f z.1)) =
    f.val (if r ∈ Ioo (8/5:ℝ) 4 then y else coord c)
  by_cases h : r ∈ Ioo (8/5:ℝ) 4
  · rw [ite_eq_left h,M.near_arc z.1 h]
    have hp : 0 < r := exp_pos _
    have he : r^((5:ℝ)/2) = r^2 * √r := by
      rw [Real.sqrt_eq_rpow,show (5:ℝ)/2 = ((2:ℕ):ℝ) + 1/2 by norm_num,
        Real.rpow_add hp,Real.rpow_natCast]
    rw [he]
    exact mul_div_cancel_left₀ _ (by positivity : r^2 * √r ≠ 0)
  · have hz : f.val y = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f := (f.val : QuarticField.Space → ℝ))
      intro hy
      have hv := f.property hy
      change dist (coord.symm y) c ∈ Ioo (19/10*R) (31/10*R) at hv
      rw [show dist (coord.symm y) c = R*r from
        (cells 0).radius hr a z.1 z.2.2 z.2.1] at hv
      exact h ⟨by nlinarith [hv.1],by nlinarith [hv.2]⟩
    rw [ite_eq_right h,hz,ScaleEvolution.Grid.Window.center_zero f hr,mul_zero,zero_div]

end MetricData

end Ordered.Profile.Annular.Data
end
