-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeLabelControl
public import Ordered.Proofs.LatitudeProbeAverage

/-! The original cylinder reading converges at every representative. The proof uses continuity on the physical coordinates and the exact two normalization factors. -/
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

def probeValue (f : ↥(regionTests (annulus c R))) (i : ℕ) (x : Coordinates) :=
  (A.fixed i).probeVector (A.auxiliary i (j i)) (A.probe a c cells i f) (M.vertex j hr i x)

theorem probe_limit (h : A.Bands cells) (hj : Tendsto j atTop atTop)
    (f : ↥(regionTests (annulus c R))) (x : Coordinates) :
    Tendsto (fun i => M.probeValue a c cells j hr f i x) atTop
      (𝓝 (A.rising a c cells f (A.representative x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((A.rising_cont a c cells h f).continuousAt (x := A.representative x)) (ε/2) (half_pos hε)
  filter_upwards [M.close_labels cells j hr h hj x hδ] with i hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (test_error (A.fixed i) (A.auxiliary i (j i))
    (A.probe a c cells i f) (M.vertex j hr i x) ?_) (half_lt_self hε)
  intro z hz
  refine A.probe_error a c cells h f i z ?_
  filter_upwards [hi z hz] with s hs
  exact (Real.dist_eq _ _).ge.trans (hc hs).le

theorem probe_bound (h : A.Bands cells) (f : ↥(regionTests (annulus c R))) :
    ∃ C, ∀ i x, |M.probeValue a c cells j hr f i x| ≤ C := by
  obtain ⟨C,hC⟩ := f.val.hasCompactSupport.exists_bound_of_continuous f.val.contDiff.continuous
  refine ⟨max 0 (5^((5:ℝ)/2)*C),fun i x => ?_⟩
  rw [← sub_zero (M.probeValue a c cells j hr f i x)]
  refine test_error (A.fixed i) (A.auxiliary i (j i)) (A.probe a c cells i f)
    (M.vertex j hr i x) (fun z _ => A.probe_error a c cells h f i z ?_)
  refine ae_of_all _ fun s => ?_
  let y : Coordinates := (z.2.1.val,s,z.2.2.val)
  rw [sub_zero]
  by_cases hy : y.1 ∈ Ioo 0 (halfTime R)
  · have ht := rise_mem (A.fixed i).pos (Ioo_subset_Icc_self hy)
    have hr := zero_le_one.trans ht.1
    change |A.rising a c cells f y| ≤ _
    rw [rising,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr _),← Real.norm_eq_abs]
    exact le_max_of_le_right (mul_le_mul (Real.rpow_le_rpow hr ht.2 (by norm_num))
      (hC _) (norm_nonneg _) (by positivity))
  · rw [A.rising_zero a c cells f y hy,abs_zero]
    exact le_max_left _ _

end MetricData

end Ordered.Profile.Annular.Data
end
