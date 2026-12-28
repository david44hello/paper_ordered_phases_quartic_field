-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeProbePointwise
public import Ordered.Proofs.ScaleStrongSamples

/-! After the change to the physical metric, the ring probes converge strongly to the specified physical tests. -/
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

def physicalTest (f : ↥(regionTests (annulus c R))) (x : Coordinates) :=
  let z := A.representative x
  let t := M.factor.f z.1
  A.rising a c cells f z / (t^2 * Real.sqrt t)

def sampledTest (f : ↥(regionTests (annulus c R))) (i : ℕ) (x : Coordinates) :=
  A.testVertex a c cells M.caps (M.loc i (j i) (hr i)) f (M.vertex j hr i x)

lemma sampled_eq (f : ↥(regionTests (annulus c R))) (i : ℕ) (x : Coordinates) :
    let t := M.factor.f (scaleAt (A := A) j i x)
    M.sampledTest a c cells j hr f i x =
      M.probeValue a c cells j hr f i x / (t^2 * Real.sqrt t) := by
  intro t
  let y := M.vertex j hr i x
  let w := (M.timed i (j i)).factor y
  change M.probeValue a c cells j hr f i x / (w^2 * Real.sqrt w) = _
  rw [show w = t from M.factor_eq j hr i x]

theorem sampled_limit (h : A.Bands cells) (hj : Tendsto j atTop atTop)
    (f : ↥(regionTests (annulus c R))) (x : Coordinates) :
    Tendsto (fun i => M.sampledTest a c cells j hr f i x) atTop (𝓝 (M.physicalTest a c cells f x)) := by
  have hc : Continuous M.factor.f := M.factor.continuous.pow 2
  have ht := hc.continuousAt.tendsto.comp (scale_sample j A hj x)
  have hv := M.factor.positive (A.metric.clock x)
  exact ((M.probe_limit a c cells j hr h hj f x).div ((ht.pow 2).mul ht.sqrt)
    (mul_pos (pow_pos hv _) (Real.sqrt_pos.mpr hv)).ne').congr
      (fun i => (M.sampled_eq a c cells j hr f i x).symm)

theorem sampled_bound (h : A.Bands cells) (f : ↥(regionTests (annulus c R))) :
    ∃ C, ∀ i x, |M.sampledTest a c cells j hr f i x| ≤ C := by
  obtain ⟨C,hC⟩ := M.probe_bound a c cells j hr h f
  refine ⟨C,fun i x => ?_⟩
  have ht : 1 ≤ M.factor.f (scaleAt (A := A) j i x) :=
    (A.metric.smooth_bounds M.pos M.small _).1
  have hw := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht (n := 2)) (Real.one_le_sqrt.mpr ht)
  rw [M.sampled_eq a c cells j hr,abs_div,abs_of_pos (zero_lt_one.trans_le hw)]
  exact (div_le_self (abs_nonneg _) hw).trans (hC i x)

theorem strong_test (h : A.Bands cells) (hj : Tendsto j atTop atTop)
    {P : ℝ → Coordinates × Coordinates → ℝ} (hp : ScaleEvolution.Grid.HeatLimit (M.meshes j hr) P)
    (f : ↥(regionTests (annulus c R))) (w : Lp ℝ 2 M.measure)
    (hw : ⇑w =ᵐ[M.measure] M.physicalTest a c cells f) :
    Tendsto (fun i => ScaleEvolution.CellModes.lift (M.meshes j hr i).cells
      (A.testVertex a c cells M.caps (M.loc i (j i) (hr i)) f)) atTop (𝓝 w) := by
  apply ScaleEvolution.Grid.strong_samples (M.meshes j hr) hp (M.sampled_bound a c cells j hr h f)
  filter_upwards [hw] with x hx
  rw [hx]
  exact M.sampled_limit a c cells j hr h hj f x

end MetricData

end Ordered.Profile.Annular.Data
end
