-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetricRows

/-! Identify the limits of the potential and the quartic increment row by the time stencil and the common heat approximation. -/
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

lemma potential_limit (hj : Tendsto j atTop atTop) :
    Converges M.measure (M.potential j hr) (fun x => M.factor.potential (A.metric.clock x)) := by
  have hp := A.metric.coordinate_potential M.pos M.small (times_atTop j A hj)
    A.count (angles A j)
  exact hp.congr (fun i x => (M.potential_eq j hr i x).symm) (fun _ => rfl)

variable (P : ℝ → Heat.Kernel Coordinates)

def correction (x : Coordinates) :=
  let k := fun x => A.metric.k (A.metric.profile (A.metric.clock x)) (M.factor.f (A.metric.clock x))
  let C := Heat.resolventCut (fun t => (P t).val) 0
  ∫ y, (k x - k y) * C (x,y)^3 ∂M.measure

theorem correction_limit (hj : Tendsto j atTop atTop)
    (hm : Measurable (fun x : (Coordinates × Coordinates) × ℝ => (P x.2).val x.1))
    (hs : ∀ s > 0, ((P s).mix (P s) M.measure).val = (P (s+s)).val)
    (ho : A.metric.HeatApproximation M.pos M.small A.count (angles A j) (times A j) P) :
    Converges M.measure (M.move j hr) (M.correction P) := by
  have hcont : ContinuousOn A.metric.profile (Icc 0 A.metric.period) :=
    (continuous_profile R).continuousOn
  have hu : TendstoUniformlyOn (fun _ : ℕ => A.metric.profile)
      A.metric.profile atTop (Icc 0 A.metric.period) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε
  have h := A.metric.coordinate_rows M.pos M.small A.two (times_atTop j A hj)
    P hs ho hm hcont hu (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 5)
    (fun i => A.metric.physical_bounds)
  exact (h.2.conv one_ne_zero).congr (fun i x => (M.move_eq j hr i x).symm) (fun _ => rfl)

lemma scale_sample (A : Data B L hl R b D cylinder) (hj : Tendsto j atTop atTop)
    (x : Coordinates) : Tendsto (fun i => scaleAt (A := A) j i x) atTop (𝓝 (A.metric.clock x)) :=
  A.metric.sampled_time (n' := A.count) (m' := angles A j) (times_atTop j A hj) x

theorem compose {u : ℝ → ℝ} (hc : Continuous u) (hj : Tendsto j atTop atTop) :
    Converges M.measure (fun i x => u (scaleAt (A := A) j i x))
      (fun x => u (A.metric.clock x)) := by
  refine Converges.ae (fun i => ?_) (ae_of_all _ fun x =>
    hc.continuousAt.tendsto.comp (scale_sample j A hj x))
  let Q := A.metric.partition M.pos M.small (A.count i) (angles A j i) (times A j i)
  exact Q.step (fun y => u (A.metric.instant y.1))

end MetricData

end Ordered.Profile.Annular.Data
end
