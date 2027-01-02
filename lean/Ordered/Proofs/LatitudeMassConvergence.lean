-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetricMotion
public import Ordered.Proofs.LatitudeRemnantFormula

/-! The two remaining free row differences suffice for convergence of the transformed residual. The singular terms always retain paired cutoffs. -/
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

variable (P : ℝ → Heat.Kernel Coordinates)

def limitingMass (D₁ D₃ : Coordinates → ℝ) (x : Coordinates) :=
  let t := A.metric.clock x
  let a := A.metric.profile t
  let f := M.factor.f t
  A.metric.ringE a f (M.factor.potential t) (D₁ x)
    (Charts.Physical.bracket (A.metric.k a f) (D₃ x) (M.correction P x)) / 2

theorem residual_limit (hj : Tendsto j atTop atTop)
    (hm : Measurable (fun x : (Coordinates × Coordinates) × ℝ => (P x.2).val x.1))
    (hs : ∀ s > 0, ((P s).mix (P s) M.measure).val = (P (s+s)).val)
    (ho : A.metric.HeatApproximation M.pos M.small A.count (angles A j) (times A j) P)
    {D₁ D₃ : Coordinates → ℝ} (h₁ : Converges M.measure (M.diagDiff j hr) D₁)
    (h₃ : Converges M.measure (M.cubeDiff j hr) D₃) :
    Converges M.measure (ScaleEvolution.Grid.mass (M.meshes j hr)) (M.limitingMass P D₁ D₃) := by
  have ha := M.compose j (u := A.metric.profile) (continuous_profile R) hj
  have hf := M.compose j (u := M.factor.f) (M.factor.continuous.pow 2) hj
  have h := A.metric.ring_limit ha hf (M.potential_limit j hr hj) h₁ h₃
    (M.correction_limit j hr P hj hm hs ho) (fun _ => Real.exp_pos _)
    (fun _ => M.factor.positive _)
  exact h.congr (fun i x => (M.remnant_formula j hr i x).symm) (fun _ => rfl)

end MetricData

end Ordered.Profile.Annular.Data
end
