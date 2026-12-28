-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMetricResidual

/-! Compute the transformed residual against the actual finite line subtraction, with the compact increment evaluated at the other vertex. -/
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

lemma remnant_formula (i : ℕ) (x : Coordinates) :
    let s := scaleAt (A := A) j i x
    let a := A.metric.profile s
    let f := M.factor.f s
    ScaleEvolution.Grid.mass (M.meshes j hr) i x = A.metric.ringE a f
      (M.potential j hr i x) (M.diagDiff j hr i x)
      (Charts.Physical.bracket (A.metric.k a f) (M.cubeDiff j hr i x) (M.move j hr i x)) / 2 := by
  intro s a f
  let g := A.auxiliary i (j i)
  let y := M.vertex j hr i x
  let H := (M.atGraph j hr i).mesh
  let F := M.timed i (j i)
  let V := A.parameters
  have ht : Model.timeAt g y = s := M.time_eq j hr i x
  have he : V.a.k (Model.timeAt g y) = lam*a := by
    change lam*clipped R (Model.timeAt g y) = _
    rw [clipped_eq (A.fixed i).pos _ (Model.timeRange g y),ht]
    rfl
  have hd : V.d (Model.timeAt g y) = A.metric.dR a := by
    change Ordered.Profile.Annular.d A.kernel lam mu (clipped R (Model.timeAt g y)) = _
    rw [clipped_eq (A.fixed i).pos _ (Model.timeRange g y),ht,mass_value A]
    rfl
  have hf : F.factor y = f := M.factor_eq j hr i x
  have hk : H.k y = A.metric.k a f := by
    change V.a.k (Model.timeAt g y) / F.factor y = _
    rw [he,hf]
    rfl
  let J := (A.fixed i).Jg g RingModes.unitWeight y.2.1 0
  have hm : (A.fixed i).fixedMass V false g y =
      1 - 12*(lam*a)*((A.fixed i).S g).v y.2 + 96*(lam*a)*(lam*a*J) + A.metric.dR a := by
    simp only [Model.fixedMass,Longitude.mass,Model.profileGrid,
      Bool.false_eq_true,ite_false,he,hd,J]
  unfold Charts.Physical.ringE
  rw [← hk]
  change ((M.potential j hr i x + ((A.fixed i).fixedMass V false g y-1)/(F.factor y)^2 -
    1 + 12*H.k y*H.valid.C y y - 96*H.k y*H.G.row H.valid.C H.k y)/2) =
    (M.potential j hr i x - 1 + A.metric.dR a / f^2 + 12*H.k y*(H.valid.C y y-((A.fixed i).S g).v y.2/F.factor y) +
      96*Charts.Physical.bracket (H.k y) (J-H.G.row H.valid.C 1 y)
        (H.G.increment H.valid.C H.k y))/2
  rw [← H.G.split_bracket H.valid.C H.k y J,hm,hf,hk]
  have hh : A.metric.lam = lam := rfl
  unfold Charts.Physical.k
  rw [hh]
  ring

end MetricData

end Ordered.Profile.Annular.Data
end
