-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeFreeLimits

/-! For every list of smear tests use the same physical meshes. Interleaving proves the interacting comparison on every sufficiently fine diagonal. -/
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


open ScaleEvolution.Grid
variable {p : Parameters} (J : A.Joint a c cells p)

theorem Joint.diagonals :
    A.Diagonals a c cells hc (J.bulk.family.sequence.placed c) := by
  refine ⟨J.lower,fun j hlow hj l f => ?_⟩
  obtain ⟨S⟩ := J.rings j hlow hj
  let U := J.bulk.tests c f
  let W := fun i => A.tested a c cells J.caps (S.loc i) f
  let T := J.limit
  have hU : Tested.Sequence U T.P T.lam T.mass (T.test ∘ f)
      (fun i => Bulk.vector (J.bulk.family.sequence.placed c i) f) :=
    ⟨J.free.heat,J.free.coupling,J.free.residual,fun r => J.free.tests (f r),
      Eventually.of_forall (J.bulk.exact_law c f)⟩
  have hW : Tested.Sequence W T.P T.lam T.mass (T.test ∘ f)
      (fun i => Bulk.vector (A.sampled a c cells hc i (j i)) f) :=
    ⟨S.limit.heat,S.limit.coupling,S.limit.residual,fun r => S.limit.tests (f r),
      Eventually.of_forall fun i => A.tested_law a c cells hc J.caps (S.loc i) f⟩
  exact ⟨Tested.comparison T.motion T.quartic_meas T.mass_meas hU hW⟩

theorem Joint.common (C : ScaleEvolution.Calculus) :
    Bulk.CommonLimits (J.bulk.family.sequence.placed c) (A.law a c cells hc) (annulus c R) :=
  (A.refined a c cells hc (Joint.diagonals A a c cells hc J) C).limits

end Ordered.Profile.Annular.Data
end
