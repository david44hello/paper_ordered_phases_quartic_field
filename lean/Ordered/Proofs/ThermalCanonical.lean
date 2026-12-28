-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeJointInput
public import Ordered.Proofs.RingModesJoint
public import Ordered.Proofs.ThermalRefinement

/-! Section 9. Thermal bound on the two Gaussian loops constructed
from the ring coefficients alone, uniformly over radius and ring
count. The remaining outside results are stated as hypotheses. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace Ordered.RingModes.Model
open Thermal Longitude

variable {n : ℕ} {b R : ℝ} {c : Uniform} {P : Model n R b}

theorem first_joint (P : Model n R b) : GaussianSites.Joint P.firstLoop.sites :=
  (Noise.brownian.ensemble P (mul_pos one_pos P.period)).joint_cut one_pos

theorem second_joint (P : Model n R b) : GaussianSites.Joint P.secondLoop.sites :=
  (Noise.brownian.ensemble P (mul_pos two_pos P.period)).joint_cut two_pos

theorem jointMoments (P : Model n R b) (u : ℕ → Grid b R) (steps : ∀ i, 2 ≤ (u i).N)
    (fine : Tendsto (fun i => (u i).m) atTop atTop) (h : GaussianSites.DegreeFour) :
    Rings.Realizes.InteractionInput (P.firstSeries u) P.firstLoop.Y ∧
      Rings.Realizes.InteractionInput (P.secondSeries u) P.secondLoop.Y := by
  let W := P.firstW u P.firstLoop steps
  let W' := P.secondW u P.secondLoop steps
  have h1 : Rings.Realizes.InteractionInput (P.firstSeries u) P.firstLoop.Y := by
    refine W.chaos fine P.period P.uniformTime.time ?_ P.firstLoop.increments
      ?_ P.firstLoop.value ?_ P.first_joint h
    · intro i l _ r hl
      let g := u i
      let _ : NeZero g.N := ⟨g.hN.ne'⟩
      exact P.increment g (N := g.N) hl 1
    · intro i
      let g := u i
      let _ : NeZero g.N := ⟨g.hN.ne'⟩
      exact ae_of_all _ (P.cutoff g g.N)
    · intro i
      let g := u i
      let _ : NeZero g.N := ⟨g.hN.ne'⟩
      exact P.grid_joint g g.N 1
  have h2 : Rings.Realizes.InteractionInput (P.secondSeries u) P.secondLoop.Y := by
    refine W'.chaos fine (mul_pos two_pos P.period) P.uniformTime.time.double
      ?_ P.secondLoop.increments ?_ P.secondLoop.value ?_ P.second_joint h
    · intro i l _ r hl
      let g := u i
      let _ : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
      exact P.increment g (N := 2*g.N) hl 2
    · intro i
      let g := u i
      let _ : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
      exact ae_of_all _ (P.cutoff g (2*g.N))
    · intro i
      let g := u i
      let _ : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
      exact P.grid_joint g (2*g.N) 2
  exact ⟨h1,h2⟩

theorem Constants.moments (q : P.Constants c) (h : GaussianSites.DegreeFour) : Moments q := by
  obtain ⟨h1,h2⟩ := P.jointMoments q.mesh q.steps q.fine h
  exact ⟨h1.grid_chaos,h2.grid_chaos,h1.limit_chaos,h2.limit_chaos⟩

theorem Constants.thermal (q : P.Constants c) (z : Geometry.Prediction)
    (d : ThermalInfo.Signed) (h : GaussianSites.DegreeFour) :
    2 * Real.log (circleZ P.M.band b P.firstLoop.Y) -
      Real.log (circleZ P.M.band (2*b) P.secondLoop.Y) ∈ Icc 0 (c.cost * 4 * π * R ^ 2) :=
  q.bound z d (q.moments h)

end Ordered.RingModes.Model
end
