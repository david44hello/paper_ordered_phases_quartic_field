-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingPeriod

/-! Relate the continuum log trace to an actual finite comparison,
with the test chosen before taking a subsequence of auxiliary grids. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.Profile.Annular
open Pressure Thermal RingModes

variable {R lam mu : ℝ} {B : Budget} {n : ℕ} {D : Traces}
    {K : Kernel R B} {hn : 2 ≤ n} {hl : 0 < lam}

structure Identified (K : Kernel R B) (hn : 2 ≤ n) (hl : 0 < lam) (mu : ℝ) (D : Traces) : Prop where
  constant : ∀ x, ∀ hx : x ∈ Icc (1:ℝ) 5,
    let P := profileModel K hn hl mu hx
    D.short x = Longitude.circleZ P.M.band (halfTime R) P.firstLoop.Y ∧
    D.full x = Longitude.circleZ P.M.band (2*halfTime R) P.secondLoop.Y
  varying : D.loop = trace K hn hl mu

variable (h : Identified K hn hl mu D)
include h

theorem Identified.constantTraces : ConstantTraces K hl mu D := ⟨n,hn,h.constant⟩

theorem Identified.difference_limit (hc : Longitude.GaussianSites.DegreeFour)
    {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5) :
    Tendsto (fun i => (graph K hn hl mu i).logIntegral (fun _ => x) -
      (graph K hn hl mu i).logIntegral (profile R)) atTop (𝓝 (D.logT x - log D.loop)) := by
  let P := model K hn hl mu
  let Q := profileModel K hn hl mu hx
  have hf := P.frozen_limit Q hl (d K lam mu) (fine P.pos) (steps P.pos) hc
    (x := x) (fun _ => rfl) (fun _ => rfl)
  have hv := reflected_limit K hn hl mu hc
  rw [Traces.logT,(h.constant x hx).2,h.varying]
  refine (hf.sub hv).congr fun i => ?_
  exact add_sub_add_left_eq_sub _ _ _

theorem Identified.choose (hc : Longitude.GaussianSites.DegreeFour)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 1 5)) {δ : ℝ} (hd : 0 < δ) :
    ∃ x ∈ Icc (1:ℝ) 5, ∃ᶠ j in atTop,
      D.change R < (graph K hn hl mu j).total (fun _ => x) -
        (graph K hn hl mu j).total (profile R) - contrast R p x + δ := by
  let P := model K hn hl mu
  let g := full P.pos
  let f := fun x => D.logT x - log D.loop - contrast R p x - D.change R + δ
  have ha : ContinuousOn (fun x => D.logT x - log D.loop) (Icc 1 5) :=
    D.logT_cont.sub continuousOn_const
  have hb := contrast_cont R hp
  have hf : ContinuousOn f (Icc 1 5) :=
    ((ha.sub hb).sub continuousOn_const).add continuousOn_const
  have hm : 0 < avg R f := by
    have hr := P.pos
    unfold f
    have hv : ContinuousOn (fun x => D.logT x - log D.loop - contrast R p x) (Icc 1 5) := ha.sub hb
    have hw : ContinuousOn (fun x => D.logT x - log D.loop - contrast R p x - D.change R)
        (Icc 1 5) := hv.sub continuousOn_const
    rw [avg_add hr hw continuousOn_const,
      avg_sub hr hv continuousOn_const,avg_sub hr ha hb,avg_contrast hr hp,
      avg_sub hr D.logT_cont continuousOn_const,avg_const hr,avg_const hr,avg_const hr]
    unfold Traces.change
    linarith
  let F := fun j x => (graph K hn hl mu j).logIntegral (fun _ => x) -
    (graph K hn hl mu j).logIntegral (profile R) - contrast R p x - D.change R + δ
  obtain ⟨x,hx,he⟩ := Vacuum.select P.pos hf hm F
    (fun j => P.alpha (g j) lam) (fun j => P.beta (g j) lam)
    (fun j => Vacuum.moment (g j) 2) (fun j => Vacuum.moment (g j) 3)
    (fun _ hx => (((h.difference_limit hc hx).sub_const _).sub_const _).add_const _)
    (Vacuum.moment_limit P.pos (fine_full P.pos) 2)
    (Vacuum.moment_limit P.pos (fine_full P.pos) 3)
  refine ⟨x,hx,he.mono fun j hj => ?_⟩
  rw [Ring.split,Ring.split]
  have eq := P.vacuum_diff (g j) hl (d K lam mu) x
  change (graph K hn hl mu j).vacuumSum (fun _ => x) -
      (graph K hn hl mu j).vacuumSum (profile R) = _ at eq
  unfold F at hj
  linarith only [hj,eq]

end Ordered.Profile.Annular
end
