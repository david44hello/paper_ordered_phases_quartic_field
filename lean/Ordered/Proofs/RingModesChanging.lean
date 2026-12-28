-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesProfiles
public import Ordered.Proofs.LongitudeChangeLoop
public import Ordered.Proofs.ThermalCanonical

/-! At fixed rings the same line and circle field, with the actual
label distribution, yield convergence at both mass prescriptions. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Thermal

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R}

def changing (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N) : (P.firstW u P.firstLoop hn).Change where
  A i := P.varying V w (u i)
  B := P.varyingLimit V w hu
  lower := P.data.vol*V.lo
  cap := P.profileUpper V
  pos := mul_pos P.volume_pos V.positive
  grid_bound i := P.grid_budget V w (u i)
  limit_bound := P.limit_budget V w hu
  grid_mv i l := by
    let W := P.firstW u P.firstLoop hn
    have e : (W.grid l i).v =
        fun t => P.M.gridVariance (u i) l (P.data.x t.1) := funext (W.grid_data l i).v
    change Measurable (W.grid l i).v
    rw [e]
    exact (measurable_of_countable (fun j => P.M.gridVariance (u i) l
      (P.data.x j))).comp measurable_fst
  limit_mv l := by
    let W := P.firstW u P.firstLoop hn
    have e : (W.limit l).v =
        fun t => P.M.contVariance l (P.data.x t.1) := funext (W.limit_data l).v
    change Measurable (W.limit l).v
    rw [e]
    exact (measurable_of_countable (fun j => P.M.contVariance l
      (P.data.x j))).comp measurable_fst
  leading t := (V.a.cont.continuousAt.tendsto.comp (stamp_limit hu t)).const_mul _
  cubic t := P.profileGrid_limit V w hu t.1 (stamp_limit hu t)
  mass t := (V.cont.continuousAt.tendsto.comp (stamp_limit hu t)).const_mul _

variable (hu : Tendsto (fun i => (u i).m) atTop atTop) (hn : ∀ i, 2 ≤ (u i).N)

theorem varying_loop (d : GaussianSites.DegreeFour) :
    LoopLimit (P.changing V w hu hn).gridLaw (P.changing V w hu hn).law := by
  refine (P.changing V w hu hn).loop hu P.period P.uniformTime.time ?_
    P.firstLoop.increments ?_ P.first_joint d
  · intro i l _ m hl
    let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    exact P.increment (u i) (N := (u i).N) hl 1
  · intro i
    let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    exact P.grid_joint (u i) (u i).N 1

theorem varying_log (d : GaussianSites.DegreeFour) :
    Tendsto (fun i => log ((P.changing V w hu hn).gridLaw i).weight) atTop
      (𝓝 (log (P.changing V w hu hn).law.weight)) :=
  (P.varying_loop V w hu hn d).tendsto_log

end Ordered.RingModes.Model
end
