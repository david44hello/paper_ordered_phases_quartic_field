-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesProfileStep
public import Ordered.Proofs.RingModesNativeMesh

/-! The native finite meshes meet the time-energy and volume hypotheses with constants independent of all three mesh counts. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

open Profile.Annular Pressure ScaleEvolution

variable (g : Grid b R) [NeZero g.N]

theorem native_energy {L : ℝ}
    (he : ∀ i : Fin g.N, |V.a.k (i.val*g.e) - V.a.k ((tick g.N i).val*g.e)| ≤ L*g.e) :
    (P.native g).energy (coefficient V g) ≤ L^2 * P.data.vol := by
  let Z := P.space g (le_refl spatialConstant)
  let G := Physical.meshOf (P.S g).weight (P.spatialLap g)
  have hv : G.Valid := Physical.mesh_valid Z.heat.hw Z.heat.hLx
  let k := fun i : Fin g.N => V.a.k (i.val*g.e)
  rw [← P.native_total g]
  change (timeMesh (P.S g).weight (P.spatialLap g) g.N g.e).energy (fun x => k x.1) ≤ _
  rw [time_energy_eq _ _ _ _ g.he k]
  exact Charts.Mesh.time_energy (tick g.N) hv g.he k he

variable {B : Profile.Budget} (K : Profile.Kernel R B) {lam : ℝ} (hl : 0 < lam) (mu : ℝ)
    {d a k : ℝ}

lemma period_one (hR : 1 ≤ R) : 1 ≤ Collars.period R := by
  unfold Collars.period
  linarith [Thermal.half_long hR]

structure Caps (R lam d a k : ℝ) : Prop where
  heat : 4*16*spatialConstant ≤ a
  volume : Collars.period R * (4*π*R^2) ≤ d
  lower : 0 < k
  base : k ≤ lam
  upper : lam*5 ≤ d
  energy : (lam*5)^2 * (Collars.period R * (4*π*R^2)) ≤ d

theorem base_bounds (H : Model n R (Collars.period R))
    (r : Grid (Collars.period R) R) [NeZero r.N] (hr : 2 ≤ r.N)
    (hc : Caps R lam d a k)
    (h : ∀ i, |H.compactResidual (variableMass K hl mu) false r hr (period_one K.K.hR) i| ≤ d) :
    H.NativeBounds (variableMass K hl mu) false r d a k hr (period_one K.K.hR) where
  allowance := hc.heat
  vol := hc.volume
  positive := hc.lower
  lower := hc.base
  upper := hc.upper
  residual := h
  energy := (H.native_energy _ r (cycle_step K hl mu r)).trans hc.energy

end Ordered.RingModes.Model
end
