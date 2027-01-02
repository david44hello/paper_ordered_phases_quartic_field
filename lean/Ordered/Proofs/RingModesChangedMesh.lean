-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesChartEnergy
public import Ordered.Proofs.ScaleConformalMesh

/-! Supply the physical mesh to scale comparison. The remaining mass bound is for the transformed graph and its own mass-one covariance. -/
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

variable {d a k L : ℝ} {B : Profile.Budget} (K : Profile.Kernel R B) {lam : ℝ}
    (hl : 0 < lam) (mu : ℝ)
    (H : Model n R (Collars.period R)) (r : Grid (Collars.period R) R) [NeZero r.N]
    (F : Clock r L) (hr : 2 ≤ r.N)

structure ChartCaps (R lam d a k : ℝ) where
  L : ℝ
  heat : 8 * √(ScaleEvolution.Conformal.costNash (4*16*spatialConstant)) ≤ a
  volume : 25^3 * (Collars.period R * (4*π*R^2)) ≤ d
  lower : 0 < k
  base : k*25 ≤ lam
  upper : lam*5 ≤ d
  energy : 25 * (slope lam L ^ 2 * (Collars.period R * (4*π*R^2))) ≤ d

lemma native_markov (hb : 1 ≤ b) (g : Grid b R) [NeZero g.N] (h : 2 ≤ g.N) :
    @MarkovHeatSemigroup (IndexAt n g) _ (Classical.typeDecidableEq _) (P.native g).w
      (@Charts.Mesh.matrix _ _ (P.native g) (Classical.typeDecidableEq _))
      (P.native g).kernel (4*16*spatialConstant) := by
  have h' := Physical.original_markov (P.heat g h hb) le_rfl
  let A := fun dec : DecidableEq (IndexAt n g) =>
    @MarkovHeatSemigroup (IndexAt n g) _ dec (P.volumeCell g)
      (@Charts.Mesh.matrix _ _ (P.native g) dec) (P.native g).kernel (4*16*spatialConstant)
  exact (congrArg A (Subsingleton.elim (inferInstance : DecidableEq (IndexAt n g)) (Classical.typeDecidableEq _))).mp h'

def physicalResidual :=
  let G := H.native r
  let V := variableMass K hl mu
  ScaleEvolution.Conformal.residual (G.change F.factor)
    ((H.native_valid r hr (period_one K.K.hR)).change F.pos)
    (ScaleEvolution.Conformal.coupling F.factor (coefficient V r)) (ScaleEvolution.Conformal.mass G F.factor (H.fixedMass V false r))

variable (C : ChartCaps R lam d a k)

def changed (Y : Clock r C.L)
    (hm : ∀ i, |physicalResidual K hl mu H r Y hr i| ≤ d) :
    ScaleEvolution.Conformal.Input (H.native r) Y.factor (coefficient (variableMass K hl mu) r)
      (H.fixedMass (variableMass K hl mu) false r) d a k where
  valid := H.native_valid r hr (period_one K.K.hR)
  range i := Y.range i.1
  original := 4*16*spatialConstant
  heat := H.native_markov (period_one K.K.hR) r hr
  cap := C.heat
  vol := by rw [H.native_total]; exact C.volume
  positive := C.lower
  lower _ := C.base.trans ((variableMass K hl mu).lower _)
  upper _ := ((variableMass K hl mu).a.upper _).trans C.upper
  energy := (chart_energy K hl mu H r Y hr).trans C.energy
  bound := hm

theorem native_gas (g : Grid b R) [NeZero g.N] (h : 2 ≤ g.N) (hb : 1 ≤ b) :
    ScaleEvolution.Conformal.gas (P.native g) (coefficient V g) (P.fixedMass V w g) = P.gridGibbs V w g := by
  have hg := @Physical.original_matrix (IndexAt n g) _ _ _ (Classical.typeDecidableEq _)
    (P.volume_positive g) (P.heat g h hb).hL
  exact congrArg (fun L => PhysicalSpin.gas (P.volumeCell g) (coefficient V g)
    (P.fixedMass V w g) L 0 0) hg

end Ordered.RingModes.Model
end
