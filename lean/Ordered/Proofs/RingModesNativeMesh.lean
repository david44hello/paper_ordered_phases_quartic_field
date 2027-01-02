-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleReconstructMesh
public import Ordered.Proofs.RingModesVectorLaw

/-! Reconstruct a physical mesh on the native ring and time indices. The heat kernel and total volume are fixed by the finite model. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

open ScaleEvolution
variable {d a k : ℝ} (g : Grid b R) [NeZero g.N]

def native := Physical.meshOf (P.volumeCell g) (P.variableLap g)

lemma native_valid (hn : 2 ≤ g.N) (hb : 1 ≤ b) : (P.native g).Valid :=
  Physical.mesh_valid (P.volume_positive g) (P.heat g hn hb).hL

lemma native_generator (hn : 2 ≤ g.N) (hb : 1 ≤ b) :
    (P.native g).matrix = P.variableLap g :=
  Physical.original_matrix (P.volume_positive g) (P.heat g hn hb).hL

lemma native_heat (hn : 2 ≤ g.N) (hb : 1 ≤ b) :
    (P.native g).kernel = P.time g :=
  Physical.original_heat (P.heat g hn hb)

lemma native_total : ∑ i, (P.native g).w i = P.data.vol := by
  have he := P.quadrature g (N := g.N) (fun _ => P.data.vol)
  rw [integral_const,probReal_univ,one_smul] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he.symm
  have h := P.scaled_mass g one_pos (g.period.trans (one_mul b).symm) i
  rw [P.scaled_one] at h
  exact h.symm

def compactResidual (hn : 2 ≤ g.N) (hb : 1 ≤ b) (i : IndexAt n g) :=
  let C := (P.native_valid g hn hb).C
  P.fixedMass V w g i - 1 + 12 * coefficient V g i * C i i -
    96 * coefficient V g i * (P.native g).row C (coefficient V g) i

lemma native_mass (hn : 2 ≤ g.N) (hb : 1 ≤ b) :
    (P.native g).bare (P.native_valid g hn hb).C (coefficient V g)
      (P.compactResidual V w g hn hb) = P.fixedMass V w g := by
  funext i
  unfold Charts.Mesh.bare compactResidual
  ring

structure NativeBounds (d a k : ℝ) (hn : 2 ≤ g.N) (hb : 1 ≤ b) : Prop where
  allowance : 4*16*spatialConstant ≤ a
  vol : P.data.vol ≤ d
  positive : 0 < k
  lower : k ≤ V.lo
  upper : V.a.cap ≤ d
  residual : ∀ i, |P.compactResidual V w g hn hb i| ≤ d
  energy : (P.native g).energy (coefficient V g) ≤ d

variable {g} {hs : 2 ≤ g.N} {hb : 1 ≤ b}

def physicalMesh (h : P.NativeBounds V w g d a k hs hb) :
    Physical.Data (IndexAt n g) d a k where
  G := P.native g
  valid := P.native_valid g hs hb
  heat := by
    have h' := Physical.original_markov (P.heat g hs hb) h.allowance
    have he : (inferInstance : DecidableEq (IndexAt n g)) = Classical.typeDecidableEq _ :=
      Subsingleton.elim _ _
    let A := fun dec : DecidableEq (IndexAt n g) =>
      @MarkovHeatSemigroup (IndexAt n g) _ dec (P.volumeCell g)
        (@Charts.Mesh.matrix _ _ (P.native g) dec) (P.native g).kernel a
    exact (congrArg A he).mp h'
  k := coefficient V g
  residual := P.compactResidual V w g hs hb
  lower := h.positive
  lam _ := h.lower.trans (V.lower _)
  upper _ := (V.a.upper _).trans h.upper
  mass := h.residual
  vol := (P.native_total g).le.trans h.vol
  energy := h.energy

theorem physicalMesh_law (h : P.NativeBounds V w g d a k hs hb) :
    (P.physicalMesh V w h).law = P.gridGibbs V w g := by
  have hm : (P.physicalMesh V w h).r = P.fixedMass V w g := P.native_mass V w g hs hb
  unfold Physical.Data.law
  rw [hm]
  have hg := @Physical.original_matrix (IndexAt n g) _ _ _ (Classical.typeDecidableEq _)
    (P.volume_positive g) (P.heat g hs hb).hL
  exact congrArg (fun L => PhysicalSpin.gas (P.volumeCell g) (coefficient V g)
    (P.fixedMass V w g) L 0 0) hg

end Ordered.RingModes.Model
end
