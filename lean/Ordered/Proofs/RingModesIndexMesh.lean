-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesChangedMesh
public import Ordered.Proofs.ChartRelabel

/-! In physical coordinates the finite model and the product mesh have identical site volumes and off-diagonal conductances. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

variable (Q : Charts.Physical) (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)

def position (n : ℕ) : IndexAt n g ≃ ZMod g.N × Sites n g.m :=
  Equiv.prodCongr (cyclicIndex g.N) (enumeration n g)

omit [NeZero g.N] [NeZero g.m] in
lemma lattice_width : Q.period / g.N = g.e := by
  have hn : 0 < (g.N : ℝ) := by exact_mod_cast g.hN
  exact (div_eq_iff hn.ne').mpr (by rw [mul_comm,g.period])

omit [NeZero g.m] in
lemma volume_match (i : IndexAt n g) :
    H.volumeCell g i = (Q.ring n g.m g.N).w (position Q g n i) := by
  change g.e * (H.S g).weight i.2 =
    Q.period / g.N * (sphere Q.R n g.m).w (enumeration n g i.2)
  rw [lattice_width,H.volume_site]

lemma generator_match (i j : IndexAt n g) :
    H.variableLap g i j =
      (Q.ring n g.m g.N).matrix (position Q g n i) (position Q g n j) := by
  have hv := sphere_valid Q.radius_pos n g.m
  change _ = ((sphere Q.R n g.m).periodic g.N (Q.period/g.N)).matrix _ _
  rw [lattice_width,hv.thermal_matrix g.N g.he]
  unfold variableLap Thermal.Varying.lattice prodLapMat
  change ((if (i.1.val:ZMod g.N) = (j.1.val:ZMod g.N) then H.spatialLap g i.2 j.2 else 0) +
    (if i.2 = j.2 then timeLapMat g.N g.e i.1.val j.1.val else 0)) =
    ((if (i.1.val:ZMod g.N) = (j.1.val:ZMod g.N) then H.spatialLap g i.2 j.2 else 0) +
    (if enumeration n g i.2 = enumeration n g j.2 then timeLapMat g.N g.e i.1.val j.1.val else 0))
  simp only [Equiv.apply_eq_iff_eq]

theorem native_relabel : Charts.Relabel (H.native g) (Q.ring n g.m g.N) (position Q g n) := by
  refine ⟨volume_match Q H g,fun i j hij => ?_⟩
  have he := (position Q g n).injective.ne hij
  have hw := (Q.ring_valid n g.m g.N).pos (position Q g n i)
  change PhysicalSpin.bond (H.volumeCell g) (H.variableLap g) i j = _
  rw [PhysicalSpin.bond,ite_eq_right hij,volume_match,generator_match,Charts.Mesh.matrix,ite_eq_right he]
  field_simp
  ring

end Ordered.RingModes.Model
end
