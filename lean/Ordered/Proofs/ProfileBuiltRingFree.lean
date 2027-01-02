-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingLaw
public import Ordered.Proofs.ProfileBuiltFlow

/-! The free law of the ring graph in three forms: with the generator of its heat semigroup, for the graphs
of a kernel, and with the time edges and the spatial edges written out. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable {R : ℝ} {n : ℕ} (P : Model n R (Collars.period R)) (g : Longitude.Grid (Collars.period R) R)
    [NeZero g.N]

/-- The generator of the heat semigroup in the enumeration of the graph. -/
def ringGenerator (i j : Fin (Count n g)) : ℝ :=
  P.variableLap g ((index n g).symm i) ((index n g).symm j)

theorem ring_conductance_eq :
    P.ringConductance g = Profile.Built.conductance (P.graph g) (P.ringGenerator g) := by
  funext i j
  unfold ringConductance Profile.Built.conductance
  by_cases h : i = j
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

/-- The free law with the conductances of the generator. -/
theorem ring_free_generator (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) :
    Profile.Built.Free (P.graph g) (Profile.Built.conductance (P.graph g) (P.ringGenerator g)) :=
  P.ring_conductance_eq g ▸ P.ring_free g hn hb

/-- The two edges in time at one site of the sphere. -/
def ringTimeEdge (i j : IndexAt n g) : ℝ :=
  if i.2 = j.2 then (P.S g).weight i.2 *
    ((if (j.1.val : ZMod g.N) = i.1.val + 1 then g.e⁻¹ else 0) +
      (if (j.1.val : ZMod g.N) = i.1.val - 1 then g.e⁻¹ else 0)) else 0

/-- The edges of the sphere mesh at one time. -/
def ringSpaceEdge (n : ℕ) (g : Longitude.Grid (Collars.period R) R) (i j : IndexAt n g) : ℝ :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  if i.1 = j.1 then g.e * (sphere R n g.m).c (enumeration n g i.2) (enumeration n g j.2) else 0

/-- The conductances are the time edges plus the edges of the sphere mesh. -/
theorem ring_edges {i j : Fin (Count n g)} (h : i ≠ j) :
    P.ringConductance g i j =
      P.ringTimeEdge g ((index n g).symm i) ((index n g).symm j) +
        ringSpaceEdge n g ((index n g).symm i) ((index n g).symm j) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  let s := (index n g).symm i
  let t := (index n g).symm j
  have hst : s ≠ t := (index n g).symm.injective.ne h
  have he := g.he.ne'
  have hc : ((s.1.val : ZMod g.N) = t.1.val) ↔ s.1 = t.1 := (cyclicIndex g.N).injective.eq_iff
  rw [ringConductance,ite_eq_right h]
  change -(P.volumeCell g s * ((if (s.1.val:ZMod g.N) = (t.1.val:ZMod g.N) then
      (sphere R n g.m).matrix (enumeration n g s.2) (enumeration n g t.2) else 0) +
    (if s.2 = t.2 then timeLapMat g.N g.e s.1.val t.1.val else 0))) =
      P.ringTimeEdge g s t + ringSpaceEdge n g s t
  unfold ringTimeEdge ringSpaceEdge volumeCell
  by_cases h1 : s.1 = t.1
  · have h2 : s.2 ≠ t.2 := fun hh => hst (Prod.ext h1 hh)
    have h3 : enumeration n g s.2 ≠ enumeration n g t.2 := (enumeration n g).injective.ne h2
    have hw : (sphere R n g.m).w (enumeration n g s.2) ≠ 0 :=
      ((sphere_valid P.pos n g.m).pos _).ne'
    rw [ite_eq_left (hc.mpr h1),ite_eq_right h2,ite_eq_right h2,ite_eq_left h1,P.volume_site,
      Charts.Mesh.matrix,ite_eq_right h3]
    field_simp
    ring
  · rw [ite_eq_right (mt hc.mp h1),ite_eq_right h1,zero_add,add_zero]
    by_cases h2 : s.2 = t.2
    · rw [ite_eq_left h2,ite_eq_left h2,timeLapMat,ite_eq_right (mt hc.mp h1)]
      split_ifs <;> field_simp <;> ring
    · rw [ite_eq_right h2,ite_eq_right h2,mul_zero,neg_zero]

end Ordered.RingModes.Model

namespace Ordered.Profile.Built
open Annular RingModes

variable {R lam : ℝ} {B : Budget} (K : Kernel R B) {n : ℕ} (hn : 2 ≤ n) (hl : 0 < lam) (mu : ℝ) (j : ℕ)

/-- The generator of the graph of a kernel. -/
def ringLap : Fin (graph K hn hl mu j).n → Fin (graph K hn hl mu j).n → ℝ :=
  let P := model K hn hl mu
  let g := full P.pos j
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  P.ringGenerator g

/-- The free law of the graph of a kernel is the Gaussian with the conductances of its generator. -/
theorem ring_graph_free :
    Free (graph K hn hl mu j).G (conductance (graph K hn hl mu j).G (ringLap K hn hl mu j)) := by
  let P := model K hn hl mu
  let g := full P.pos j
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  exact P.ring_free_generator g (steps_full P.pos j) (Model.period_one K.K.hR)

end Ordered.Profile.Built
end
