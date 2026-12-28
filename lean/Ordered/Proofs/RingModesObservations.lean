-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeTiltLimit
public import Ordered.Proofs.RingModesChanging
public import Ordered.Proofs.BulkProjective

/-! Fixed latitude count. The genuine ring fields and the Wick interaction
have the joint limit needed for every finite list of smears. The tests
are bounded functions on the common physical labels. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set QuarticField
open scoped Topology
namespace Ordered.Longitude.GaussianSites
open WeakSlabs Bulk

variable {T : Type} [MeasurableSpace T] {X : Interaction} {k : ℕ}
    (ν : Measure T) [IsProbabilityMeasure ν] (F : ℕ → GaussianSites T X)
    {W : Set Space} (p : ↥(regionTests W) → Probe T)

def smearLaw (h : 0 < X.weight) : RingLaw :=
  RingLaw.ofBulk (X.tilted h) (Y := fun z f => (field ν F (p f)).V z)
    (Measurable.of_eval fun f => (field ν F (p f)).measurable)

theorem smearLaw_vector (h : 0 < X.weight) (f : Fin k → ↥(regionTests W)) :
    Bulk.vector (smearLaw ν F p h) f = distribution ν F (p ∘ f) h := by
  have he : (fun z i => (smearLaw ν F p h).lift z (f i).val) =
      readings ν F (p ∘ f) := by
    funext z i
    exact RingLaw.ofBulk_smear (Y := fun z a => (field ν F (p a)).V z)
      (X.tilted h) (Measurable.of_eval fun g => (field ν F (p g)).measurable) z (f i)
  rw [Bulk.vector,he]
  rfl

end Ordered.Longitude.GaussianSites

namespace Ordered.RingModes.Model
open Longitude Longitude.GaussianSites WeakSlabs

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

theorem row_bounds :
    let Q := P.changing V w hu hn
    ∃ B H, (∀ i, RowBounds P.labels (fun n => Q.grid n i) B H) ∧
      RowBounds P.labels Q.limit B H := by
  intro Q
  refine Q.rows hu P.period P.uniformTime.time ?_ P.firstLoop.increments
  intro i l _ m hl
  let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
  exact P.increment (u i) (N := (u i).N) hl 1

def jointLimit : JointLimit P.labels (P.changing V w hu hn).gridLaw
    (P.changing V w hu hn).law := by
  let Q := P.changing V w hu hn
  let h := P.row_bounds V w hu hn
  let A := h.choose
  let H := h.choose_spec.choose
  exact {
    fixed := Q.fixed hu P.period
    B := A
    M := H
    grids i := {
      rows := h.choose_spec.choose_spec.1 i
      bounded l := by
        obtain ⟨a,hg,_⟩ := (Q.fixed hu P.period l).bounded
        exact ⟨a,hg i⟩
      act l := (Q.fixed hu P.period l).grid_action i
      val := ae_of_all _ fun _ => rfl }
    limit := {
      rows := h.choose_spec.choose_spec.2
      bounded l := by
        obtain ⟨a,_,hc⟩ := (Q.fixed hu P.period l).bounded
        exact ⟨a,hc⟩
      act l := (Q.fixed hu P.period l).limit_action
      val := ae_of_all _ fun _ => rfl } }

variable {W : Set Space} (p : ↥(regionTests W) → Probe (Labels n b))
    (hc : DegreeFour)

def sampledLaw (i : ℕ) :=
  smearLaw P.labels (fun l => (P.changing V w hu hn).grid l i) p
    ((P.varying_loop V w hu hn hc).positive.1 i)

def observedLaw :=
  smearLaw P.labels (P.changing V w hu hn).limit p
    (P.varying_loop V w hu hn hc).positive.2

theorem observations (k : ℕ) (f : Fin k → ↥(regionTests W)) :
    Tendsto (fun i => Bulk.vector (P.sampledLaw V w hu hn p hc i) f) atTop
      (𝓝 (Bulk.vector (P.observedLaw V w hu hn p hc) f)) := by
  simp only [sampledLaw,observedLaw,smearLaw_vector]
  exact (P.jointLimit V w hu hn).interacting (p ∘ f) (P.varying_loop V w hu hn hc)

end Ordered.RingModes.Model
end
