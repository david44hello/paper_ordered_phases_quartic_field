-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesPhysicalLaw
public import Ordered.Proofs.RingModesCellProbe

/-! The finite list of ring smears is the push-forward of the exact zero-field Gibbs measure with the bare masses fixed by the line prescription. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

open QuarticField GaussianSites

def probeList {k : ℕ} (g : Grid b R) [NeZero g.N] (p : Fin k → Probe (Labels n b))
    (x : IndexAt n g → ℝ) (j : Fin k) :=
  TruePair.smear (P.volumeCell g) (P.probeVector g (p j)) x

lemma list_meas {k : ℕ} (g : Grid b R) [NeZero g.N] (p : Fin k → Probe (Labels n b)) :
    Measurable (P.probeList g p) :=
  Measurable.of_eval fun _ => TruePair.measurable_smear _ _

theorem vector_law {k : ℕ} {W : Set Space}
    (p : ↥(regionTests W) → Probe (Labels n b)) (hc : DegreeFour) (hb : 1 ≤ b) (i : ℕ)
    (f : Fin k → ↥(regionTests W)) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    (P.gridGibbs V w g).map (P.probeList g (p ∘ f)) =
      (Bulk.vector (P.sampledLaw V w hu hn p hc i) f).toMeasure := by
  intro g inst
  have h := (P.varying_loop V w hu hn hc).positive.1 i
  unfold sampledLaw
  rw [smearLaw_vector,distribution,ProbabilityMeasure.toMeasure_map]
  have he := P.tilted_law V w hu hn hb i h
  dsimp only at he
  erw [← he,Measure.map_map (P.list_meas g (p ∘ f)) (samples n g).measurable]
  refine congrArg (fun U => Measure.map U _) ?_
  funext X j
  exact (P.grid_read V w hu hn (p (f j)) i X).symm

end Ordered.RingModes.Model
end
