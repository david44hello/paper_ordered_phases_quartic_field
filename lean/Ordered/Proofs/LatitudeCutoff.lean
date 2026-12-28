-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeMeasure
public import Ordered.Proofs.LatitudeRefinement

/-! At every cutoff, unwrap the time and angle label in the physical
integral. Under the interacting law these integrals recover the
observation for every fixed test in the annulus. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter Real
open scoped Topology
namespace Ordered.Latitude
open Pressure RingModes Longitude Longitude.GaussianSites WeakSlabs

variable {R b : ℝ} {n : ℕ}

def wrap (hb : 0 < b) (x : ℝ) : Ico (0:ℝ) b :=
  ⟨toIcoMod hb 0 x,toIcoMod_mem_Ico' hb x⟩

theorem wrap_meas (hb : 0 < b) : Measurable (wrap hb) := by
  refine Measurable.subtype_mk ?_
  simp_rw [show toIcoMod hb 0 = fun x => Int.fract (x/b) * b from
    funext (toIcoMod_eq_fract_mul hb)]
  exact (measurable_id.div_const b).fract.mul_const _

theorem wrap_val (hb : 0 < b) (t : Ico (0:ℝ) b) : wrap hb t.val = t :=
  Subtype.ext ((toIcoMod_eq_self hb).mpr (by rw [zero_add]; exact t.property))

namespace Regular
variable {X : Interaction} {v : E} (D : Regular n) (a : Motion.Axes v) (c : E)
    (P : Model n R (Collars.period R))
    (F : GaussianSites (Labels n (Collars.period R)) X)

def unpack (z : X.Ω) : Cells.Values n :=
  fun i t θ => F.φ z (i,wrap P.period t,wrap (by positivity) θ)

theorem unpack_meas (z : X.Ω) (i : Fin n) :
    Measurable (Function.uncurry (unpack P F z i)) :=
  F.field_meas.comp (measurable_const.prodMk (measurable_const.prodMk
    (((wrap_meas P.period).comp measurable_fst).prodMk
      ((wrap_meas (by positivity : 0 < 2*π)).comp measurable_snd))))

theorem read_cut {C : ℝ} (h : F.dataBound C) (f : Test) :
    ∀ᵐ z ∂X.μ, D.toCells.level a c R f (unpack P F z) = F.smear P.labels (D.probe a c f P) z := by
  filter_upwards [F.obs_int P.labels (D.probe a c f P) h] with z hz
  have he : D.weighted a c f P (unpack P F z) = F.observed (D.probe a c f P) z := by
    funext x
    simp only [weighted,unpack,wrap_val,observed,probe]
  unfold smear
  rw [← D.level a c f P _ (unpack_meas P F z) (he.symm ▸ hz),he]

variable {W : Set Space} {B M : ℝ}
def probes (f : ↥(regionTests W)) := D.probe a c f.val P

theorem read_limit (G : ℕ → GaussianSites (Labels n (Collars.period R)) X)
    (h : Bounds P.labels G B M) (hz : 0 < X.weight) (f : ↥(regionTests W)) :
    let L := smearLaw P.labels G (D.probes (W := W) a c P) hz
    ∀ᵐ z ∂L.law.toMeasure, Tendsto (fun k => D.toCells.level a c R f.val (unpack P (G k) z))
      atTop (𝓝 (L.lift z f.val)) := by
  intro L
  have he (k : ℕ) := D.read_cut a c P (G k) (h.bounded k).choose_spec f.val
  have hp : L.law.toMeasure ≪ X.μ := withDensity_absolutelyContinuous _ _
  apply hp.ae_le
  filter_upwards [ae_all_iff.mpr he,h.field_limit (D.probes a c P f)] with z hu ht
  have hh : L.lift z f.val = (field P.labels G (D.probes a c P f)).V z :=
    RingLaw.ofBulk_smear (Y := fun ω t => (field P.labels G (D.probes a c P t)).V ω)
      (X.tilted hz) (Measurable.of_eval fun _ => (field _ _ _).measurable) z f
  change Tendsto (fun k => D.toCells.level a c R f.val (unpack P (G k) z)) atTop (𝓝 (L.lift z f.val))
  rw [hh]
  exact ht.congr fun k => (hu k).symm

end Regular
end Ordered.Latitude
end
