-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudePhysicalTest

/-! Bound a cell average by a pointwise tolerance. The ring mass in the probe and the graph volume in the smear cancel in two distinct steps. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}
    {cylinder : Cylinder R} (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour)
    {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {d h k : ℝ}

open Charts Real
attribute [local instance] gridTime gridAngle gridRings

lemma average_bound {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} {r m : ℝ} (hf : Measurable f) (h : ∀ᵐ x ∂μ, |f x-r| ≤ m) :
    |(∫ x, f x ∂μ) - μ.real univ * r| ≤ m * μ.real univ := by
  have hh : ∀ᵐ x ∂μ, ‖f x-r‖ ≤ m := by simpa only [Real.norm_eq_abs] using h
  have hi : Integrable (fun x => f x-r) μ :=
    Integrable.of_bound (hf.sub measurable_const).aestronglyMeasurable m hh
  have hf' : Integrable f μ := by
    exact (hi.add (integrable_const r)).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  have he := norm_integral_le_of_norm_le_const hh
  rw [integral_sub hf' (integrable_const r),integral_const,smul_eq_mul,Real.norm_eq_abs] at he
  exact he

lemma scale_value (h : A.Bands cells) (i : ℕ) (r : Fin (A.count i)) :
    Latitude.Regular.scale (A.fixed i) r * ((cells i).cell r).real univ = (A.fixed i).data.vol := by
  rw [Latitude.Regular.scale,h.mass,(A.fixed i).ring_value]
  have hp := Charts.Latitude.weight_pos (A.fixed i).pos r
  have hr := (A.fixed i).pos
  change _ = Collars.period R * (4*π*R^2)
  field_simp
  ring

lemma probe_error (h : A.Bands cells) (f : ↥(regionTests (annulus c R))) (i : ℕ)
    (z : Labels (A.count i) (Collars.period R)) {r ε : ℝ}
    (he : ∀ᵐ s ∂(cells i).cell z.1, |A.rising a c cells f (z.2.1.val,s,z.2.2.val) - r| ≤ ε) :
    |(A.probe a c cells i f).read z - (A.fixed i).data.vol * r| ≤ (A.fixed i).data.vol * ε := by
  let _ := (cells i).finite z.1
  have hm := (A.rising_cont a c cells h f).measurable.comp
    (show Measurable (fun s => (z.2.1.val,s,z.2.2.val)) by fun_prop)
  have hu : 0 ≤ Latitude.Regular.scale (A.fixed i) z.1 := by
    unfold Latitude.Regular.scale
    exact div_nonneg (by have := (A.fixed i).period; positivity) measureReal_nonneg
  rw [A.probe_integral a c cells h,← A.scale_value cells h i z.1,mul_assoc,← mul_sub,
    abs_mul,abs_of_nonneg hu]
  exact (mul_le_mul_of_nonneg_left (average_bound hm he) hu).trans_eq (by ring)

variable {n : ℕ} (H : Model n R (Collars.period R)) (g : Longitude.Grid (Collars.period R) R)

lemma test_error (p : Longitude.Probe (Labels n (Collars.period R))) (y : Model.IndexAt n g)
    {r ε : ℝ} (he : ∀ z, Model.label g g.N z = y → |p.read z - H.data.vol * r| ≤ H.data.vol * ε) :
    |H.probeVector g p y - r| ≤ ε := by
  have hi := H.scaled_mass g one_pos (g.period.trans (one_mul _).symm) y
  rw [H.scaled_one] at hi
  change H.labels.real (Model.cellSet g y) * H.data.vol = H.volumeCell g y at hi
  have hp := H.volume_positive g y
  have ht := average_bound (μ := H.labels.restrict (Model.cellSet g y)) p.meas
    ((ae_restrict_mem (H.cellSet_meas g y)).mono fun z hz => he z hz)
  rw [show (H.labels.restrict (Model.cellSet g y)).real univ = H.labels.real (Model.cellSet g y) by simp [measureReal_def],← mul_assoc,hi] at ht
  rw [Model.probeVector,← div_eq_inv_mul,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact ht.trans_eq (by rw [← hi]; ring)

end Ordered.Profile.Annular.Data
end
