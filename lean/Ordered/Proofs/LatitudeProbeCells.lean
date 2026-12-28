-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudePhysicalTest

/-! A label in the cell read by the ring test tends to the coordinate representative. The time and angular samples use left endpoints whereas the heat cells use nearest centers. -/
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

namespace CellRead
open AxisCells

lemma window_dist {T y : ℝ} {N : ℕ} [NeZero N] (hT : 0 < T)
    (z : Ico (0:ℝ) T) (hz : ((Sample.bin N (NeZero.pos _) z).val : ZMod N) = tick T N y) :
    dist z.val ((tick T N y).val * (T/N)) ≤ T/N := by
  let u := Sample.bin N (NeZero.pos _) z
  have h : z.val ∈ Sample.window T u := by
    change z ∈ Subtype.val ⁻¹' Sample.window T u
    rw [← Sample.bin_preimage hT (NeZero.pos _)]
    exact rfl
  rw [← hz,ZMod.val_natCast_of_lt (Sample.bin N (NeZero.pos _) z).isLt,Real.dist_eq]
  change |z.val-u.val*(T/N)| ≤ T/N
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith [h.2]

lemma nearby {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    (hn : Tendsto N atTop atTop) (x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ z : Ico (0:ℝ) T,
      ((Sample.bin (N i) (NeZero.pos _) z).val : ZMod (N i)) = tick T (N i) x →
      dist z.val (rep T x) < δ := by
  have h0 := (tendsto_const_div_atTop_nhds_zero_nat T).comp hn
  filter_upwards [h0.eventually (gt_mem_nhds (half_pos hd)),
    Metric.tendsto_nhds.mp (center_limit hT hn x) (δ/2) (half_pos hd)] with i hi hi'
  intro z hz
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add ((window_dist hT z hz).trans_lt hi) hi').trans_eq (add_halves _))

lemma band_near {T : ℝ} (hT : 0 < T) {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    (hn : Tendsto N atTop atTop) (x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ s ∈ Ico (0:ℝ) T, band T (N i) s = band T (N i) x →
      dist s (rep T x) < δ := by
  have h0 := (tendsto_const_div_atTop_nhds_zero_nat T).comp hn
  filter_upwards [h0.eventually (gt_mem_nhds hd)] with i hi
  intro s hs he
  have hh := band_span hT he
  rw [rep_eq hs] at hh
  exact (Real.dist_eq s _).le.trans_lt (hh.trans_lt hi)

end CellRead

end Ordered.Profile.Annular.Data
end
