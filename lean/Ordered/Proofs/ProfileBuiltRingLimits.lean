-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingRemove
public import Ordered.Proofs.ProfileBuiltRingRegular
public import Ordered.Proofs.ProfileBuiltRingTri

/-! The two limits of the ring rows. For every sequence of ring grids the fourth row and the triangle row converge in L¹ to the regular values of the common resolvent against the line kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Pressure FiniteParts.Flux Charts

variable (P : Charts.Physical) {v : E} (e : Motion.Axes v) (K : Resolution P.R)
  (S : P.HeatFamily (factor P)) (hS : P.RingLimit width_pos (width_small P) S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)

abbrev srModel (r : ℕ) := P.ringModel (factor P) (n r) (m r) (N r)
abbrev srLabel (r : ℕ) (x : Coordinates) := P.label (n r) (m r) (N r) x

include hS hn hn' hm hN hN2

/-- The fourth row. -/
theorem sr_four_limit : ∃ H : Coordinates → ℝ,
    Strong (P.coordMeasure (factor P)) 1 (fun r x =>
      ∑ y, (srModel P (n := n) (m := m) (N := N) r).mesh.w y *
        P.srFour (factor P) (srLabel P (n := n) (m := m) (N := N) r x) y) H ∧
    ∀ᵐ x ∂P.coordMeasure (factor P), Tendsto (fun η => common4 P e S η x -
      line4 K η/(factor P).f (P.clock x) -
        4*P.ringValue e K width_pos (width_small P) S x*line3 K η) (𝓝[>] 0) (𝓝 (H x)) := by
  have hs := P.sr_even_strong width_pos (width_small P) e K S hS hn hn' hm hN hN2
  refine ⟨_,P.sr_four_strong width_pos (width_small P) e K S hS hn hn' hm hN hN2,?_⟩
  filter_upwards [P.inner_full (factor P),(memLp_one_iff_integrable.mp hs.limit).prod_right_ae] with x hx hi
  have hx' : x.1 ∈ Ioo 0 P.period := hx.1
  have hc : P.clock x = x.1 := AxisCells.rep_eq (Ioo_subset_Ico_self hx')
  exact sr_remove P e K (by rw [hc]; exact hx') S hi

/-- The triangle row. -/
theorem sr_tri_limit : ∃ T : Coordinates → ℝ,
    Strong (P.coordMeasure (factor P)) 1 (fun r x =>
      ∑ y, ∑ z, (srModel P (n := n) (m := m) (N := N) r).mesh.w y *
        (srModel P (n := n) (m := m) (N := N) r).mesh.w z *
          P.srTri (factor P) (srLabel P (n := n) (m := m) (N := N) r x) y z) T ∧
    ∀ᵐ x ∂P.coordMeasure (factor P), Tendsto (fun η => lineTri K η - commonTri P e S η x)
      (𝓝[>] 0) (𝓝 (T x)) :=
  tri_row_limit P e K S hS hn hn' hm hN hN2

end Ordered.Profile.Built
end
