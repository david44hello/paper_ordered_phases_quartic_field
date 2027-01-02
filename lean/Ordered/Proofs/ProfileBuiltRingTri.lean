-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingTriGrid
public import Ordered.Proofs.ProfileBuiltScalarTriValue

/-! The triangle row of the ring. The rows on the grids converge in L¹
to the integral of the limiting difference, and the same integral is the limit
of the two rows with three excluded chord balls. -/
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
include hS hn hn' hm hN hN2

/-- The triangle row, with both halves. This is `sr_tri_limit`. -/
theorem tri_row_limit : ∃ T : Coordinates → ℝ,
    Strong (P.coordMeasure (factor P)) 1 (fun r x =>
      ∑ y, ∑ z, (P.ringModel (factor P) (n r) (m r) (N r)).mesh.w y *
        (P.ringModel (factor P) (n r) (m r) (N r)).mesh.w z *
          P.srTri (factor P) (P.label (n r) (m r) (N r) x) y z) T ∧
    ∀ᵐ x ∂P.coordMeasure (factor P), Tendsto (fun η => lineTri K η - commonTri P e S η x)
      (𝓝[>] 0) (𝓝 (T x)) := by
  refine ⟨TriGrid.triLimit P e K S,TriGrid.tri_grid_limit P e K S hS hn hn' hm hN hN2,?_⟩
  filter_upwards [line_tri_value P e K,
    TriGrid.tri_density_integrable P e K S hS hn hn' hm hN hN2] with x h₁ h₂
  exact h₁ (fun q => P.resolvent S (x,q.1)^2 * P.resolvent S (q.1,q.2)^2 * P.resolvent S (q.2,x)^2) h₂

end Ordered.Profile.Built
end
