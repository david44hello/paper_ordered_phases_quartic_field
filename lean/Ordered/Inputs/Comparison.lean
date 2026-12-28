-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Comparison
public import Ordered.Proofs.ComparisonCut

/-! The two fixed-volume estimates from [G] used at the inner sphere. -/
@[expose] public section
open QuarticField
namespace Ordered

/-- [G] Lemma 2.1 at all sites of the unpinned torus and Proposition 2.2
in the special case of a cut torus at zero field. The second bound compares
conditioning on a positive-probability event with the unconditional marginal. -/
structure LatticeComparison (p : Parameters) : Prop where
  cut : Comparison.CutCost p
  distance : ∃ w b : ℝ, 0 < w ∧ w ≤ 1/4 ∧ 0 ≤ b ∧ Comparison.FixedDistance p w b

end Ordered
