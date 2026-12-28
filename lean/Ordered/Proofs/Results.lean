-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Main
public import Ordered.Inputs.Comparison
public import Ordered.Proofs.HighMass
public import Ordered.Proofs.MeanReference
public import Ordered.Proofs.Comparison

/-! The finite reference comparison is deduced from the two lattice estimates
of [G], including the removal of the cut and the passage to conditional laws. -/
@[expose] public section
open QuarticField
namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi : State}

theorem comparison_from_lattice (pub : Goel p K lo hi) (lattice : LatticeComparison p) :
    ∃ a : ℝ, 0 ≤ a ∧ FiniteComparison p K a := by
  obtain ⟨w,b,hw,hw',hb,hd⟩ := lattice.distance
  refine ⟨b * Comparison.coverCost w,?_,Comparison.comparison_of_cut pub hw hw' hb lattice.cut hd⟩
  unfold Comparison.coverCost
  positivity

/-- Section 25, arbitrary real mass and zero external field. The two remaining
inputs concern the surface estimate and the paired physical chains. -/
theorem theorem_25_1 {b c d : ℝ} (pub : Goel p K lo hi) (lattice : LatticeComparison p)
    (tori : TorusInputs p) (pw : PeroniWeber p) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : SurfaceLower p hi b) (hp : PhysicalChains hi c d) :
    Quantitative p K := by
  obtain ⟨_,ha,hf⟩ := comparison_from_lattice pub lattice
  exact finite_ball pub (euclidean_covariance pub tori pw) ha hb hc hd hf hs hp

/-- Section 26, strictly subcritical mass and zero external field. In addition
to the conditions for Theorem 25.1, the periodic estimate is needed for the
scaled profile. The homogeneous mean and the moving-block limit use [G]. -/
theorem theorem_1_1 {b c d : ℝ} (pub : Goel p K lo hi) (lattice : LatticeComparison p)
    (hsub : p.mass < criticalMass p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : SurfaceLower p hi b) (hp : PhysicalChains hi c d)
    (h31 : Mean.Goel31 p) {w : Blocks} (hw : Mean.Rescaled w) (hm : PeriodicBound p K w) :
    Classification p K lo hi :=
  classification_of_limits pub hsub (euclidean_covariance pub tori pw) hm
    (Mean.meanLimit_of_goel pub h31 hw)
    (theorem_25_1 pub lattice tori pw hb hc hd hs hp)

end Ordered
