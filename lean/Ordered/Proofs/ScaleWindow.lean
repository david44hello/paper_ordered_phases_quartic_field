-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleReferenceFamily

/-! Split the mass-one resolvent into heat-time windows with spatial radii 2⁻ⁿ. The first window contains all times above one. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Windows
variable [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {A : ℝ}

def window (n : ℕ) := if n = 0 then Set.Ioi (1:ℝ) else Set.Ioc (Scale.radius n ^ 2) (4 * Scale.radius n ^ 2)

def slice (p : ℝ → I → I → ℝ) (n : ℕ) (i j : I) :=
  ∫ t in window n, Real.exp (-t) * p t i j

lemma subset (n : ℕ) : window n ⊆ Set.Ioi (0:ℝ) := by
  unfold window
  split
  · exact Ioi_subset_Ioi zero_le_one
  · exact fun _ ht => lt_of_le_of_lt (sq_nonneg _) ht.1

lemma measurable (n : ℕ) : MeasurableSet (window n) := by
  unfold window
  split
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

lemma integrable (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (i j : I) :
    IntegrableOn (fun t => Real.exp (-t) * p t i j) (window n) := by
  simpa only [neg_one_mul] using (h.integrableOn_exp_p (v := 1) zero_lt_one i j
    (le_refl (0:ℝ))).mono_set (subset n)

lemma nonneg (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (i j : I) : 0 ≤ slice p n i j :=
  setIntegral_nonneg (measurable n) fun t ht =>
    mul_nonneg (Real.exp_pos _).le (h.nonneg t (mem_Ioi.mp (subset n ht)).le i j)

lemma symm (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (i j : I) :
    slice p n j i = slice p n i j := by
  refine setIntegral_congr_fun (measurable n) fun t ht => ?_
  rw [h.symm _ (mem_Ioi.mp (subset n ht)).le]

end Windows

end Ordered.ScaleEvolution
end
