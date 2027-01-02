-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermiteTriple

/-! Evaluate exactly the orders two and four occurring in the third vacuum coefficient, without requiring distinct sites. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {s : ℝ}

lemma cov_flip (u v : I → ℝ) : cov v u = cov u v :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma tri_eval (h : Standard μ) (u v w : I → ℝ) (d e f : Bool) :
    tri μ u v w (degree d) (degree e) (degree f) =
      diagram (degree d) (degree e) (degree f) (cov u v) (cov v w) (cov w u) := by
  have h1 := tri_step h u v w 0
  have h2 := tri_step h u v w 1
  have h3 := tri_step h u v w 2
  have h4 := tri_step h u v w 3
  rw [cov_flip u w]
  cases d <;> cases e <;> cases f <;>
    norm_num [degree,diagram,Scale.multiplicity,Scale.lines,h4,h3,h2,h1,tri_zero,pair_value h,
      Nat.factorial] <;> ring

lemma basis_wick (M : Modes (I → ℝ) I) (hs : 0 ≤ s) (i : I) (z : I → ℝ) (d : Bool) :
    wick (M.kernel s i i) (noise M s i z) d =
      basis (coefficients M s i) (degree d) z := by
  cases d
  · exact basis_eq M hs i z 1
  · exact basis_eq M hs i z 3

theorem wick_three (M : Modes (I → ℝ) I) (h : Standard μ) (hs : 0 ≤ s) :
    WickRule μ (M.kernel s) (noise M s) := by
  have hw := law M h hs
  constructor
  · intro i d
    cases d
    · exact hw.one i 1
    · exact hw.one i 3
  · intro i j d e
    cases d <;> cases e
    · exact hw.two i j 1 1
    · exact hw.two i j 1 3
    · exact hw.two i j 3 1
    · exact hw.two i j 3 3
  · intro i j k d e f
    simp_rw [basis_wick M hs]
    refine ⟨h.moment _ (((basis_test _ _).mul (basis_test _ _)).mul (basis_test _ _)),?_⟩
    simpa only [tri,cov_eq M hs] using tri_eval h (coefficients M s i) (coefficients M s j)
      (coefficients M s k) d e f

end Site

end Ordered.ScaleEvolution
end
