-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGramSquared
public import Ordered.Proofs.ScaleOverlap
public import Ordered.Proofs.ScaleRootLipschitz

/-! Overlapping orthonormal systems need not be complete. The two missing masses in the weighted sum are nonnegative by Bessel's inequality. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open scoped RealInnerProductSpace
namespace Overlap
variable {E A J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {u : I → E} {v : J → E}

def weights (u : I → E) (v : J → E) (i : I) (j : J) := ⟪u i,v j⟫^2

omit [Fintype J] in
theorem cols (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (j : J) :
    ∑ i, weights u v i j ≤ 1 := by
  simpa only [weights,Real.norm_eq_abs,sq_abs,hv.1 j,one_pow] using
    hu.sum_inner_products_le (s := Finset.univ) (v j)

theorem rows (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (i : I) :
    ∑ j, weights u v i j ≤ 1 := by
  refine le_trans (le_of_eq ?_) (cols hv hu i)
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (real_inner_comm _ _)

def discrepancy (u : I → E) (v : J → E) (M : Modes (I → ℝ) I) (N : Modes (J → ℝ) J) (s : ℝ) :=
  cost (weights u v) (M.r s) (N.r s)

theorem contract (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (M : Modes (I → ℝ) I) (N : Modes (J → ℝ) J) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    cost (weights u v) (M.inc s (s+h)) (N.inc s (s+h)) ≤ h * discrepancy u v M N s := by
  unfold discrepancy
  refine contraction (fun _ _ => sq_nonneg _) (rows hu hv) (cols hu hv) h hh _ _ ?_ ?_ ?_
  · intro i
    rw [inc_eq_φ M hs hh]
    exact φ_sq_le hh (M.r_pos hs i).le
  · intro j
    rw [inc_eq_φ N hs hh]
    exact φ_sq_le hh (N.r_pos hs j).le
  · intro i j
    rw [inc_eq_φ M hs hh,inc_eq_φ N hs hh]
    exact φ_sub_sq_le hh (M.r_pos hs i).le (N.r_pos hs j).le

def combine (u : I → E) (x : I → ℝ) (W : I → Ω → ℝ) (z : Ω) :=
  ∑ i, (x i * W i z) • u i

theorem second_bound (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    {W : I → Ω → ℝ} {Z : J → Ω → ℝ}
    (hW : ∀ i, MemLp (W i) 2 γ) (hZ : ∀ j, MemLp (Z j) 2 γ)
    (hw : ∀ i k, (∫ z, W i z * W k z ∂γ) = ⟪u i,u k⟫)
    (hz : ∀ j l, (∫ z, Z j z * Z l z ∂γ) = ⟪v j,v l⟫)
    (hp : ∀ i j, (∫ z, W i z * Z j z ∂γ) = ⟪u i,v j⟫)
    (M : Modes (I → ℝ) I) (N : Modes (J → ℝ) J) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    let D := fun z => ‖combine u (M.inc s (s+h)) W z - combine v (N.inc s (s+h)) Z z‖^2
    Integrable D γ ∧ (∫ z, D z ∂γ) ≤ h * discrepancy u v M N s := by
  have h := gram_squared γ hu hv hW hZ hw hz hp (M.inc s (s+h)) (N.inc s (s+h))
  exact ⟨h.1,h.2.le.trans (contract hu hv M N hs hh)⟩

end Overlap

end Ordered.ScaleEvolution
end
