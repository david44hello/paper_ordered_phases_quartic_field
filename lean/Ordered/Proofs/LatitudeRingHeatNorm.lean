-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatLift
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init

/-! Operator norm convergence from weak convergence and a common finite-dimensional approximation. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Ordered.Charts.RingHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {β : Type*} {l : Filter β}

/-- One finite-dimensional space approximates all ranges, up to ε. -/
def Tight (l : Filter β) (A : β → E →L[ℝ] E) :=
  ∀ ε > 0, ∃ F : Submodule ℝ E, FiniteDimensional ℝ F ∧
    ∀ᶠ p in l, ∀ x, ∃ v ∈ F, ‖A p x - v‖ ≤ ε * ‖x‖

omit [CompleteSpace E] in
theorem symm_norm {A : E →L[ℝ] E} (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (P : E →L[ℝ] E) (hP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, ‖A x - P (A x)‖ ≤ ε * ‖x‖) (x : E) : ‖A (x - P x)‖ ≤ ε * ‖x‖ := by
  rcases (norm_nonneg (A (x - P x))).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  apply le_of_mul_le_mul_left _ h0
  let y := A (x - P x)
  calc ‖A (x - P x)‖ * ‖A (x - P x)‖ = ⟪A (x - P x), y⟫ := by
        rw [real_inner_self_eq_norm_mul_norm]
    _ = ⟪x, A y - P (A y)⟫ := by
        rw [hs, inner_sub_left, inner_sub_right, hP]
    _ ≤ ‖x‖ * (ε * ‖y‖) := (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))
    _ = _ := by change _ = ‖y‖ * _; ring

theorem norm_cauchy [l.NeBot] {A : β → E →L[ℝ] E}
    (hs : ∀ p x y, ⟪A p x, y⟫ = ⟪x, A p y⟫)
    (hw : ∀ x y, Cauchy (map (fun p => ⟪A p x, y⟫) l))
    (ht : Tight l A) : ∃ L, Tendsto A l (𝓝 L) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine cauchy_map_iff.mpr ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨F,hF,he⟩ := ht (ε/10) (by positivity)
  let P := F.starProjection
  have hP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫ := fun x y => F.inner_starProjection_left_eq_right x y
  let b := stdOrthonormalBasis ℝ F
  let K := Module.finrank ℝ F
  have hPe (x : E) : P x = ∑ i, ⟪((b i : F) : E), x⟫ • ((b i : F) : E) := by
    have h1 := b.sum_repr (F.orthogonalProjectionOnto x)
    have h2 := congrArg (fun z : F => (z : E)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] at h2
    rw [show P x = ((F.orthogonalProjectionOnto x : F) : E) from rfl, ← h2]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [Submodule.coe_inner]
    have h3 := F.inner_starProjection_left_eq_right ((b i : F) : E) x
    rw [F.starProjection_eq_self_iff.mpr (b i).2] at h3
    exact h3.symm
  have hb (i : Fin K) : ‖((b i : F) : E)‖ = 1 := by
    rw [← Submodule.coe_norm]; exact b.norm_eq_one i
  have hap : ∀ᶠ p in l, ∀ x, ‖A p x - P (A p x)‖ ≤ ε/10 * ‖x‖ := by
    filter_upwards [he] with p hp x
    obtain ⟨v,hv,hx⟩ := hp x
    refine le_trans ?_ hx
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (f := fun z : F => ‖A p x - z‖) ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨v,hv⟩
  have hij : ∀ᶠ q in l ×ˢ l, ∀ i j : Fin K,
      |⟪A q.1 (b i), (b j : E)⟫ - ⟪A q.2 (b i), (b j : E)⟫| < ε/(10*(K*K+1)) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    have h := (cauchy_map_iff.mp (hw (b i) (b j))).2
    exact h (Metric.dist_mem_uniformity (show 0 < ε/(10*(K*K+1)) by positivity))
  filter_upwards [hij, hap.prod_inl l, hap.prod_inr l] with q h1 h2 h3
  change dist (A q.1) (A q.2) < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ ε/2 by positivity) ?_)
    (half_lt_self hε)
  intro x
  let D := A q.1 - A q.2
  have hDs (y : E) : D y = A q.1 y - A q.2 y := rfl
  have hD : D x = (A q.1 x - P (A q.1 x)) - (A q.2 x - P (A q.2 x))
      + P (A q.1 (x - P x)) - P (A q.2 (x - P x)) + P (D (P x)) := by
    simp only [hDs, map_sub]
    abel
  have hPn (y : E) : ‖P y‖ ≤ ‖y‖ := F.norm_starProjection_apply_le y
  have h4 := (hPn _).trans (symm_norm (hs q.1) P hP (by positivity) h2 x)
  have h5 := (hPn _).trans (symm_norm (hs q.2) P hP (by positivity) h3 x)
  have h6 : ‖P (D (P x))‖ ≤ ε/10 * ‖x‖ := by
    rw [hPe (D (P x)), hPe x]
    calc _ ≤ ∑ j : Fin K, ∑ i : Fin K, ε/(10*(K*K+1)) * ‖x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, hb, mul_one, map_sum, inner_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [map_smul, real_inner_smul_right, norm_mul, mul_comm]
          apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
          · rw [real_inner_comm, Real.norm_eq_abs]
            rw [hDs, inner_sub_left]
            exact (h1 i j).le
          · refine (norm_inner_le_norm _ _).trans ?_
            rw [hb, one_mul]
      _ = (K*K : ℝ) * (ε/(10*(K*K+1))) * ‖x‖ := by simp; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [show (0:ℝ) ≤ K*K by positivity]
  change ‖D x‖ ≤ _
  rw [hD]
  have h7 := norm_add_le ((A q.1 x - P (A q.1 x)) - (A q.2 x - P (A q.2 x))
      + P (A q.1 (x - P x)) - P (A q.2 (x - P x))) (P (D (P x)))
  have h8 := norm_sub_le ((A q.1 x - P (A q.1 x)) - (A q.2 x - P (A q.2 x))
      + P (A q.1 (x - P x))) (P (A q.2 (x - P x)))
  have h9 := norm_add_le ((A q.1 x - P (A q.1 x)) - (A q.2 x - P (A q.2 x)))
      (P (A q.1 (x - P x)))
  have h10 := norm_sub_le (A q.1 x - P (A q.1 x)) (A q.2 x - P (A q.2 x))
  linarith [h2 x, h3 x]

end Ordered.Charts.RingHeat
end
