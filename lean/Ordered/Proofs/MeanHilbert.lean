-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! An elementary Hilbert space version of the mean ergodic argument.
No continuity in the translation parameter, separability, or spectral theorem is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G : Type*}

/-- A bounded sequence orthogonal to the common fixed space and asymptotically
fixed by every isometry is weakly null. -/
theorem weak_zero (U : G → H →ₗᵢ[ℝ] H) (x : ℕ → H)
    (hb : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C)
    (ha : ∀ t, Tendsto (fun n => U t (x n) - x n) atTop (𝓝 0))
    (ho : ∀ v, (∀ t, U t v = v) → ∀ n, ⟪v, x n⟫_ℝ = 0)
    (v : H) : Tendsto (fun n => ⟪v, x n⟫_ℝ) atTop (𝓝 0) := by
  let M : Submodule ℝ H :=
    { carrier := {u | Tendsto (fun n => ⟪u, x n⟫_ℝ) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun n => ⟪a + b, x n⟫_ℝ) _ _
        simp_rw [inner_add_left]
        simpa using Tendsto.add ha hb
      smul_mem' := by
        intro c a ha
        change Tendsto (fun n => ⟪c • a, x n⟫_ℝ) _ _
        simp_rw [real_inner_smul_left]
        simpa using (tendsto_const_nhds (x := c)).mul ha }
  obtain ⟨C,hC⟩ := hb
  have hc : IsClosed (M : Set H) := by
    have eqc : Equicontinuous (fun n u => ⟪u, x n⟫_ℝ) := by
      apply Metric.equicontinuous_of_continuity_modulus (fun r => r*C)
        (by simpa using (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).mul_const C)
      intro u w n
      rw [dist_eq_norm, ← inner_sub_left, dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
    exact eqc.isClosed_setOfPred_tendsto (l := atTop) (continuous_const (y := (0 : ℝ)))
  have diff (t : G) (a : H) : U t a - a ∈ M := by
    have h := (tendsto_const_nhds (x := U t a)).inner (𝕜 := ℝ) (ha t)
    change Tendsto (fun n => ⟪U t a - a, x n⟫_ℝ) _ _
    simpa only [inner_sub_right, inner_sub_left, LinearIsometry.inner_map_map,
      inner_zero_right, neg_zero, neg_sub] using h.neg
  have : CompleteSpace M := hc.completeSpace_coe
  have hm : M = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have hw' := (M.mem_orthogonal w).mp hw
    have fixw (t : G) : U t w = w := by
      have e := hw' _ (diff t w)
      apply sub_eq_zero.mp
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [inner_sub_right, e, sub_zero, inner_sub_left, LinearIsometry.inner_map_map,
        real_inner_comm (U t w) w]
      rw [inner_sub_left] at e
      exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
    have hwm : w ∈ M := by
      change Tendsto (fun n => ⟪w, x n⟫_ℝ) _ _
      simp [ho w fixw]
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hw' _ hwm)
  change v ∈ M
  rw [hm]
  trivial

/-- Moving the test vector by an arbitrary sequence is allowed. Pull the
translation to the other argument before applying the weak convergence lemma. -/
theorem weak_moving_zero [AddCommGroup G] (U : G → H →ₗᵢ[ℝ] H)
    (unitU : ∀ v, U 0 v = v) (addU : ∀ s t v, U s (U t v) = U (s+t) v)
    (x : ℕ → H) (hb : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C)
    (ha : ∀ t, Tendsto (fun n => U t (x n) - x n) atTop (𝓝 0))
    (ho : ∀ v, (∀ t, U t v = v) → ∀ n, ⟪v, x n⟫_ℝ = 0)
    (v : H) (z : ℕ → G) : Tendsto (fun n => ⟪x n, U (z n) v⟫_ℝ) atTop (𝓝 0) := by
  let y := fun n => U (-z n) (x n)
  have hb' : ∃ C : ℝ, ∀ n, ‖y n‖ ≤ C := by simpa [y] using hb
  have ha' (t : G) : Tendsto (fun n => U t (y n) - y n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    convert (tendsto_zero_iff_norm_tendsto_zero.mp (ha t)) using 1
    funext n
    dsimp [y]
    rw [addU, add_comm, ← addU, ← map_sub, LinearIsometry.norm_map]
  have ho' (w : H) (hw : ∀ t, U t w = w) (n : ℕ) : ⟪w, y n⟫_ℝ = 0 := by
    change ⟪w, U (-z n) (x n)⟫_ℝ = 0
    nth_rw 1 [← hw (-z n)]
    rw [LinearIsometry.inner_map_map, ho w hw]
  refine (weak_zero U y hb' ha' ho' v).congr' (.of_forall fun n => ?_)
  dsimp [y]
  rw [real_inner_comm, ← (U (z n)).inner_map_map, addU, add_neg_cancel, unitU]

/-- Strong convergence from a continuous partition of unity. At each
partition point, its contribution approaches a moving translate of a fixed
vector. Pairing with the sum itself now controls its *squared norm*. -/
theorem strong_of_partition [AddCommGroup G] (U : G → H →ₗᵢ[ℝ] H)
    (unitU : ∀ v, U 0 v = v) (addU : ∀ s t v, U s (U t v) = U (s+t) v)
    (x : ℕ → H) {c : H} (hc : ∀ t, U t c = c)
    (ha : ∀ t, Tendsto (fun n => U t (x n) - x n) atTop (𝓝 0))
    (ho : ∀ v, (∀ t, U t v = v) → ∀ n, ⟪v, x n⟫_ℝ = 0)
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (L : ℕ → Y → H) (hL : ∀ n, Integrable (L n) μ)
    (hpart : ∀ n, (∫ y, L n y ∂μ) = x n + c)
    {d : Y → ℝ} (hd : Integrable d μ) (hdL : ∀ n y, ‖L n y‖ ≤ d y)
    (v : Y → H) (z : ℕ → Y → G)
    (happrox : ∀ y, Tendsto (fun n => L n y - U (z n y) (v y)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 0) := by
  let C := (∫ y, d y ∂μ) + ‖c‖
  have hb (n : ℕ) : ‖x n‖ ≤ C := by
    have h := norm_integral_le_of_norm_le hd (.of_forall (hdL n))
    rw [hpart] at h
    calc
      ‖x n‖ = ‖x n + c - c‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x n + c‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ C := add_le_add_left h _
  have hlim (y : Y) : Tendsto (fun n => ⟪x n, L n y⟫_ℝ) atTop (𝓝 0) := by
    have h := weak_moving_zero U unitU addU x ⟨C,hb⟩ ha ho (v y) (fun n => z n y)
    have h' : Tendsto (fun n => ⟪x n, L n y - U (z n y) (v y)⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))) ?_
      simpa using (happrox y).norm.const_mul C
    simpa [inner_sub_right] using h'.add h
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n y => ⟪x n, L n y⟫_ℝ) (f := fun _ => (0 : ℝ))
    (fun y => C * d y) (fun n => ((hL n).const_inner (x n)).aestronglyMeasurable)
    (hd.const_mul C) (fun n => .of_forall fun y => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hb n) (hdL n y) (norm_nonneg _) ((norm_nonneg _).trans (hb n))))
    (.of_forall hlim)
  simp only [integral_zero] at h
  refine h.congr' (.of_forall fun n => ?_)
  rw [integral_inner (hL n), hpart, inner_add_right, real_inner_comm c, ho c hc,
    add_zero, real_inner_self_eq_norm_sq]

end Ordered.Mean
end
