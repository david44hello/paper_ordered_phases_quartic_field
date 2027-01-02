-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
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
public import Std.Internal.Order.Automation

/-!
# From resolvent solutions to the positive-time heat operators
Use weak sequential
compactness of a Hilbert ball and the continuous functional calculus.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace Ordered.Charts

namespace Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def weak (x : E) := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E x)

/-- The weak-to-strong variational input. It is quantified over diverging
mesh indices, so it applies along any subsequence. -/
def Solutions (R : ℕ → E →L[ℝ] E) (L : E →L[ℝ] E) : Prop :=
  ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ (x : ℕ → E) (y : E),
    Tendsto (fun n => weak (x n)) atTop (𝓝 (weak y)) →
      Tendsto (fun n => R (s n) (x n)) atTop (𝓝 (L y))

theorem Solutions.fixed {R : ℕ → E →L[ℝ] E} {L : E →L[ℝ] E}
    (h : Solutions R L) (x : E) : Tendsto (fun n => R n x) atTop (𝓝 (L x)) :=
  h id tendsto_id (fun _ => x) x tendsto_const_nhds

variable [TopologicalSpace.SeparableSpace E]

theorem weak_subseq (x : ℕ → E) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ y : E, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun n => weak (x (s n))) atTop (𝓝 (weak y)) := by
  have hm : ∀ n, weak (x n) ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ E) 1 := by
    intro n
    change InnerProductSpace.toDual ℝ E (x n) ∈ closedBall (0 : StrongDual ℝ E) 1
    simpa [mem_closedBall] using hx n
  obtain ⟨f, -, s, hs, hf⟩ := WeakDual.isSeqCompact_closedBall ℝ E
    (0 : StrongDual ℝ E) 1 hm
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f), s, hs, ?_⟩
  unfold weak
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hf

/-- Unit witnesses would have a weakly convergent subsequence. For the
limiting operator use another diagonal sequence of meshes to approximate
its values on these witnesses, avoiding a separate compactness input. -/
theorem Solutions.norm_limit {R : ℕ → E →L[ℝ] E} {L : E →L[ℝ] E}
    (h : Solutions R L) : Tendsto R atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ n in atTop, ε ≤ dist (R n) L := by
    simpa only [Filter.Frequently, not_le] using hn
  obtain ⟨s, hs, he⟩ := extraction_of_frequently_atTop hf
  have hx (n : ℕ) : ∃ x : E, ‖x‖ < 1 ∧ ε/2 < ‖(R (s n) - L) x‖ := by
    apply ContinuousLinearMap.exists_lt_apply_of_lt_opNorm
    rw [← dist_eq_norm]
    exact (half_lt_self hε).trans_le (he n)
  choose x hx1 hx2 using hx
  obtain ⟨y,t,ht,hty⟩ := weak_subseq x (fun n => (hx1 n).le)
  have ha := h (s ∘ t) (hs.comp ht).tendsto_atTop _ _ hty
  have ex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ dist (R m (x (t n))) (L (x (t n))) < ε/4 :=
    ((eventually_ge_atTop n).and
      ((Metric.tendsto_nhds.mp (h.fixed (x (t n)))) _ (by positivity : 0 < ε/4))).exists
  choose m hm hb using ex
  have hm' := h m (tendsto_atTop_mono hm tendsto_id) _ _ hty
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp (ha.dist hm') (ε/4) (by positivity)).exists
  simp only [Function.comp_apply, dist_self, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg] at hn'
  have hw := hx2 (t n)
  change ε/2 < ‖R (s (t n)) (x (t n)) - L (x (t n))‖ at hw
  rw [← dist_eq_norm] at hw
  linarith [dist_triangle (R (s (t n)) (x (t n))) (R (m n) (x (t n))) (L (x (t n))), hb n]

/-- Heat as a function of (1+L)⁻¹. Its value at zero kills the extra
orthogonal complement in the common Hilbert space. -/
def multiplier (u x : ℝ) := if x = 0 then 0 else Real.exp (-(u * (x⁻¹ - 1)))

@[simp] theorem multiplier_zero (u : ℝ) : multiplier u 0 = 0 := by simp [multiplier]

theorem heat_value {q : ℝ} (hl : 0 ≤ q) (u : ℝ) :
    multiplier u (1 + q)⁻¹ = Real.exp (-(u * q)) := by
  have h : 0 < 1 + q := by positivity
  simp [multiplier, h.ne']

theorem continuous_multiplier {u : ℝ} (hu : 0 < u) : ContinuousOn (multiplier u) (Icc 0 1) := by
  intro x hx
  by_cases he : x = 0
  · subst x
    apply ContinuousWithinAt.mono _ (Icc_subset_Ici_self : Icc (0:ℝ) 1 ⊆ Ici 0)
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, multiplier_zero]
    have ht : Tendsto (fun x : ℝ => u * (x⁻¹ - 1)) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_inv_nhdsGT_zero).const_mul_atTop hu
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [multiplier, (show 0 < y from hy).ne']
  · have hd : ContinuousAt (fun y : ℝ => Real.exp (-(u * (y⁻¹ - 1)))) x := by fun_prop
    apply ContinuousAt.continuousWithinAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds he] with y hy
    simp [multiplier, hy]

/-- Abstract real continuous functional calculus, including the common
space extension by zero. -/
theorem cfc_limit {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    {p : A → Prop} [IsometricContinuousFunctionalCalculus ℝ A p] [ContinuousStar A]
    {R : ℕ → A} {L : A} (h : Tendsto R atTop (𝓝 L))
    (hR : ∀ n, p (R n)) (hs : ∀ n, spectrum ℝ (R n) ⊆ Icc 0 1)
    (hL : p L) (hsL : spectrum ℝ L ⊆ Icc 0 1) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => cfc (multiplier u) (R n)) atTop (𝓝 (cfc (multiplier u) L)) :=
  h.cfc isCompact_Icc (multiplier u) (Eventually.of_forall hs) (Eventually.of_forall hR)
    hsL hL (continuous_multiplier hu)

end Heat

end Ordered.Charts
