-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted from QuarticField.WeakMoment and QuarticField.WeakTilt.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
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
public import Mathlib.Topology.Sheaves.Init

/-! Weak convergence after multiplication by an unbounded, nonnegative
weight on the joint space. A common second moment suffices. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace Ordered.Truncation

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {D : X → ℝ} {B : ℝ}

def cap (D : X → ℝ) (k : ℝ) (x : X) := min (D x) k

omit [MeasurableSpace X] [BorelSpace X] in
theorem trunc (hd : Continuous D) (hp : ∀ x, 0 ≤ D x) {k : ℝ} (hk : 0 ≤ k) :
    ∃ g : X →ᵇ ℝ, ∀ x, g x = cap D k x := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (cap D k) (hd.min continuous_const) k ?_,
    fun _ => rfl⟩
  intro x
  rw [Real.norm_eq_abs,cap,abs_of_nonneg (le_min (hp x) hk)]
  exact min_le_right _ _

theorem moment_limit (h : Tendsto P atTop (𝓝 Q)) (hd : Continuous D) (hp : ∀ x, 0 ≤ D x)
    (hb : ∀ n, Integrable D (P n).toMeasure ∧ (∫ x, D x ∂(P n).toMeasure) ≤ B) :
    Integrable D Q.toMeasure ∧ (∫ x, D x ∂Q.toMeasure) ≤ B := by
  have he (k : ℕ) : (∫ x, cap D k x ∂Q.toMeasure) ≤ B := by
    obtain ⟨g,hg⟩ := trunc hd hp (Nat.cast_nonneg k)
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
    simp_rw [hg] at ht
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have hi := g.integrable (μ := (P n).toMeasure)
    rw [show (g : X → ℝ) = cap D k from funext hg] at hi
    exact (integral_mono hi (hb n).1 (fun x => min_le_left _ _)).trans (hb n).2
  have hB := (integral_nonneg (μ := (P 0).toMeasure) hp).trans (hb 0).2
  let u := fun (k : ℕ) x => ENNReal.ofReal (cap D k x)
  have hu (k) : Measurable (u k) := (hd.measurable.min measurable_const).ennreal_ofReal
  have hm : Monotone u := fun _ _ h x =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  have heq (x) : ENNReal.ofReal (D x) = ⨆ k, u k x := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_gt (D x)
      exact le_iSup_of_le k (by unfold u cap; rw [min_eq_left hk.le])
    · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hi : (∫⁻ x, ENNReal.ofReal (D x) ∂Q.toMeasure) ≤ ENNReal.ofReal B := by
    simp_rw [heq]
    rw [lintegral_iSup hu hm]
    refine iSup_le fun k => ?_
    have ha : 0 ≤ᵐ[Q.toMeasure] cap D k := ae_of_all _ fun x => le_min (hp x) (Nat.cast_nonneg _)
    obtain ⟨g,hg⟩ := trunc hd hp (Nat.cast_nonneg k)
    have hgi := g.integrable (μ := Q.toMeasure)
    rw [show (g : X → ℝ) = cap D k from funext hg] at hgi
    exact (ofReal_integral_eq_lintegral_ofReal hgi ha).symm.trans_le
      (ENNReal.ofReal_le_ofReal (he k))
  have ha : 0 ≤ᵐ[Q.toMeasure] D := ae_of_all _ hp
  have hi' : Integrable D Q.toMeasure :=
    ⟨hd.measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ha).mpr
      (hi.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hi' ha).trans_le hi)⟩

theorem trunc_error {k : ℝ} (hk : 0 < k) (hp : ∀ x, 0 ≤ D x)
    (hd : Continuous D) (f : X →ᵇ ℝ)
    (hi : Integrable (fun x => D x ^ 2) Q.toMeasure)
    (hb : (∫ x, D x ^ 2 ∂Q.toMeasure) ≤ B) :
    |(∫ x, D x*f x ∂Q.toMeasure) - (∫ x, cap D k x * f x ∂Q.toMeasure)| ≤ ‖f‖*B/k := by
  have hi' := ((memLp_two_iff_integrable_sq hd.measurable.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have he (x) : ‖D x*f x - cap D k x * f x‖ ≤ ‖f‖ * D x^2/k := by
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, cap]
    rcases le_total (D x) k with hx|hx
    · rw [min_eq_left hx, sub_self, abs_zero,zero_mul]; positivity
    · rw [min_eq_right hx, abs_of_nonneg (sub_nonneg.mpr hx)]
      have hm : |f x| ≤ ‖f‖ := f.norm_coe_le_norm _
      refine (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx)).trans ?_
      rw [le_div_iff₀ hk]
      linarith only [mul_nonneg (norm_nonneg f) (sq_nonneg (D x-k/2)),
        mul_nonneg (norm_nonneg f) (sq_nonneg k)]
  have prod {g : X → ℝ} (hg : Integrable g Q.toMeasure) :
      Integrable (fun x => g x * f x) Q.toMeasure := by
    simpa only [mul_comm] using hg.bdd_mul f.continuous.measurable.aestronglyMeasurable
      (c := ‖f‖) (ae_of_all _ f.norm_coe_le_norm)
  obtain ⟨g,hg⟩ := trunc hd hp hk.le
  have hgi := g.integrable (μ := Q.toMeasure)
  rw [show (g : X → ℝ) = cap D k from funext hg] at hgi
  have hh := norm_integral_le_of_norm_le ((hi.const_mul ‖f‖).div_const k) (ae_of_all _ he)
  rw [Real.norm_eq_abs,integral_sub (prod hi') (prod hgi),integral_div,integral_const_mul] at hh
  exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) hk.le)

theorem weighted_limit (h : Tendsto P atTop (𝓝 Q)) (hd : Continuous D) (hp : ∀ x, 0 ≤ D x)
    (hb : ∀ n, Integrable (fun x => D x ^ 2) (P n).toMeasure ∧
      (∫ x, D x ^ 2 ∂(P n).toMeasure) ≤ B) (f : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, D x*f x ∂(P n).toMeasure) atTop (𝓝 (∫ x, D x*f x ∂Q.toMeasure)) := by
  obtain ⟨hi,hq⟩ := moment_limit h (hd.pow 2) (fun _ => sq_nonneg _) hb
  have hB := (integral_nonneg (μ := Q.toMeasure) (fun x => sq_nonneg (D x))).trans hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let k := (4*‖f‖*B+1)/ε
  have hk : 0 < k := by unfold k; positivity
  have he : ‖f‖*B/k ≤ ε/4 := by
    rw [div_le_iff₀ hk]
    unfold k; field_simp; linarith
  obtain ⟨g,hg⟩ := trunc hd hp hk.le
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (g*f)
  simp_rw [mul_apply,hg] at hh
  filter_upwards [Metric.tendsto_nhds.mp hh _ (half_pos hε)] with n ht
  have a := trunc_error hk hp hd f (hb n).1 (hb n).2
  have b := trunc_error hk hp hd f hi hq
  rw [Real.dist_eq, abs_lt] at ht ⊢
  constructor <;> linarith only [he, ht.1, ht.2, (abs_le.mp a).1, (abs_le.mp a).2,
    (abs_le.mp b).1, (abs_le.mp b).2]

end Ordered.Truncation
end
