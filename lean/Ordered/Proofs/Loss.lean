-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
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
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.CondVar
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

-- Reverse martingale loss for finite chains.
/-!
# Reverse martingale loss in Section 25

The law of total variance gives the exact loss for each pair of nested
σ-fields. Only the two endpoint comparisons in `telescope` incur inequalities.
-/

@[expose] public section

noncomputable section

namespace Ordered.Loss

open MeasureTheory ProbabilityTheory

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)

-- Infer the ambient σ-field from μ even when other σ-fields are in scope.
variable {mΩ} in
/-- The variance retained by conditioning on `m`, centered at the original mean. -/
def energy (F : Ω → ℝ) (m : MeasurableSpace Ω) : ℝ :=
  ∫ x, (μ[F | m] x - (∫ y, F y ∂μ)) ^ 2 ∂μ

theorem energy_nonneg (F : Ω → ℝ) (m : MeasurableSpace Ω) :
    0 ≤ energy μ F m :=
  integral_nonneg fun _ => sq_nonneg _

variable [IsProbabilityMeasure μ] (F : Ω → ℝ)

theorem integrable_energy_integrand (hf : MemLp F 2 μ) (m : MeasurableSpace Ω) :
    Integrable (fun x => (μ[F | m] x - (∫ y, F y ∂μ)) ^ 2) μ :=
  ((hf.condExp (m := m) one_le_two).sub (memLp_const (∫ y, F y ∂μ))).integrable_sq

omit [IsProbabilityMeasure μ] in
theorem integrable_sq_increment (hf : MemLp F 2 μ) (A B : MeasurableSpace Ω) :
    Integrable (fun x => (μ[F | B] x - μ[F | A] x) ^ 2) μ :=
  ((hf.condExp (m := B) one_le_two).sub (hf.condExp (m := A) one_le_two)).integrable_sq

theorem energy_eq_variance_condExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    energy μ F m = Var[μ[F | m]; μ] := by
  rw [variance_eq_integral integrable_condExp.aemeasurable, integral_condExp hm]
  rfl

/-- Total variance with any almost surely equal version of the conditional mean. -/
theorem integral_sq_sub_eq_variance_sub (hf : MemLp F 2 μ) {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {G : Ω → ℝ} (hG : μ[F | m] =ᵐ[μ] G) :
    (∫ x, (G x - F x) ^ 2 ∂μ) = Var[F; μ] - Var[G; μ] := by
  rw [← variance_congr hG, eq_sub_iff_add_eq, ← integral_condVar_add_variance_condExp hm hf,
    condVar, integral_condExp hm]
  congr 1
  apply integral_congr_ae
  filter_upwards [hG] with x hx
  rw [← hx]
  exact sub_sq_comm _ _

theorem energy_le_variance (hf : MemLp F 2 μ) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    energy μ F m ≤ Var[F; μ] := by
  rw [energy_eq_variance_condExp (mΩ := mΩ) μ F hm, ← sub_nonneg,
    ← integral_sq_sub_eq_variance_sub (mΩ := mΩ) μ F hf hm Filter.EventuallyEq.rfl]
  exact integral_nonneg fun _ => sq_nonneg _

theorem energy_le (hf : MemLp F 2 μ) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    energy μ F m ≤ ∫ x, (F x - (∫ y, F y ∂μ)) ^ 2 ∂μ := by
  rw [← variance_eq_integral hf.aemeasurable]
  exact energy_le_variance (mΩ := mΩ) μ F hf hm

/-- The squared increment from the finer field `A` to the coarser field `B`. -/
theorem integral_sq_sub_condExp_eq (hf : MemLp F 2 μ) {A B : MeasurableSpace Ω}
    (hA : A ≤ mΩ) (hBA : B ≤ A) :
    (∫ x, (μ[F | B] x - μ[F | A] x) ^ 2 ∂μ) = energy μ F A - energy μ F B := by
  rw [energy_eq_variance_condExp (mΩ := mΩ) μ F hA,
    energy_eq_variance_condExp (mΩ := mΩ) μ F (hBA.trans hA)]
  exact integral_sq_sub_eq_variance_sub (mΩ := mΩ) μ _ (hf.condExp one_le_two)
    (hBA.trans hA) (condExp_condExp_of_le hBA hA)

theorem energy_mono (hf : MemLp F 2 μ) {A B : MeasurableSpace Ω}
    (hA : A ≤ mΩ) (hBA : B ≤ A) :
    energy μ F B ≤ energy μ F A := by
  rw [← sub_nonneg, ← integral_sq_sub_condExp_eq (mΩ := mΩ) μ F hf hA hBA]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem le_ambient {M : ℕ → MeasurableSpace Ω} {N : ℕ}
    (h0 : M 0 ≤ mΩ) (hM : ∀ j < N, M (j + 1) ≤ M j) {j : ℕ} (hj : j ≤ N) :
    M j ≤ mΩ := by
  induction j with
  | zero => exact h0
  | succ j ih => exact (hM j hj).trans (ih (Nat.le_of_succ_le hj))

/-- Exact telescoping for the first `N` steps of a decreasing chain. -/
theorem telescope_eq (hf : MemLp F 2 μ) (M : ℕ → MeasurableSpace Ω) (N : ℕ)
    (h0 : M 0 ≤ mΩ) (hM : ∀ j < N, M (j + 1) ≤ M j) :
    (∑ j ∈ Finset.range N, ∫ x, (μ[F | M (j + 1)] x - μ[F | M j] x) ^ 2 ∂μ) =
      energy μ F (M 0) - energy μ F (M N) := by
  refine Eq.trans ?_ (Finset.sum_range_sub' (fun j => energy μ F (M j)) N)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact integral_sq_sub_condExp_eq μ F hf (le_ambient h0 hM hj'.le) (hM j hj')

/-- Section 25. The mean square increments are bounded by the energy loss
between any fields enclosing the ends of the reverse martingale. -/
theorem telescope (hf : MemLp F 2 μ) (M : ℕ → MeasurableSpace Ω) (N : ℕ)
    {A B : MeasurableSpace Ω} (hA : A ≤ mΩ) (h0 : M 0 ≤ A) (hB : B ≤ M N)
    (hM : ∀ j < N, M (j + 1) ≤ M j) :
    (∑ j ∈ Finset.range N, ∫ x, (μ[F | M (j + 1)] x - μ[F | M j] x) ^ 2 ∂μ) ≤
      energy μ F A - energy μ F B := by
  have hN : M N ≤ mΩ := le_ambient (mΩ := mΩ) (h0.trans hA) hM le_rfl
  rw [telescope_eq (mΩ := mΩ) μ F hf M N (h0.trans hA) hM]
  exact sub_le_sub (energy_mono (mΩ := mΩ) μ F hf hA h0) (energy_mono (mΩ := mΩ) μ F hf hN hB)

end Ordered.Loss
