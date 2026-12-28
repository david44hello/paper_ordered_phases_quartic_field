-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTrace
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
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
public import Mathlib.Topology.Sheaves.Init

/-! Differentiation of finite strip integrals. For exponential
families on the entire real line, two nearby parameters supply an
integrable bound, also for signed insertions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

open Real

variable {Ω : Type}

/-- Propagation of a scalar field couples linearly to A. -/
def Exponential (F : ℝ → Ω → ℝ) (A : Ω → ℝ) : Prop :=
  ∀ x y u, F x u = F y u * exp ((x-y)*A u)

namespace Exponential

variable {F : ℝ → Ω → ℝ} {A : Ω → ℝ} (h : Exponential F A)
include h

theorem mul (B : Ω → ℝ) : Exponential (fun x u => F x u * B u) A := by
  intro x y u
  dsimp only
  rw [h x y u]
  ring

theorem point (x : ℝ) (u : Ω) :
    HasDerivAt (fun t => F t u) (F x u * A u) x := by
  have he : (fun t => F t u) = fun t => F x u * exp ((t-x)*A u) := funext fun t => h t x u
  rw [he]
  simpa using (((((hasDerivAt_id' x).sub_const x).mul_const (A u)).exp).const_mul (F x u))

theorem bound (t x : ℝ) (hx : x ∈ Ioo (t-1) (t+1)) (u : Ω) :
    ‖F x u * A u‖ ≤ ‖F (t+2) u‖ + ‖F (t-2) u‖ := by
  rw [norm_mul,Real.norm_eq_abs (A u)]
  rcases le_total 0 (A u) with ha|ha
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    rw [h (t+2) x u,norm_mul,Real.norm_of_nonneg (exp_pos _).le,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [hx.2, Real.add_one_le_exp ((t+2-x)*A u)]) (norm_nonneg _)
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    rw [h (t-2) x u,norm_mul,Real.norm_of_nonneg (exp_pos _).le,abs_of_nonpos ha]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [hx.1, Real.add_one_le_exp ((t-2-x)*A u)]) (norm_nonneg _)

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem derivative (ha : Measurable A) (hi : ∀ t, Integrable (F t) μ) (t : ℝ) :
    Integrable (fun u => F t u * A u) μ ∧
    HasDerivAt (fun x => ∫ u, F x u ∂μ) (∫ u, F t u * A u ∂μ) t := by
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun x u => F x u * A u) (bound := fun u => ‖F (t+2) u‖ + ‖F (t-2) u‖)
    (Ioo_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (Eventually.of_forall fun x => (hi x).1) (hi t)
    ((hi t).1.mul ha.aestronglyMeasurable)
    (ae_of_all _ fun u x hx => h.bound t x hx u)
    ((hi _).norm.add (hi _).norm) (ae_of_all _ fun u x _ => h.point x u)

theorem second (ha : Measurable A) (hi : ∀ t, Integrable (F t) μ) (t : ℝ) :
    Integrable (fun u => F t u * A u ^ 2) μ := by
  simp only [pow_two,← mul_assoc]
  exact ((h.mul A).derivative ha (fun s => (h.derivative ha hi s).1) t).1

end Exponential

/-- Twice applying the one-dimensional mean value theorem to the two
directions gives precisely the desired rectangle increment. -/
theorem rectangle_of_derivatives {f g h : ℝ → ℝ → ℝ} {C : ℝ}
    (hx : ∀ x y, HasDerivAt (fun s => f s y) (g x y) x)
    (hy : ∀ x y, HasDerivAt (g x) (h x y) y)
    (hC : ∀ x y, h x y ≤ C) :
    f 1 1 + f 0 0 - f 1 0 - f 0 1 ≤ C := by
  let a := fun x => f x 1 - f x 0
  let b := fun x => g x 1 - g x 0
  have ha (x) : HasDerivAt a (b x) x := (hx x 1).sub (hx x 0)
  obtain ⟨x,_,he⟩ := exists_hasDerivAt_eq_slope a b zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt).continuousOn (fun t _ => ha t)
  obtain ⟨y,_,he'⟩ := exists_hasDerivAt_eq_slope (g x) (h x) zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hy x t).continuousAt).continuousOn
    (fun t _ => hy x t)
  simp only [a,b,sub_zero,div_one] at he he'
  linarith [hC x y]

end Ordered.ThermalInfo
end
