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
public import Mathlib.Tactic.Basify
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
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! A bound on absolute integrals at every positive cutoff gives the limit on the union of the retained sets. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux

variable {R η : ℝ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {d f : X → ℝ}

def kept (d : X → ℝ) (η : ℝ) := {x | 0 < η ∧ η < d x}

theorem retained (hd : Measurable d) :
    AECover (μ.restrict {x | 0 < d x}) (𝓝[>] (0:ℝ)) (kept d) := by
  have hm (η : ℝ) : MeasurableSet (kept d η) := by
    by_cases hη : 0 < η
    · simpa [kept,hη] using measurableSet_lt (measurable_const (a := η)) hd
    simp [kept,hη]
  refine ⟨?_,hm⟩
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hd)] with x hx
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < d x from hx)))

theorem kept_eq (hd : Measurable d) (hη : 0 < η) :
    (μ.restrict {x | 0 < d x}).restrict (kept d η) = μ.restrict {x | η < d x} := by
  rw [show kept d η = {x | η < d x} by ext; simp [kept,hη],
    Measure.restrict_restrict (measurableSet_lt measurable_const hd),
    inter_eq_left.mpr (fun x hx => hη.trans hx)]

theorem removal (hd : Measurable d) (hi : IntegrableOn f {x | 0 < d x} μ) :
    Tendsto (fun η => ∫ x in {x | η < d x}, f x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in {x | 0 < d x}, f x ∂μ)) := by
  refine ((retained hd).integral_tendsto_of_countably_generated hi).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [kept_eq hd hη]

theorem removed (hd : Measurable d) (B : ℝ)
    (h : ∀ η : ℝ, 0 < η → IntegrableOn f {x | η < d x} μ ∧
      (∫ x in {x | η < d x}, |f x| ∂μ) ≤ B) :
    Tendsto (fun η => ∫ x in {x | η < d x}, f x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in {x | 0 < d x}, f x ∂μ)) := by
  refine removal hd ((retained hd).integrable_of_integral_norm_bounded B ?_ ?_)
  · intro η
    by_cases hη : 0 < η
    · rw [IntegrableOn,kept_eq hd hη]
      exact (h η hη).1
    simp [kept,hη]
  · filter_upwards [self_mem_nhdsWithin] with η hη
    rw [kept_eq hd hη]
    simpa only [Real.norm_eq_abs] using (h η hη).2

end Ordered.FiniteParts.Flux
end
