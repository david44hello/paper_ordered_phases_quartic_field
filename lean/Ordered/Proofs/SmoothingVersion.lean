-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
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


@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-! The uncountable product of smear coordinates does not have a jointly
measurable evaluation. Approximate the parameter by simple functions and
retain the true evaluations wherever the sample path is continuous. -/

section Version

variable {Ω : Type} {Y : Type} [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]

def sample (n : ℕ) : SimpleFunc Y Y :=
  (measurable_id (α := Y)).stronglyMeasurable.approx n

private theorem sample_tendsto (a : Y) :
    Tendsto (fun n => sample n a) atTop (𝓝 a) :=
  measurable_id.stronglyMeasurable.tendsto_approx a

/-- Truncate the sequential version so its range is independent of the
behavior of the unreconstructed field. -/
def version (F : Ω → Y → ℝ) (X : Ω) (y : Y) : ℝ :=
  max 0 (min 1 (limsup (fun n => F X (sample n y)) atTop))

theorem version_mem (F : Ω → Y → ℝ) (X : Ω) (y : Y) :
    version F X y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem version_eq {F : Ω → Y → ℝ} {X : Ω} {y : Y}
    (hc : ContinuousAt (F X) y) (hb : F X y ∈ Icc (0 : ℝ) 1) :
    version F X y = F X y := by
  unfold version
  have h : Tendsto (fun n => F X (sample n y)) atTop (𝓝 (F X y)) := hc.tendsto.comp (sample_tendsto y)
  rw [h.limsup_eq, min_eq_right hb.2, max_eq_right hb.1]


theorem version_measurable [MeasurableSpace Ω] {F : Ω → Y → ℝ}
    (hm : ∀ y, Measurable (fun X => F X y)) : Measurable (version F).uncurry := by
  refine measurable_const.max (measurable_const.min (Measurable.limsup fun n => ?_))
  exact ((sample n).comp Prod.snd measurable_snd).measurable_bind
    (fun a p => F p.1 a) (fun a => (hm a).comp measurable_fst)

theorem version_measurable_right (F : Ω → Y → ℝ) (X : Ω) :
    Measurable (version F X) := by
  refine measurable_const.max (measurable_const.min (Measurable.limsup fun n => ?_))
  exact (sample n).measurable_bind (fun a _ => F X a) (fun _ => measurable_const)

end Version

end Ordered.Smoothing
end
