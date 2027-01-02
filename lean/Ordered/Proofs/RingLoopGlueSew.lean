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

/-! Section 22, sewing. Integrals over a path made from its ends and an
independent bridge, and over two paths that share the ends and have
independent bridges. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Ordered.RingLoop.Cut

variable {Ω X W Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {e : Ω → X} {B B' : Ω → W} {A : X → W → Y} {f g : Y → ℝ≥0∞}

/-- The average of a path functional over the bridge, at given ends. -/
def average (β : Measure W) (A : X → W → Y) (f : Y → ℝ≥0∞) (x : X) := ∫⁻ y, f (A x y) ∂β

theorem average_meas {β : Measure W} [SFinite β] (hA : Measurable (Function.uncurry A))
    (hf : Measurable f) : Measurable (average β A f) :=
  (hf.comp hA).lintegral_prod_right'

/-- Weighting the paths by f weights the law of the ends by its bridge average. -/
theorem weighted_ends (he : Measurable e) (hB : Measurable B) (hi : IndepFun e B μ)
    (hA : Measurable (Function.uncurry A)) (hf : Measurable f) :
    (μ.withDensity (fun ω => f (A (e ω) (B ω)))).map e =
      (μ.map e).withDensity (average (μ.map B) A f) := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hB.aemeasurable).mp hi
  have hF : Measurable (fun p : X × W => f (A p.1 p.2)) := hf.comp hA
  ext s hs
  have h := setLIntegral_map (μ := μ) (hs.prod MeasurableSet.univ) hF (he.prodMk hB)
  rw [hp,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ hF.aemeasurable] at h
  rw [Measure.map_apply he hs,withDensity_apply _ (he hs),withDensity_apply _ hs]
  refine Eq.trans ?_ h.symm
  congr 2
  ext ω
  simp

/-- Two paths with common ends and independent bridges. -/
theorem two_halves (he : Measurable e) (hB : Measurable B) (hB' : Measurable B')
    (hi : IndepFun e (fun ω => (B ω,B' ω)) μ) (hj : IndepFun B B' μ)
    (hA : Measurable (Function.uncurry A)) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, f (A (e ω) (B ω)) * g (A (e ω) (B' ω)) ∂μ =
      ∫⁻ x, average (μ.map B) A f x * average (μ.map B') A g x ∂μ.map e := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable
    (hB.prodMk hB').aemeasurable).mp hi
  rw [(indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hB'.aemeasurable).mp hj] at hp
  have h₁ : Measurable (fun p : X × W × W => f (A p.1 p.2.1)) :=
    (hf.comp hA).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun p : X × W × W => g (A p.1 p.2.2)) :=
    (hg.comp hA).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h := lintegral_map (μ := μ) (h₁.mul h₂) (he.prodMk (hB.prodMk hB'))
  rw [hp,lintegral_prod _ (h₁.mul h₂).aemeasurable] at h
  refine h.symm.trans (lintegral_congr fun x => ?_)
  exact lintegral_prod_mul (hf.comp (hA.comp measurable_prodMk_left)).aemeasurable
    (hg.comp (hA.comp measurable_prodMk_left)).aemeasurable

end Ordered.RingLoop.Cut
end
