-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Aesop.Main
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
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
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
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Init

/-! # Compactness of the joint field and scalar laws

The first marginal converges weakly and
the second has a uniformly bounded exponential moment.
-/

@[expose] public section

noncomputable section

namespace Ordered.Tight

open Filter MeasureTheory Set Topology

/-- The countable real coordinates used to encode the field. -/
abbrev X := ℕ → ℕ → ℝ

/-- Markov's inequality on the joint law controls the tails of its second marginal. -/
theorem snd_tail_le {E : Type*} [MeasurableSpace E] (μ : ProbabilityMeasure (E × ℝ))
    {C : ℝ} (hint : Integrable (fun x => Real.exp |x.2|) μ.toMeasure)
    (hle : (∫ x, Real.exp |x.2| ∂μ.toMeasure) ≤ C) (R : ℝ) :
    μ.toMeasure.snd (Icc (-R) R)ᶜ ≤ ENNReal.ofReal (C / Real.exp R) := by
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg
    (f := fun x : E × ℝ => Real.exp |x.2|)
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp R)).trans hle
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos R)] at hmarkov
  have hbound := ENNReal.ofReal_le_ofReal hmarkov
  rw [ofReal_measureReal] at hbound
  rw [Measure.snd_apply measurableSet_Icc.compl]
  refine (measure_mono ?_).trans hbound
  intro x hx
  exact Real.exp_le_exp.mpr (le_of_not_ge fun hx' => hx (abs_le.mp hx'))

/-- Weak convergence makes the first marginals tight by the converse of Prokhorov.
The scalar tail bound supplies tightness of the second marginals. -/
theorem isTight_joint {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [PolishSpace E] [BorelSpace E] (J : ℕ → ProbabilityMeasure (E × ℝ))
    (ν : ProbabilityMeasure E)
    (h : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 ν))
    (hb : ∃ C : ℝ, ∀ n, Integrable (fun x => Real.exp |x.2|) (J n).toMeasure ∧
      (∫ x, Real.exp |x.2| ∂(J n).toMeasure) ≤ C) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range J) := by
  rw [← range_comp]
  refine IsTightMeasureSet.prodMk ?_ ?_
  · let := TopologicalSpace.upgradeIsCompletelyMetrizable E
    have ht : IsTightMeasureSet
        (ProbabilityMeasure.toMeasure '' range (fun n => (J n).map Prod.fst)) :=
      isTightMeasureSet_of_isCompact_closure
        (h.isCompact_insert_range.closure_of_subset (subset_insert _ _))
    rw [← range_comp] at ht ⊢
    exact ht
  · rw [← range_comp]
    obtain ⟨C, hC⟩ := hb
    have hlim : Tendsto (fun R => C / Real.exp R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
    have hlim' := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at hlim'
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    obtain ⟨R, hR⟩ := (hlim'.eventually_lt_const hε).exists
    refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (snd_tail_le (J n) (hC n).1 (hC n).2 R).trans hR.le

/-- The joint laws of the coded field and real observable have a weakly
convergent subsequence. No independence between the coordinates is needed. -/
theorem exists_joint_subseq (J : ℕ → ProbabilityMeasure (X × ℝ)) (ν : ProbabilityMeasure X)
    (h : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 ν))
    (hb : ∃ C : ℝ, ∀ n, Integrable (fun x => Real.exp |x.2|) (J n).toMeasure ∧
      (∫ x, Real.exp |x.2| ∂(J n).toMeasure) ≤ C) :
    ∃ (J' : ProbabilityMeasure (X × ℝ)) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (J ∘ σ) atTop (𝓝 J') := by
  have hc : IsCompact (closure (range J)) :=
    isCompact_closure_of_isTightMeasureSet (isTight_joint J ν h hb)
  obtain ⟨J', _, σ, hσ, hlim⟩ :=
    hc.tendsto_subseq (x := J) (fun n => subset_closure (mem_range_self n))
  exact ⟨J', σ, hσ, hlim⟩

end Ordered.Tight
