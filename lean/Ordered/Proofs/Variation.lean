-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Aesop.Main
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
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.MeasuredSets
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

-- Section 25, from continuous cylinder tests to measurable events.
-- The generating ring argument adapts QuarticField/DensityPass.lean of the author's earlier library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

@[expose] public section
noncomputable section
namespace Ordered.Variation

open MeasureTheory Filter Set
open scoped ENNReal symmDiff

/-- Approximation in symmetric difference under the sum measure controls both errors
with a single tolerance. -/
private theorem abs_measureReal_sub_le_of_approx {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d : ℝ}
    {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ T, MeasurableSet T ∧ (μ + ν) (T ∆ A) < ε ∧
      |μ.real T - ν.real T| ≤ d) :
    |μ.real A - ν.real A| ≤ d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT, hdiff, hbound⟩ := h _ (ENNReal.ofReal_pos.mpr hε)
  have herr : (μ + ν).real (T ∆ A) ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff.le).trans (ENNReal.toReal_ofReal hε.le).le
  rw [measureReal_add_apply] at herr
  have change_bound (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      |ρ.real T - ρ.real A| ≤ ρ.real (T ∆ A) :=
    abs_measureReal_sub_le_measureReal_symmDiff hT.nullMeasurableSet hA.nullMeasurableSet
  have htri := dist_triangle4_left (μ.real T) (ν.real T) (μ.real A) (ν.real A)
  simp only [Real.dist_eq] at htri
  exact htri.trans (add_le_add hbound ((add_le_add (change_bound μ) (change_bound ν)).trans herr))

/-- On a pseudometric space, a uniform bound on continuous tests with values in
[0,1] passes to every Borel event. -/
theorem abs_measureReal_sub_le_of_continuous {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d : ℝ}
    (h : ∀ g : E → ℝ, Continuous g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ d) :
    ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ d := by
  intro A hA
  refine abs_measureReal_sub_le_of_approx hA fun ε hε => ?_
  obtain ⟨K, hKA, hK, hdiff⟩ :=
    hA.exists_isClosed_sdiff_lt (measure_ne_top (μ + ν) A) hε.ne'
  refine ⟨K, hK.measurableSet, by rwa [symmDiff_of_le hKA], ?_⟩
  have hlim (ρ : Measure E) [IsFiniteMeasure ρ] :=
    tendsto_integral_thickenedIndicator_of_isClosed ρ hK (δs := fun n => (1 : ℝ) / (n + 1))
      (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto ((hlim μ).sub (hlim ν)).abs (Eventually.of_forall fun n => ?_)
  let g := thickenedIndicator (δ := (1 : ℝ) / (n + 1)) Nat.one_div_pos_of_nat K
  exact h (fun x => (g x : ℝ)) (NNReal.continuous_coe.comp g.continuous)
    fun x => ⟨NNReal.coe_nonneg _, thickenedIndicator_le_one _ _ _⟩

/-- A uniform event bound on a generating ring containing the whole space
extends to its generated σ-algebra, with the same constant. -/
theorem abs_measureReal_sub_le_of_ring {Ω : Type*} {m : MeasurableSpace Ω}
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d : ℝ} {S : Set (Set Ω)}
    (hS : IsSetRing S) (hu : univ ∈ S) (hg : m = MeasurableSpace.generateFrom S)
    (h : ∀ T ∈ S, |μ.real T - ν.real T| ≤ d) :
    ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ d := by
  intro A hA
  refine abs_measureReal_sub_le_of_approx hA fun ε hε => ?_
  obtain ⟨T, hT, hdiff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ + ν) hS ⟨{univ}, countable_singleton _, by simpa using hu, by simp⟩ hg hA hε
  exact ⟨T, hg.ge _ (MeasurableSpace.measurableSet_generateFrom hT), hdiff, h T hT⟩

/-- Section 25. A uniform bound for [0,1]-valued continuous cylinder tests bounds
the probability difference on every event of the product σ-algebra, for any index type.
The test with constant value zero already implies the stated nonnegativity of `d`. -/
theorem abs_measureReal_sub_le_of_continuous_cylinders {ι : Type*}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℝ} (_hd : 0 ≤ d)
    (h : ∀ (s : Finset ι) (g : (↥s → ℝ) → ℝ), Continuous g →
      (∀ y, g y ∈ Icc (0 : ℝ) 1) →
      |(∫ x, g (s.restrict x) ∂μ) - ∫ x, g (s.restrict x) ∂ν| ≤ d) :
    ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ d := by
  refine abs_measureReal_sub_le_of_ring isSetRing_measurableCylinders
    (univ_mem_measurableCylinders _) generateFrom_measurableCylinders.symm fun T hT => ?_
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders T).mp hT
  have hs := Finset.measurable_restrict (X := fun _ : ι => ℝ) s
  change |μ.real (s.restrict ⁻¹' B) - ν.real (s.restrict ⁻¹' B)| ≤ d
  rw [← map_measureReal_apply hs hB, ← map_measureReal_apply hs hB]
  refine abs_measureReal_sub_le_of_continuous (fun g hg hg₁ => ?_) B hB
  rw [integral_map hs.aemeasurable hg.aestronglyMeasurable,
    integral_map hs.aemeasurable hg.aestronglyMeasurable]
  exact h s g hg hg₁

end Ordered.Variation
