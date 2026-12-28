-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionStop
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
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Init

/-! Passage from uniformly square-integrable localizations to a single
density on infinite time paths, preserving the joint law of the start
and the innovation. No global Novikov condition is used. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Ω} {ρ : Measure Y}

def tilt (μ : Measure Ω) (w : Ω → ℝ) := μ.withDensity fun x => ENNReal.ofReal (w x)

lemma tilt_ac (μ : Measure Ω) (w : Ω → ℝ) : tilt μ w ≪ μ :=
  withDensity_absolutelyContinuous _ _

lemma tilt_probability {w : Ω → ℝ} (hi : Integrable w μ) (hp : ∀ x, 0 ≤ w x)
    (hw : (∫ x, w x ∂μ) = 1) : IsProbabilityMeasure (tilt μ w) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp), hw, ENNReal.ofReal_one]

lemma tilt_integral {w : Ω → ℝ} [IsFiniteMeasure (tilt μ w)]
    (hm : Measurable w) (hp : ∀ x, 0 ≤ w x) {A : Set Ω} (hA : MeasurableSet A) :
    IntegrableOn w A μ ∧ (tilt μ w).real A = ∫ x in A, w x ∂μ := by
  have hi := measure_ne_top (tilt μ w) A
  rw [tilt, withDensity_apply _ hA] at hi
  have hj := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hi
  refine ⟨hj.congr (ae_of_all _ fun x => ENNReal.toReal_ofReal (hp x)), ?_⟩
  rw [Measure.real, tilt, withDensity_apply _ hA,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable]

lemma tilt_local {w v : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ᵐ x ∂μ, x ∈ A → w x = v x) : tilt μ w A = tilt μ v A := by
  rw [tilt, tilt, withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_congr_ae (((ae_restrict_iff' hA).mpr h).mono
    fun x hx => congrArg ENNReal.ofReal hx)

lemma tilt_positive {w : Ω → ℝ} (hm : Measurable w) :
    ∀ᵐ x ∂tilt μ w, w x ≠ 0 := by
  rw [ae_iff]
  have ha : MeasurableSet {x | ¬ w x ≠ 0} :=
    (measurableSet_eq_fun hm measurable_const).compl.compl
  rw [tilt, withDensity_apply _ ha]
  have he : (fun x => ENNReal.ofReal (w x)) =ᵐ[μ.restrict {x | ¬ w x ≠ 0}] fun _ => 0 := by
    filter_upwards [ae_restrict_mem ha] with x hx
    rw [not_not.mp hx, ENNReal.ofReal_zero]
  rw [lintegral_congr_ae he, lintegral_zero]

lemma exhaust_le {B : ℕ → Set Ω} (hB : Monotone B) (h : ∀ᵐ x ∂μ, ∃ n, x ∈ B n)
    (A : Set Ω) {c : ENNReal} (hc : ∀ n, μ (A ∩ B n) ≤ c) : μ A ≤ c := by
  have hmono : Monotone (fun n => A ∩ B n) :=
    fun _ _ hmn => inter_subset_inter_right A (hB hmn)
  have he : (⋃ n, A ∩ B n) =ᵐ[μ] A := by
    filter_upwards [h] with x hx
    obtain ⟨n,hn⟩ := hx
    rw [mem_iUnion]
    exact ⟨fun ⟨_,ha,_⟩ => ha,fun ha => ⟨n,ha,hn⟩⟩
  rw [← measure_congr he, hmono.measure_iUnion]
  exact iSup_le hc

/-- Local path densities are compared on B n. Every bounded driver set
R k eventually forces the corresponding localized solution to stay in
B n. The two inequalities are proved on opposite probability spaces. -/
theorem localized_law [IsProbabilityMeasure ρ] {νn : ℕ → Measure Ω}
    {B : ℕ → Set Ω} {R : ℕ → Set Y} {Z : Ω → Y} {Zn : ℕ → Ω → Y}
    (hB : Monotone B) (hm : ∀ n, MeasurableSet (B n)) (hν : ∀ᵐ x ∂ν, ∃ n, x ∈ B n)
    (hR : Monotone R) (hr : ∀ k, MeasurableSet (R k)) (hρ : ∀ᵐ y ∂ρ, ∃ k, y ∈ R k)
    (hZ : Measurable Z) (hz : ∀ n, Measurable (Zn n))
    (hlaw : ∀ n, (νn n).map (Zn n) = ρ)
    (hlocal : ∀ n A, MeasurableSet A → A ⊆ B n → ν A = νn n A)
    (hagree : ∀ n, EqOn Z (Zn n) (B n))
    (hstay : ∀ k, ∃ n, Zn n ⁻¹' R k ⊆ B n) :
    IsProbabilityMeasure ν ∧ ν.map Z = ρ := by
  have hmap : ν.map Z = ρ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hZ hA]
    apply le_antisymm
    · refine exhaust_le hB hν _ fun n => ?_
      rw [hlocal n _ ((hA.preimage hZ).inter (hm n)) inter_subset_right,
        ← hlaw n, Measure.map_apply (hz n) hA]
      exact measure_mono fun x hx => show Zn n x ∈ A from (hagree n hx.2) ▸ hx.1
    · refine exhaust_le hR hρ _ fun k => ?_
      obtain ⟨n,hn⟩ := hstay k
      rw [← hlaw n, Measure.map_apply (hz n) (hA.inter (hr k)),
        ← hlocal n _ ((hA.inter (hr k)).preimage (hz n)) (fun _ hx => hn hx.2)]
      exact measure_mono fun x hx => show Z x ∈ A from (hagree n (hn hx.2)).symm ▸ hx.1
  refine ⟨⟨?_⟩, hmap⟩
  simpa [Measure.map_apply hZ] using congrArg (fun m : Measure Y => m univ) hmap

end Ordered.ScaleEvolution
end
