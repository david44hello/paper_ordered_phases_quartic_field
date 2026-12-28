-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorDensity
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
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Std.Internal.Order.Automation

/-! Section 22. Recovering the free endpoint density from finite
coordinate likelihoods, including identification on the full sigma field. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

variable {Z : Type} [m : MeasurableSpace Z] {ν ρ : Measure Z}
    [IsProbabilityMeasure ν] {p : ℝ≥0∞} {f : ℕ → Z → ℝ}

theorem uniform_one (hf : ∀ n, AEStronglyMeasurable (f n) ν)
    (hp : 1 < p) (hp' : p ≠ ∞) (hb : (⨆ n, eLpNorm (f n) p ν) < ∞) :
    UniformIntegrable f 1 ν := by
  let B := ⨆ n, eLpNorm (f n) p ν
  have h₁ (n) : eLpNorm (f n) 1 ν ≤ B :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp.le).trans (le_iSup (fun i => eLpNorm (f i) p ν) n)
  refine ⟨unifIntegrable_iff_tendsto.mpr ?_, (iSup_le h₁).trans_lt hb⟩
  let r := 1 / (1:ℝ≥0∞).toReal - 1 / p.toReal
  have hpr : 1 < p.toReal := by simpa using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').mpr hp
  have hr : 0 < r := by
    simpa [r] using (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_one hpr))
  have ht : Tendsto (fun ε : ℝ≥0∞ => B * ε ^ r) (𝓝 0) (𝓝 0) := by
    have ht := ((ENNReal.continuous_const_mul (ne_of_lt hb)).comp
      (ENNReal.continuous_rpow_const (y := r))).tendsto 0
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr,mul_zero] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro ε
  refine iSup_le fun n => iSup_le fun s => iSup_le fun _ => iSup_le fun hs => ?_
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le (hf n).restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (le_iSup (fun i => eLpNorm (f i) p ν) n))
    (ENNReal.rpow_le_rpow hs hr.le)

/-- Consistency with the given free endpoint law implies the martingale
property. The moment bound gives uniform integrability and a full density. -/
theorem from_stages [IsFiniteMeasure ρ] (ℱ : Filtration ℕ m)
    (hgen : (⨆ n, ℱ n) = m) (had : StronglyAdapted ℱ f)
    (hn : ∀ n z, 0 ≤ f n z)
    (hrect : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ z in s, ENNReal.ofReal (f n z) ∂ν)
    (hp : 1 < p) (hp' : p ≠ ∞) (hb : (⨆ n, eLpNorm (f n) p ν) < ∞) :
    ρ ≪ ν ∧ MemLp (fun z => (ρ.rnDeriv ν z).toReal) p ν := by
  have hf (n) := ((had n).mono (ℱ.le n)).aestronglyMeasurable (μ := ν)
  have hi (n) : Integrable (f n) ν :=
    ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).mpr
      ((le_iSup (fun i => eLpNorm (f i) p ν) n).trans_lt hb)).integrable hp.le
  have he (n) (s : Set Z) (hs : MeasurableSet[ℱ n] s) :
      ρ s = ENNReal.ofReal (∫ z in s, f n z ∂ν) := by
    rw [hrect n s hs, ofReal_integral_eq_lintegral_ofReal (hi n).integrableOn
      (ae_of_all _ (hn n))]
  have hmart : Martingale f ℱ ν := by
    apply martingale_of_setIntegral_eq_succ had hi
    intro n s hs
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hn n))
      (integral_nonneg (hn (n+1)))).mp
    exact (he n s hs).symm.trans (he _ s (ℱ.mono (Nat.le_succ n) s hs))
  let g := ℱ.limitProcess f ν
  have hu := uniform_one hf hp hp' hb
  have hg : MemLp g p ν := hmart.submartingale.memLp_limitProcess hb (zero_lt_one.trans hp).ne'
  have hg₀ : 0 ≤ᵐ[ν] g := by
    filter_upwards [hmart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hu] with z hz
    exact ge_of_tendsto hz (Eventually.of_forall fun n => hn n z)
  have ha (n) (s : Set Z) (hs : MeasurableSet[ℱ n] s) :
      ρ s = ν.withDensity (fun z => ENNReal.ofReal (g z)) s := by
    rw [he n s hs, withDensity_apply _ (ℱ.le n s hs),
      ← ofReal_integral_eq_lintegral_ofReal (hg.integrable hp.le).integrableOn
        (ae_restrict_of_ae hg₀)]
    congr 1
    rw [← setIntegral_condExp (ℱ.le n) (hg.integrable hp.le) hs]
    exact integral_congr_ae (ae_restrict_of_ae (hmart.ae_eq_condExp_limitProcess hu n))
  have hpi : IsPiSystem {s | ∃ n, MeasurableSet[ℱ n] s} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun n => (ℱ n).isPiSystem_measurableSet)
      fun _ _ => ℱ.mono
  have hd : ρ = ν.withDensity (fun z => ENNReal.ofReal (g z)) := by
    refine ext_of_generate_finite _ (hgen.symm.trans
      (MeasurableSpace.measurableSpace_iSup_eq ℱ)) hpi ?_ (ha 0 univ MeasurableSet.univ)
    rintro s ⟨n,hs⟩
    exact ha n s hs
  rw [hd]
  refine ⟨withDensity_absolutelyContinuous _ _, MemLp.ae_eq ?_ hg⟩
  filter_upwards [Measure.rnDeriv_withDensity₀ ν
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal, hg₀] with z hz hnz
  rw [hz, ENNReal.toReal_ofReal hnz]

end Ordered.LineOperator
end
