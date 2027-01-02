-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Uniqueness of integrable signed densities from real-frequency characters. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Spectrum

variable {ω ξ t : ℝ} {f g : ℝ → ℝ}

def wave (ξ t : ℝ) := Complex.exp (ξ * t * Complex.I)
def coef (f : ℝ → ℝ) (ξ : ℝ) := ∫ t, (f t:ℂ) * wave ξ t

theorem wave_cont (ξ : ℝ) : Continuous (wave ξ) := by unfold wave; fun_prop
theorem wave_unit (ξ t : ℝ) : ‖wave ξ t‖ = 1 := by simp [wave,Complex.norm_exp]

theorem prod_int (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun t => (f t:ℂ) * wave ξ t) := by
  refine hf.norm.mono' (hf.ofReal.aestronglyMeasurable.mul
    (wave_cont ξ).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul,wave_unit,mul_one,Complex.norm_real]

def pos (f : ℝ → ℝ) := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem finite_pos (hf : Integrable f) : IsFiniteMeasure (pos f) := by
  refine ⟨?_⟩
  rw [pos,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lt_of_le_of_lt (lintegral_mono (fun x => Real.ofReal_le_eNorm (f x))) hf.hasFiniteIntegral

theorem transform_pos (hf : Integrable f) (ξ : ℝ) :
    charFun (pos f) ξ = coef (fun x => max (f x) 0) ξ := by
  rw [charFun_apply_real,pos,integral_withDensity_eq_integral_toReal_smul₀
    hf.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal',Complex.real_smul]
  rfl

theorem zero (hf : Integrable f) (h : ∀ ξ, coef f ξ = 0) : f =ᵐ[volume] fun _ => 0 := by
  have hp := finite_pos hf
  have hn := finite_pos hf.neg
  have he : pos f = pos (-f) := by
    apply Measure.ext_of_charFun
    ext1 ξ
    rw [transform_pos hf,transform_pos hf.neg]
    apply sub_eq_zero.mp
    unfold coef
    have h1 : Integrable (fun x => max (f x) 0) := hf.sup (integrable_zero _ _ _)
    have h2 : Integrable (fun x => max ((-f) x) 0) := hf.neg.sup (integrable_zero _ _ _)
    rw [← integral_sub (prod_int h1 ξ) (prod_int h2 ξ),← h ξ]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← sub_mul,← Complex.ofReal_sub,Pi.neg_apply,show max (f t) 0 - max (-f t) 0 = f t by
      rcases le_total (f t) 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring]
  have hi : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ∞ := by
    have h := (measure_ne_top (pos f) univ)
    rwa [pos,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  have hh := (withDensity_eq_iff hf.aemeasurable.ennreal_ofReal
    hf.neg.aemeasurable.ennreal_ofReal hi).mp he
  filter_upwards [hh] with x hx
  have hv := congrArg ENNReal.toReal hx
  simp only [Pi.neg_apply, ENNReal.toReal_ofReal'] at hv
  rcases le_total (f x) 0 with he|he
  · rw [max_eq_right he,max_eq_left (neg_nonneg.mpr he)] at hv
    linarith
  · rw [max_eq_left he,max_eq_right (neg_nonpos.mpr he)] at hv
    exact hv

theorem unique (hf : Integrable f) (hg : Integrable g) (h : ∀ ξ, coef f ξ = coef g ξ) :
    f =ᵐ[volume] g := by
  have hh (ξ : ℝ) : coef (f-g) ξ = 0 := by
    simp only [coef,Pi.sub_apply,Complex.ofReal_sub,sub_mul]
    rw [integral_sub (prod_int hf ξ) (prod_int hg ξ)]
    exact sub_eq_zero.mpr (h ξ)
  exact (zero (hf.sub hg) hh).mono fun _ hx => sub_eq_zero.mp hx

end Ordered.FiniteParts.Flux.Spectrum
end
