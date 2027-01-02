-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRegularRows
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
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Keep a positive heat-time exponent when pairing one field increment with an arbitrary square-integrable factor. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real Charts
namespace Cubic
variable {t x y : ℝ}

def small (t : ℝ) := t^((1:ℝ)/256)

lemma elementary (x y : ℝ) : |x*y| ≤ (x^2 + 1) + y^128 := by
  have hy : y^2 ≤ 1 + y^128 := by
    rw [← sq_abs y,← (show Even 128 by decide).pow_abs y]
    rcases le_total |y| 1 with hl|hl
    · exact (pow_le_one₀ (abs_nonneg _) hl).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hl (by decide : 2 ≤ 128)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [abs_mul]
  nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,hy,show 0 ≤ y^128 by positivity]

lemma split_le (x y : ℝ) {e : ℝ} (he : 0 < e) :
    |x*y| ≤ e * (x^2 + 1) + (e^127)⁻¹ * y^128 := by
  have h := mul_le_mul_of_nonneg_left (elementary x (y/e)) he.le
  rw [← mul_div_assoc,abs_div,abs_of_pos he,mul_div_cancel₀ _ he.ne',mul_add,div_pow] at h
  refine h.trans_eq ?_
  congr 1
  rw [show (128:ℕ) = 127+1 by rfl,pow_succ e]
  field_simp

lemma balance (ht : 0 < t) : (small t ^ 127)⁻¹ * √t = small t := by
  rw [small,← rpow_mul_natCast ht.le,← rpow_neg ht.le,sqrt_eq_rpow,← rpow_add ht]
  norm_num

theorem expectation [IsProbabilityMeasure γ] {C : ℝ} {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y) (hX : Integrable (fun z => X z^2) γ)
    (hY : Integrable (fun z => Y z^128) γ) (hb : (∫ z, X z^2 ∂γ) ≤ C)
    {e : ℝ} (he : 0 < e) :
    Integrable (fun z => |X z*Y z|) γ ∧
    (∫ z, |X z*Y z| ∂γ) ≤ e * (C+1) + (e^127)⁻¹ * (∫ z, Y z^128 ∂γ) := by
  have ha := hX.add (integrable_const (1:ℝ))
  have hh := (ha.const_mul e).add (hY.const_mul ((e^127)⁻¹))
  have hi : Integrable (fun z => |X z*Y z|) γ := by
    refine hh.mono' (hx.mul hy).abs.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact split_le _ _ he
  refine ⟨hi,(integral_mono hi hh (fun z => split_le (X z) (Y z) he)).trans ?_⟩
  erw [integral_add (ha.const_mul e) (hY.const_mul _),integral_const_mul,integral_const_mul,
    integral_add hX (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) he.le) le_rfl

end Cubic

end Ordered.ScaleEvolution
end
