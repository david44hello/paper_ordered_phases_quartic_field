-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Finite
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Integral.Pi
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
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Independent observation noise. The diagonal Gaussian density uses
the reciprocal site volumes as variances. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology

namespace Noise

variable {I : Type} [Fintype I] (w : I → ℝ)

def energy (x : I → ℝ) := ∑ i, w i/2*(x i)^2
def raw (x : I → ℝ) := Real.exp (-energy w x)
def norm := ∫ x : I → ℝ, raw w x
def pdf (x : I → ℝ) := (norm w)⁻¹ * raw w x
def law : Measure (I → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (pdf w x))

lemma cont : Continuous (raw w) := by unfold raw energy; fun_prop
lemma pdf_cont : Continuous (pdf w) := continuous_const.mul (cont w)

variable {w} (hw : ∀ i, 0 < w i)

include hw in
theorem norm_pos : 0 < norm w := by
  let f := fun i t => Real.exp (-(w i/2) * t^2)
  have hp : 0 < (∫ x : I → ℝ, (∏ i, f i (x i))
      ∂(Measure.pi (fun _ : I => (volume : Measure ℝ)))) := by
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_pos fun i _ => ?_
    change 0 < ∫ t : ℝ, Real.exp (-(w i/2) * t^2)
    rw [integral_gaussian]
    have := hw i
    positivity
  change 0 < (∫ x : I → ℝ, ∏ i, f i (x i)) at hp
  simpa only [norm,raw,energy,f,← Real.exp_sum,neg_mul,Finset.sum_neg_distrib] using hp

include hw in
theorem raw_int : Integrable (raw w) := by
  by_contra h
  exact (norm_pos hw).ne' (integral_undef h)

include hw in
theorem pdf_pos (x : I → ℝ) : 0 < pdf w x :=
  mul_pos (inv_pos.mpr (norm_pos hw)) (Real.exp_pos _)

include hw in
theorem prob : IsProbabilityMeasure (law w) := by
  constructor
  have hi : Integrable (pdf w) := (raw_int hw).const_mul _
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (pdf_pos hw x).le)]
  unfold pdf
  rw [integral_const_mul]
  exact (congrArg ENNReal.ofReal (inv_mul_cancel₀ (norm_pos hw).ne')).trans ENNReal.ofReal_one

theorem zero (w : I → ℝ) (i : I) : (∫ x, x i ∂law w) = 0 := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (pdf_cont w).measurable.ennreal_ofReal (by simp)]
  let f := fun x : I → ℝ => (ENNReal.ofReal (pdf w x)).toReal • (x i)
  have he (x : I → ℝ) : f (-x) = -f x := by simp [f,pdf,raw,energy]
  have h := integral_neg_eq_self (μ := volume) f
  simp_rw [he,integral_neg] at h
  change (∫ x, f x) = 0
  linarith

include hw in
theorem coord (i : I) : MemLp (fun x => x i) 2 (law w) := by
  let u := fun j => w j/2
  have hu (j) : 0 < u j := half_pos (hw j)
  have hi : Integrable (fun x : I → ℝ => raw w x * x i ^ 2) := by
    refine ((raw_int hu).const_mul (4 / w i)).mono'
      ((cont w).mul ((continuous_apply i).pow _)).aestronglyMeasurable ?_
    filter_upwards with x
    have he : energy w x = 2 * energy u x := by
      rw [energy,energy,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold u; ring
    have hl : w i/4 * x i ^ 2 ≤ energy u x := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun j => u j/2*x j ^ 2) (fun j _ => mul_nonneg (half_pos (hu j)).le (sq_nonneg _))
        (Finset.mem_univ i))
      unfold u; ring
    have hh : x i ^ 2 ≤ 4/w i * Real.exp (energy u x) := by
      have h' : w i/4 * x i ^ 2 ≤ Real.exp (energy u x) :=
        hl.trans (by linarith [Real.add_one_le_exp (energy u x)])
      have hp := hw i
      field_simp at h' ⊢
      linarith
    have hp : 0 < raw w x := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
    refine (mul_le_mul_of_nonneg_left hh hp.le).trans_eq ?_
    unfold raw
    rw [mul_left_comm,← Real.exp_add,he]
    congr 2; ring
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr ?_
  rw [law,integrable_withDensity_iff_integrable_smul'
    (pdf_cont w).measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (pdf_pos hw _).le,smul_eq_mul]
  simp only [pdf,mul_assoc]
  exact hi.const_mul _

end Noise
end Ordered.PhysicalSpin
end
