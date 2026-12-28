-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityIdentify
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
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

/-! Section 22. Inverse time Fourier transform of the scalar line covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real FourierTransform

def freq (ξ : ℝ) := 2 * π * ξ

def phase (t ξ : ℝ) := Complex.exp ((↑(freq ξ * t) : ℂ) * Complex.I)

def line (a t : ℝ) : ℂ := ((2 * a : ℝ) : ℂ)⁻¹ * (Real.exp (-a * |t|) : ℂ)

def inverse (a ξ : ℝ) : ℂ := ((a:ℂ)^2 + (freq ξ : ℂ)^2)⁻¹

theorem phase_norm (t ξ : ℝ) : ‖phase t ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

variable {a : ℝ}

theorem line_integrable (ha : 0 < a) : Integrable (line a) := by
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_complex_Iic
      (a := (a:ℂ)) (by simpa using ha) 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp
    rw [abs_of_nonpos (mem_Iic.mp hx),neg_mul_neg,Complex.ofReal_exp,Complex.ofReal_mul]
  · refine (integrableOn_exp_mul_complex_Ioi
      (a := -(a:ℂ)) (by simpa using ha) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp
    rw [abs_of_pos (mem_Ioi.mp hx),Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

theorem inverse_integrable (ha : 0 < a) : Integrable (inverse a) := by
  have hm := (integrable_inv_one_add_mul_sq
    (b := (2*π)/a) (by positivity)).const_mul ((a^2)⁻¹)
  refine hm.ofReal.congr (ae_of_all _ fun ξ => ?_)
  have he : a ^ 2 * (1 + (2 * π / a * ξ) ^ 2) = a ^ 2 + (2*π*ξ)^2 := by
    field_simp
  change (((a^2)⁻¹ * (1 + (2*π/a*ξ)^2)⁻¹ : ℝ) : ℂ) = _
  rw [← mul_inv,he,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_pow]
  rfl

theorem line_transform (ha : 0 < a) (ξ : ℝ) : 𝓕 (line a) ξ = inverse a ξ := by
  let u : ℂ := (a:ℂ) - freq ξ * Complex.I
  let v : ℂ := -(a:ℂ) - freq ξ * Complex.I
  have hu : 0 < u.re := by simpa [u] using ha
  have hv : v.re < 0 := by simpa [v] using ha
  let f := fun t : ℝ => Complex.exp ((↑(-2 * π * ⟪t,ξ⟫_ℝ) : ℂ) * Complex.I) *
    ↑(Real.exp (-a * |t|))
  have h₁ : EqOn f (fun t : ℝ => Complex.exp (u*t)) (Iic 0) := by
    intro t ht
    dsimp only [f,u]
    rw [abs_of_nonpos (mem_Iic.mp ht),neg_mul_neg,Complex.ofReal_exp,← Complex.exp_add,
      RCLike.inner_apply]
    simp only [conj_trivial,freq]
    push_cast
    congr 1
    ring
  have h₂ : EqOn f (fun t : ℝ => Complex.exp (v*t)) (Ioi 0) := by
    intro t ht
    dsimp only [f,v]
    rw [abs_of_pos (mem_Ioi.mp ht),Complex.ofReal_exp,← Complex.exp_add,RCLike.inner_apply]
    simp only [conj_trivial,freq]
    push_cast
    congr 1
    ring
  have hi : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic hu _).congr_fun h₁.symm measurableSet_Iic,
      (integrableOn_exp_mul_complex_Ioi hv _).congr_fun h₂.symm measurableSet_Ioi⟩
  have he : 𝓕 (line a) ξ = ((2*a : ℝ):ℂ)⁻¹ * ∫ t, f t := by
    rw [Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by
      simp only [line,smul_eq_mul,f,mul_left_comm])
  rw [he,← integral_add_compl measurableSet_Iic hi,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic h₁, setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_exp_mul_complex_Iic hu,integral_exp_mul_complex_Ioi hv,Complex.ofReal_zero,
    mul_zero,mul_zero,Complex.exp_zero]
  have hn : u ≠ 0 := fun h => by rw [h,Complex.zero_re] at hu; exact lt_irrefl _ hu
  have hn' : v ≠ 0 := fun h => by rw [h,Complex.zero_re] at hv; exact lt_irrefl _ hv
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have e : (a:ℂ)^2 + (freq ξ:ℂ)^2 = -(u*v) := by
    unfold u v
    rw [show -(a:ℂ) - freq ξ * Complex.I = -((a:ℂ) + freq ξ * Complex.I) by ring,
      mul_neg,neg_neg,mul_comm,← sq_sub_sq,mul_pow,Complex.I_sq]
    ring
  rw [inverse,e,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  unfold u v
  ring

/-- Inverse time Fourier transform, using cycles ξ and angular frequency
2πξ so the normalization is already included in Lebesgue measure. -/
theorem inverse_time (ha : 0 < a) (t : ℝ) :
    (∫ ξ, phase t ξ * inverse a ξ) = line a t := by
  have hc : Continuous (line a) := by unfold line; fun_prop
  have he : 𝓕 (line a) = inverse a := funext (line_transform ha)
  have hi := hc.fourierInv_fourier_eq (line_integrable ha)
    (by rw [he]; exact inverse_integrable ha)
  have h := congrFun hi t
  rw [he, Real.fourierInv_eq'] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ξ => ?_)) h
  change phase t ξ * inverse a ξ = Complex.exp (↑(2 * π * ⟪ξ,t⟫_ℝ) * Complex.I) • inverse a ξ
  rw [phase, freq,smul_eq_mul,RCLike.inner_apply]
  simp only [conj_trivial]
  ring_nf

end Ordered.MeridianDensity
end
