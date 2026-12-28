-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyIncrement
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
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! The singular cube against an increment: Minkowski in the heat time and the integral of the short times. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

section Minkowski
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  {μ : Measure ℝ} [SFinite μ]

/-- Hölder with the density θ. -/
theorem holder_density {q : ℝ} (hq : 1 < q) {X θ : ℝ → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hθ : AEMeasurable θ μ) (h₀ : ∀ᵐ s ∂μ, θ s ≠ 0 ∧ θ s ≠ ∞) :
    (∫⁻ s, X s ∂μ)^q ≤ (∫⁻ s, θ s ∂μ)^(q-1) * ∫⁻ s, X s^q * θ s^(1-q) ∂μ := by
  have hc := Real.HolderConjugate.conjExponent hq
  set p := Real.conjExponent q with hp
  have hp₀ : p ≠ 0 := hc.symm.ne_zero
  have hq₀ : 0 < q := by linarith
  have hpq : p⁻¹ * q = q-1 := by
    have := hc.symm.inv_add_inv_eq_one
    field_simp at this ⊢
    linarith
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc.symm (hθ.pow_const p⁻¹)
    (hX.mul (hθ.pow_const (-p⁻¹)))
  have e₁ : ∫⁻ s, ((fun s => θ s^p⁻¹) * (fun s => X s * θ s^(-p⁻¹))) s ∂μ = ∫⁻ s, X s ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h₀] with s hs
    simp only [Pi.mul_apply]
    rw [mul_left_comm,← ENNReal.rpow_add _ _ hs.1 hs.2,add_neg_cancel,ENNReal.rpow_zero,mul_one]
  have e₂ : ∫⁻ s, (θ s^p⁻¹)^p ∂μ = ∫⁻ s, θ s ∂μ :=
    lintegral_congr fun s => by rw [← ENNReal.rpow_mul,inv_mul_cancel₀ hp₀,ENNReal.rpow_one]
  have e₃ : ∫⁻ s, (X s * θ s^(-p⁻¹))^q ∂μ = ∫⁻ s, X s^q * θ s^(1-q) ∂μ :=
    lintegral_congr fun s => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le,← ENNReal.rpow_mul,neg_mul,hpq,neg_sub]
  change ∫⁻ s, ((fun s => θ s^p⁻¹) * (fun s => X s * θ s^(-p⁻¹))) s ∂μ ≤
    (∫⁻ s, (θ s^p⁻¹)^p ∂μ)^(1/p) * (∫⁻ s, (X s * θ s^(-p⁻¹))^q ∂μ)^(1/q) at hh
  rw [e₁,e₂,e₃] at hh
  refine (ENNReal.rpow_le_rpow hh hq₀.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,one_div,one_div,
    hpq,inv_mul_cancel₀ hq₀.ne',ENNReal.rpow_one]

/-- Minkowski's inequality for an integral, over a finite sum of probability spaces. -/
theorem minkowski {q : ℝ} (hq : 1 < q) (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (X : ι → ℝ → Ω → ℝ≥0∞)
    (h₁ : ∀ i z, AEMeasurable (fun s => X i s z) μ)
    (h₂ : ∀ i, AEMeasurable (fun y : Ω × ℝ => X i y.2 y.1) (P.prod μ))
    {θ : ℝ → ℝ≥0∞} (hθ : AEMeasurable θ μ) (h₀ : ∀ᵐ s ∂μ, θ s ≠ 0 ∧ θ s ≠ ∞) (B : ℝ≥0∞)
    (hB : ∀ᵐ s ∂μ, ∑ i, c i * ∫⁻ z, X i s z^q ∂P ≤ (B*θ s)^q) :
    ∑ i, c i * ∫⁻ z, (∫⁻ s, X i s z ∂μ)^q ∂P ≤ (B*∫⁻ s, θ s ∂μ)^q := by
  have hq₀ : 0 < q := by linarith
  set N := ∫⁻ s, θ s ∂μ
  have hm : ∀ i, AEMeasurable (fun y : Ω × ℝ => X i y.2 y.1^q * θ y.2^(1-q)) (P.prod μ) :=
    fun i => ((h₂ i).pow_const q).mul (hθ.comp_snd.pow_const (1-q))
  have hs : ∀ i, ∫⁻ z, ∫⁻ s, X i s z^q * θ s^(1-q) ∂μ ∂P =
      ∫⁻ s, (∫⁻ z, X i s z^q ∂P) * θ s^(1-q) ∂μ := by
    intro i
    rw [lintegral_lintegral_swap (hm i)]
    refine lintegral_congr_ae ?_
    have := (h₂ i).prod_swap.aestronglyMeasurable.prodMk_left
    filter_upwards [this] with s hs
    exact lintegral_mul_const'' _ (hs.aemeasurable.pow_const q)
  calc
    _ ≤ ∑ i, c i * ∫⁻ z, N^(q-1) * ∫⁻ s, X i s z^q * θ s^(1-q) ∂μ ∂P := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_right (lintegral_mono fun z => ?_) _
      exact holder_density hq (h₁ i z) hθ h₀
    _ = N^(q-1) * ∑ i, c i * ∫⁻ s, (∫⁻ z, X i s z^q ∂P) * θ s^(1-q) ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_const_mul'' _ (hm i).lintegral_prod_right',hs i]
      ring
    _ = N^(q-1) * ∫⁻ s, (∑ i, c i * ∫⁻ z, X i s z^q ∂P) * θ s^(1-q) ∂μ := by
      congr 1
      have hn : ∀ i, AEMeasurable (fun s => (∫⁻ z, X i s z^q ∂P) * θ s^(1-q)) μ := fun i =>
        ((((h₂ i).pow_const q).prod_swap).lintegral_prod_right').mul (hθ.pow_const _)
      have hl : ∀ i, c i * ∫⁻ s, (∫⁻ z, X i s z^q ∂P) * θ s^(1-q) ∂μ =
          ∫⁻ s, c i * ((∫⁻ z, X i s z^q ∂P) * θ s^(1-q)) ∂μ := fun i =>
        (lintegral_const_mul' _ _ (hc i)).symm
      rw [Finset.sum_congr rfl fun i _ => hl i,
        ← lintegral_finsetSum' _ fun i _ => (hn i).const_mul _]
      refine lintegral_congr fun s => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ N^(q-1) * ∫⁻ s, B^q * θ s ∂μ := by
      refine mul_le_mul_right (lintegral_mono_ae ?_) _
      filter_upwards [hB,h₀] with s hs ht
      refine (mul_le_mul_left hs _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le,mul_assoc,← ENNReal.rpow_add _ _ ht.1 ht.2]
      norm_num
    _ = _ := by
      rw [lintegral_const_mul'' _ hθ,ENNReal.mul_rpow_of_nonneg _ _ hq₀.le]
      have : N^q = N^(q-1)*N := by
        rcases eq_or_ne N 0 with h | h
        · rw [h,ENNReal.zero_rpow_of_pos hq₀,mul_zero]
        rcases eq_or_ne N ∞ with h' | h'
        · rw [h',ENNReal.top_rpow_of_pos hq₀,ENNReal.top_rpow_of_pos (by linarith),
            ENNReal.top_mul_top]
        · nth_rewrite 3 [← ENNReal.rpow_one N]
          rw [← ENNReal.rpow_add _ _ h h']
          norm_num
      rw [this]
      ring

end Minkowski

/-- The integral over the heat time. The gain at short times makes it converge. -/
theorem time_integral {α : ℝ} (hα : 0 < α) : ∃ d : ℝ, 0 ≤ d ∧ ∀ t ≥ (1:ℝ),
    IntegrableOn (fun s : ℝ => Real.exp (-t*s) * (1+s⁻¹) *
      (Real.exp (s/2) * min 1 (Real.sqrt (s*t))^α)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), Real.exp (-t*s) * (1+s⁻¹) *
      (Real.exp (s/2) * min 1 (Real.sqrt (s*t))^α)) ≤ d := by
  set β := α/2 with hβ
  have hβ₀ : 0 < β := by positivity
  have hG := (Real.Gamma_pos_of_pos hβ₀).le
  have hG' := (Real.Gamma_pos_of_pos (by linarith : 0 < β+1)).le
  refine ⟨2^(β+1)*Real.Gamma (β+1) + 2^β*Real.Gamma β,by positivity,fun t ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  have hr : 0 < t/2 := by linarith
  have i₁ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := β+1) (by linarith) hr
  have i₂ := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ₀ hr
  have p₁ : 0 < (1/(t/2))^(β+1)*Real.Gamma (β+1) :=
    mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  have p₂ : 0 < (1/(t/2))^β*Real.Gamma β :=
    mul_pos (by positivity) (Real.Gamma_pos_of_pos hβ₀)
  have j₁ : IntegrableOn (fun s : ℝ => s^(β+1-1)*Real.exp (-(t/2*s))) (Ioi 0) := by
    by_contra hh
    rw [integral_undef hh] at i₁
    linarith
  have j₂ : IntegrableOn (fun s : ℝ => s^(β-1)*Real.exp (-(t/2*s))) (Ioi 0) := by
    by_contra hh
    rw [integral_undef hh] at i₂
    linarith
  have j := (j₁.add j₂).const_mul (t^β)
  have hle : ∀ s ∈ Ioi (0:ℝ), Real.exp (-t*s) * (1+s⁻¹) *
      (Real.exp (s/2) * min 1 (Real.sqrt (s*t))^α) ≤
      t^β*(s^(β+1-1)*Real.exp (-(t/2*s)) + s^(β-1)*Real.exp (-(t/2*s))) := by
    intro s hs
    have hs₀ : 0 < s := hs
    have e₁ : Real.exp (-t*s)*Real.exp (s/2) ≤ Real.exp (-(t/2*s)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have e₂ : min 1 (Real.sqrt (s*t))^α ≤ s^β*t^β := by
      refine (Real.rpow_le_rpow (le_min zero_le_one (Real.sqrt_nonneg _)) (min_le_right _ _) hα.le).trans_eq ?_
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),Real.mul_rpow hs₀.le ht₀.le]
      congr 2 <;> ring
    have e₃ : s^(β-1) = s^β*s⁻¹ := by rw [Real.rpow_sub_one hs₀.ne']; rfl
    have e₄ : 0 ≤ min 1 (Real.sqrt (s*t))^α :=
      Real.rpow_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) _
    calc _ = (Real.exp (-t*s)*Real.exp (s/2)) * ((1+s⁻¹) * min 1 (Real.sqrt (s*t))^α) := by ring
      _ ≤ Real.exp (-(t/2*s)) * ((1+s⁻¹)*(s^β*t^β)) :=
        mul_le_mul e₁ (mul_le_mul_of_nonneg_left e₂ (by positivity)) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [e₃,add_sub_cancel_right]; ring
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-t*s) * (1+s⁻¹) *
      (Real.exp (s/2) * min 1 (Real.sqrt (s*t))^α)) (Ioi 0) := by
    refine Integrable.mono' j (by measurability) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs₀ : (0:ℝ) < s := hs
    rw [Real.norm_of_nonneg (by
      have : 0 ≤ min 1 (Real.sqrt (s*t))^α :=
        Real.rpow_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) _
      positivity)]
    exact hle s hs
  refine ⟨hint,(setIntegral_mono_on hint j measurableSet_Ioi hle).trans ?_⟩
  rw [integral_const_mul]
  have hj := integral_add j₁ j₂
  simp only [Pi.add_apply] at hj ⊢
  rw [hj,i₁,i₂,one_div,Real.inv_rpow hr.le,Real.inv_rpow hr.le,Real.div_rpow ht₀.le two_pos.le,
    Real.div_rpow ht₀.le two_pos.le,Real.rpow_add_one ht₀.ne' β]
  have hb : 0 < t^β := by positivity
  have h2 : (0:ℝ) < 2^(β+1) := by positivity
  have e : t^β*((t^β*t/2^(β+1))⁻¹*Real.Gamma (β+1) + (t^β/2^β)⁻¹*Real.Gamma β) =
      2^(β+1)*Real.Gamma (β+1)*t⁻¹ + 2^β*Real.Gamma β := by field_simp
  rw [e]
  have := inv_le_one_of_one_le₀ ht
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2^(β+1)*Real.Gamma (β+1))
  linarith

end Ordered.Profile.Built.Poly
end
