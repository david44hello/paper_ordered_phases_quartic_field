-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeImages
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

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Time averaging and Fourier shells

At fixed rings, an angular mode of width `w = 1 + |k|` contributes
at most `C / w * exp (-s w ρ)`, where `ρ` is the circular time distance.
Averaging the exponential over time gains a factor of `1/w`. This proof
uses the uniform time marginal only, without angular cancellation.
-/

open MeasureTheory

namespace Row

def lag (P t u : ℝ) := min |t-u| (P - |t-u|)

theorem lag_symm (P t u : ℝ) : lag P t u = lag P u t := by
  unfold lag
  rw [abs_sub_comm]

theorem lag_nonneg {P t u : ℝ} (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) :
    0 ≤ lag P t u := by
  rcases ht with ⟨ht,ht'⟩
  rcases hu with ⟨hu,hu'⟩
  exact le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr ⟨by linarith,by linarith⟩))

def bump (d t u : ℝ) := exp (-(d * |u - t|))

theorem bump_integral {d : ℝ} (hd : 0 < d) (t : ℝ) :
    (∫ u, bump d t u) = 2 / d := by
  have he : bump d t = (fun u : ℝ => exp (-d * |u-t|)) := by
    ext u
    rw [bump, neg_mul]
  rw [he, integral_sub_right_eq_self (μ := volume) (fun a => exp (-d * |a|)) t,
    integral_comp_abs (f := fun a => exp (-d * a)), integral_exp_mul_Ioi (by linarith),
    mul_zero, exp_zero]
  field_simp

theorem bump_integrable {d : ℝ} (hd : 0 < d) (t : ℝ) : Integrable (bump d t) := by
  by_contra h
  have he := integral_undef h
  rw [bump_integral hd] at he
  exact (div_pos two_pos hd).ne' he

theorem wrap_bound {P t u d : ℝ} (hd : 0 < d) (ht : t ∈ Set.Icc 0 P)
    (hu : u ∈ Set.Icc 0 P) :
    exp (-(d * lag P t u)) ≤ bump d t u + bump d 0 u + bump d P u := by
  have h (x : ℝ) : 0 < bump d x u := exp_pos _
  obtain ⟨ht,ht'⟩ := ht
  obtain ⟨hu,hu'⟩ := hu
  rcases le_total |t-u| (P - |t-u|) with h₁ | h₁
  · rw [lag, min_eq_left h₁, abs_sub_comm t]
    change bump d t u ≤ _
    linarith [h 0,h P]
  rw [lag, min_eq_right h₁]
  rcases le_total u t with h₂ | h₂
  · have h₃ : exp (-(d * (P - |t-u|))) ≤ bump d 0 u := by
      rw [bump, sub_zero, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr h₂), exp_le_exp]
      gcongr
      linarith
    linarith [h t,h P]
  · have h₃ : exp (-(d * (P - |t-u|))) ≤ bump d P u := by
      rw [bump, abs_of_nonpos (sub_nonpos.mpr hu'), abs_of_nonpos (sub_nonpos.mpr h₂), exp_le_exp]
      gcongr
      linarith
    linarith [h t,h 0]

variable {T : Type} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]
  {τ : T → ℝ} {P : ℝ}

/-- Normalized time marginal of the parameter measure. Endpoint values
are permitted, since uniform measure has no atoms there. -/
structure UniformTime (ν : Measure T) (τ : T → ℝ) (P : ℝ) : Prop where
  pos : 0 < P
  meas : Measurable τ
  range : ∀ t, τ t ∈ Set.Icc 0 P
  law : ν.map τ = ENNReal.ofReal (1/P) • volume.restrict (Set.Icc 0 P)

/-- The only time averaging property used in the estimates. -/
structure Time (ν : Measure T) (τ : T → ℝ) (P : ℝ) : Prop where
  pos : 0 < P
  meas : Measurable τ
  range : ∀ t, τ t ∈ Set.Icc 0 P
  decay : ∀ d : ℝ, 0 < d → ∀ t,
    (∫ u, exp (-(d * lag P (τ t) (τ u))) ∂ν) ≤ 6 / (P * d)

theorem lag_meas (h : Measurable τ) (t : ℝ) :
    Measurable (fun u => lag P t (τ u)) := by unfold lag; fun_prop

theorem lag_integrable (hm : Measurable τ) (hr : ∀ t, τ t ∈ Set.Icc 0 P) (t : T)
    {d : ℝ} (hd : 0 < d) :
    Integrable (fun u => exp (-(d * lag P (τ t) (τ u)))) ν := by
  refine Integrable.of_bound (by unfold lag; fun_prop) 1 (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hd.le (lag_nonneg (hr t) (hr u)))

theorem UniformTime.time (h : UniformTime ν τ P) : Time ν τ P := by
  refine ⟨h.pos,h.meas,h.range,?_⟩
  intro d hd t
  have hi (a : ℝ) : Integrable (fun u => bump d a (τ u)) ν := by
    have hm := h.meas
    refine Integrable.of_bound (by unfold bump; fun_prop) 1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ bump d a (τ u) from (exp_pos _).le), bump, exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hh (a : ℝ) : (∫ u, bump d a (τ u) ∂ν) ≤ 1/P * (2/d) := by
    rw [← integral_map h.meas.aemeasurable (show AEStronglyMeasurable (bump d a) (ν.map τ)
      by unfold bump; fun_prop), h.law, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr h.pos.le), ← bump_integral hd a]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (bump_integrable hd _) (Eventually.of_forall fun _ =>
        (exp_pos _).le)) (one_div_nonneg.mpr h.pos.le)
  have hj : Integrable (fun u => bump d (τ t) (τ u) + bump d 0 (τ u)) ν :=
    (hi _).add (hi _)
  apply (integral_mono (lag_integrable h.meas h.range t hd)
    (show Integrable (fun u => bump d (τ t) (τ u) + bump d 0 (τ u) + bump d P (τ u)) ν
      from hj.add (hi _)) (fun u => wrap_bound hd (h.range t) (h.range u))).trans
  rw [integral_add hj (hi P), integral_add (hi _) (hi _)]
  have he : 6 / (P*d) = 1/P * (2/d) + 1/P * (2/d) + 1/P * (2/d) := by ring
  rw [he]
  exact add_le_add (add_le_add (hh _) (hh _)) (hh _)

omit [IsProbabilityMeasure ν] in
theorem Time.double (h : Time ν τ P) : Time ν (fun t => 2 * τ t) (2 * P) := by
  refine ⟨mul_pos two_pos h.pos,h.meas.const_mul _,fun t =>
    ⟨mul_nonneg two_pos.le (h.range t).1,mul_le_mul_of_nonneg_left (h.range t).2 two_pos.le⟩,?_⟩
  intro d hd t
  have he (u : T) : d * lag (2*P) (2*τ t) (2*τ u) = (2*d) * lag P (τ t) (τ u) := by
    rw [lag, lag, ← mul_sub, abs_mul, abs_of_pos (two_pos : (0:ℝ)<2), ← mul_sub,
      ← mul_min_of_nonneg _ _ two_pos.le]
    ring
  simp_rw [he, mul_assoc, mul_left_comm (2:ℝ) P d]
  simpa only [mul_assoc] using h.decay _ (mul_pos two_pos hd) t

end Row

end Ordered.Longitude
