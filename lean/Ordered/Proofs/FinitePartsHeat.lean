-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Aesop.Main
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Improper integral `∫_{u}^∞ (e^{-t} + (t √t)⁻¹) dt = e^{-u} + 2 / √u` for `u > 0`. -/
theorem integral_Ioi_exp_add_inv_mul_sqrt {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) + 1 / (t * Real.sqrt t)) (Ioi u) ∧
      (∫ t in Ioi u, (Real.exp (-t) + 1 / (t * Real.sqrt t))) =
        Real.exp (-u) + 2 / Real.sqrt u := by
  let Φ : ℝ → ℝ := fun t => -Real.exp (-t) - 2 * (Real.sqrt t)⁻¹
  have hderiv : ∀ t ∈ Ici u,
      HasDerivAt Φ (Real.exp (-t) + 1 / (t * Real.sqrt t)) t := by
    intro t (ht_ge : u ≤ t)
    have ht : 0 < t := lt_of_lt_of_le hu ht_ge
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hd1 : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (Real.exp (-t)) t := by
      have h0 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa only [Function.comp_def, mul_neg_one] using
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      exact (h0.neg).congr_deriv (neg_neg _)
    have hd2 : HasDerivAt (fun s : ℝ => 2 * (Real.sqrt s)⁻¹) (-(1 / (t * Real.sqrt t))) t := by
      have hinv := ((Real.hasDerivAt_sqrt ht.ne').inv hst.ne').const_mul 2
      refine hinv.congr_deriv ?_
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      rw [hsq]
      field_simp [ht.ne', hst.ne']
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hnn : ∀ t ∈ Ioi u, 0 ≤ Real.exp (-t) + 1 / (t * Real.sqrt t) := by
    intro t (ht_gt : u < t)
    have ht : 0 < t := lt_trans hu ht_gt
    positivity
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 ((4 / ε) ^ 2 + 1), fun t ht => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : (4 / ε) ^ 2 + 1 ≤ t := le_trans (le_max_right _ _) ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hexp_le : Real.exp (-t) ≤ 1 / Real.sqrt t := by
      have h1 : Real.sqrt t ≤ t := by
        nlinarith [Real.sq_sqrt ht_pos.le, Real.sqrt_nonneg t]
      have h2 : Real.sqrt t ≤ Real.exp t :=
        le_trans h1 (by linarith [Real.add_one_le_exp t])
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hst_pos h2
    have hΦ_abs : dist (Φ t) 0 ≤ 3 / Real.sqrt t := by
      rw [Real.dist_eq, sub_zero]
      dsimp [Φ]
      have hneg : |-Real.exp (-t) - 2 * (Real.sqrt t)⁻¹| =
          Real.exp (-t) + 2 / Real.sqrt t := by
        have hpos : 0 ≤ Real.exp (-t) + 2 * (Real.sqrt t)⁻¹ := by positivity
        have : -Real.exp (-t) - 2 * (Real.sqrt t)⁻¹ = -(Real.exp (-t) + 2 * (Real.sqrt t)⁻¹) := by
          ring
        rw [this, abs_neg, abs_of_nonneg hpos, div_eq_mul_inv]
      rw [hneg]
      have : 3 / Real.sqrt t = 1 / Real.sqrt t + 2 / Real.sqrt t := by ring
      linarith
    have hsq_gt : 4 / ε < Real.sqrt t := by
      have hlt : (4 / ε) ^ 2 < t := by linarith
      exact (Real.lt_sqrt (by positivity)).mpr hlt
    have h3_lt : 3 / Real.sqrt t < ε := by
      have hmul := (div_lt_iff₀ hε).mp hsq_gt
      rw [div_lt_iff₀ hst_pos]
      linarith
    exact lt_of_le_of_lt hΦ_abs h3_lt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  dsimp [Φ]
  ring

/-- Improper integral `∫_0^∞ 2 (u + 1) e^{-u} du = 4`. -/
theorem integral_Ioi_two_mul_add_one_exp :
    IntegrableOn (fun u : ℝ => 2 * (u + 1) * Real.exp (-u)) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), 2 * (u + 1) * Real.exp (-u)) = 4 := by
  let Φ : ℝ → ℝ := fun u => -2 * (u + 2) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt Φ (2 * (u + 1) * Real.exp (-u)) u := by
    intro u _
    have hd_lin : HasDerivAt (fun s : ℝ => -2 * (s + 2)) (-2) u := by
      simpa using ((hasDerivAt_id u).add_const (2 : ℝ)).const_mul (-2 : ℝ)
    have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
    refine (hd_lin.mul hd_exp).congr_deriv ?_
    ring
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 2 * (u + 1) * Real.exp (-u) := by
    intro u (hu : 0 < u)
    positivity
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 2 (24 / ε + 1), fun u hu => ?_⟩
    have hu2 : 2 ≤ u := le_trans (le_max_left _ _) hu
    have huε : 24 / ε + 1 ≤ u := le_trans (le_max_right _ _) hu
    have hu_pos : 0 < u := lt_of_lt_of_le two_pos hu2
    have hexp_ge : u ^ 2 / 4 ≤ Real.exp u := by
      have hhalf : 1 + u / 2 ≤ Real.exp (u / 2) := by
        linarith [Real.add_one_le_exp (u / 2)]
      have hsq : (1 + u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      have hexp2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [hexp2] at hsq
      nlinarith
    rw [Real.dist_eq, sub_zero]
    dsimp [Φ]
    have habs : |-2 * (u + 2) * Real.exp (-u)| = 2 * (u + 2) / Real.exp u := by
      have hpos : 0 ≤ 2 * (u + 2) * Real.exp (-u) := by positivity
      have : -2 * (u + 2) * Real.exp (-u) = -(2 * (u + 2) * Real.exp (-u)) := by ring
      rw [this, abs_neg, abs_of_nonneg hpos, Real.exp_neg, div_eq_mul_inv]
    rw [habs]
    have hbound : 2 * (u + 2) / Real.exp u ≤ 16 / u := by
      calc
        2 * (u + 2) / Real.exp u
          ≤ (4 * u) / (u ^ 2 / 4) := by
            refine div_le_div₀ (by positivity) (by linarith) (by positivity) hexp_ge
        _ = 16 / u := by field_simp [hu_pos.ne']; ring
    have hlt : 16 / u < ε := by
      rw [div_lt_iff₀ hu_pos]
      have h1 : 24 / ε < u := by linarith
      have hmul := (div_lt_iff₀ hε).mp h1
      linarith
    exact lt_of_le_of_lt hbound hlt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  dsimp [Φ]
  norm_num

/-- Improper integral `∫_0^∞ 2 (√u + 1 / √u) e^{-√u} du = 12`. -/
theorem integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt :
    IntegrableOn
      (fun u : ℝ => 2 * (Real.sqrt u + 1 / Real.sqrt u) * Real.exp (-Real.sqrt u))
      (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ),
        2 * (Real.sqrt u + 1 / Real.sqrt u) * Real.exp (-Real.sqrt u)) = 12 := by
  let Φ : ℝ → ℝ := fun u => -(4 * u + 8 * Real.sqrt u + 12) * Real.exp (-Real.sqrt u)
  have hcont : Continuous Φ := by
    continuity
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt Φ (2 * (Real.sqrt u + 1 / Real.sqrt u) * Real.exp (-Real.sqrt u)) u := by
    intro u (hu : 0 < u)
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hds : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u :=
      Real.hasDerivAt_sqrt hu.ne'
    have hd_poly : HasDerivAt (fun s : ℝ => -(4 * s + 8 * Real.sqrt s + 12))
        (-(4 + 8 * (1 / (2 * Real.sqrt u)))) u := by
      have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 u := by
        simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => 8 * Real.sqrt s) (8 * (1 / (2 * Real.sqrt u))) u :=
        hds.const_mul (8 : ℝ)
      exact ((h1.add h2).add_const (12 : ℝ)).neg
    have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-Real.sqrt s))
        (Real.exp (-Real.sqrt u) * (-(1 / (2 * Real.sqrt u)))) u := by
      have hneg_s : HasDerivAt (fun s : ℝ => -Real.sqrt s) (-(1 / (2 * Real.sqrt u))) u :=
        hds.neg
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (-Real.sqrt u)).comp u hneg_s
    refine (hd_poly.mul hd_exp).congr_deriv ?_
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    field_simp [hsu.ne']
    nlinarith [hsq, Real.exp_pos (-Real.sqrt u)]
  have hnn : ∀ u ∈ Ioi (0 : ℝ),
      0 ≤ 2 * (Real.sqrt u + 1 / Real.sqrt u) * Real.exp (-Real.sqrt u) := by
    intro u (hu : 0 < u)
    positivity
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 ((700 / ε) ^ 2 + 1), fun u hu => ?_⟩
    have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
    have huε : (700 / ε) ^ 2 + 1 ≤ u := le_trans (le_max_right _ _) hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    set s := Real.sqrt u
    have hs1 : 1 ≤ s := by
      have : Real.sqrt 1 ≤ Real.sqrt u := Real.sqrt_le_sqrt hu1
      simpa [s] using this
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hexp_ge : s ^ 3 / 27 ≤ Real.exp s := by
      have h3 : 1 + s / 3 ≤ Real.exp (s / 3) := by
        linarith [Real.add_one_le_exp (s / 3)]
      have hpow : (1 + s / 3) ^ 3 ≤ Real.exp (s / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h3 3
      have hexp3 : Real.exp (s / 3) ^ 3 = Real.exp s := by
        rw [pow_succ, pow_succ, pow_one, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [hexp3] at hpow
      have hsub : s ^ 3 / 27 ≤ (1 + s / 3) ^ 3 := by
        have : (1 + s / 3) ^ 3 - s ^ 3 / 27 = 1 + s + s ^ 2 / 3 := by ring
        nlinarith
      exact le_trans hsub hpow
    rw [Real.dist_eq, sub_zero]
    dsimp [Φ]
    change |-(4 * u + 8 * s + 12) * Real.exp (-s)| < ε
    have habs : |-(4 * u + 8 * s + 12) * Real.exp (-s)| =
        (4 * s ^ 2 + 8 * s + 12) / Real.exp s := by
      rw [← hs_sq]
      have hpos : 0 ≤ (4 * s ^ 2 + 8 * s + 12) * Real.exp (-s) := by positivity
      have : -(4 * s ^ 2 + 8 * s + 12) * Real.exp (-s) =
          -((4 * s ^ 2 + 8 * s + 12) * Real.exp (-s)) := by ring
      rw [this, abs_neg, abs_of_nonneg hpos, Real.exp_neg, div_eq_mul_inv]
    rw [habs]
    have hpoly_le : 4 * s ^ 2 + 8 * s + 12 ≤ 24 * s ^ 2 := by nlinarith
    have hbound : (4 * s ^ 2 + 8 * s + 12) / Real.exp s ≤ 648 / s := by
      calc
        (4 * s ^ 2 + 8 * s + 12) / Real.exp s
          ≤ (24 * s ^ 2) / (s ^ 3 / 27) :=
            div_le_div₀ (by positivity) hpoly_le (by positivity) hexp_ge
        _ = 648 / s := by field_simp [hs_pos.ne']; ring
    have hs_gt : 700 / ε < s := by
      have : (700 / ε) ^ 2 < u := by linarith
      exact (Real.lt_sqrt (by positivity)).mpr this
    have hlt : 648 / s < ε := by
      have hmul := (div_lt_iff₀ hε).mp hs_gt
      rw [div_lt_iff₀ hs_pos]
      linarith
    exact lt_of_le_of_lt hbound hlt
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv hnn hlim]
  dsimp [Φ]
  norm_num

/-- **1D FTC Cubic Integral Lemma**:
If `f ≥ 0` is continuous, bounded, and integrable on `(0, ∞)`, with tail bound
`∫_u^∞ f(t) dt ≤ B(u)` for all `u > 0`, then `(∫_0^∞ f(t) dt)^3 ≤ ∫_0^∞ 3 B(u)^2 f(u) du`. -/
theorem cube_integral_Ioi_le {f B : ℝ → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hf_le : ∀ t > 0, f t ≤ M₀)
    (hf_int : IntegrableOn f (Ioi 0))
    (hB_tail : ∀ u > 0, (∫ t in Ioi u, f t) ≤ B u)
    (hB_int : IntegrableOn (fun u => 3 * (B u) ^ 2 * f u) (Ioi 0))
    (h_atTop : Tendsto (fun u => ∫ t in Ioi u, f t) atTop (𝓝 0)) :
    (∫ t in Ioi (0 : ℝ), f t) ^ 3 ≤ ∫ u in Ioi (0 : ℝ), 3 * (B u) ^ 2 * f u := by
  let f₀ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator f
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf_int
  have hf₀_le : ∀ t : ℝ, ‖f₀ t‖ ≤ M₀ := by
    intro t
    rw [Real.norm_eq_abs]
    dsimp [f₀]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, abs_of_nonneg (hf_nn t ht)]
      exact hf_le t ht
    · rw [indicator_of_notMem ht, abs_zero]
      exact hM₀
  let G : ℝ → ℝ := fun u => ∫ t in Ioi u, f t
  have hG_nn : ∀ u ≥ 0, 0 ≤ G u := fun u hu =>
    setIntegral_nonneg measurableSet_Ioi fun t (ht : u < t) =>
      hf_nn t (lt_of_le_of_lt hu ht)
  have hG_eq : ∀ u ≥ 0, G u = G 0 - ∫ t in (0 : ℝ)..u, f₀ t := by
    intro u hu
    have hunion : Ioc (0 : ℝ) u ∪ Ioi u = Ioi (0 : ℝ) := by
      ext t
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (⟨ht0, _⟩ | ht)
        · exact ht0
        · exact lt_of_le_of_lt hu ht
      · intro ht0
        rcases le_or_gt t u with htu | htu
        · exact Or.inl ⟨ht0, htu⟩
        · exact Or.inr htu
    have hdisj : Disjoint (Ioc (0 : ℝ) u) (Ioi u) :=
      disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2
    have hsplit : G 0 = (∫ t in Ioc (0 : ℝ) u, f t) + G u := by
      dsimp [G]
      rw [← hunion,
        setIntegral_union hdisj measurableSet_Ioi
          (hf_int.mono_set Ioc_subset_Ioi_self)
          (hf_int.mono_set fun _ ht => lt_of_le_of_lt hu ht)]
    have hioc : (∫ t in (0 : ℝ)..u, f₀ t) = ∫ t in Ioc (0 : ℝ) u, f t := by
      rw [intervalIntegral.integral_of_le hu]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        indicator_of_mem ht.1 f
    linarith
  have hG_cont0 : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M₀ + 1), by positivity, fun u (hu : 0 ≤ u) hu_lt => ?_⟩
    rw [Real.dist_eq, hG_eq u hu]
    have hdiff : (G 0 - ∫ t in (0 : ℝ)..u, f₀ t) - G 0 = -(∫ t in (0 : ℝ)..u, f₀ t) := by ring
    rw [hdiff, abs_neg, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
      (C := M₀) (f := f₀) (fun t _ => hf₀_le t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu] at hu_lt
    rw [sub_zero, abs_of_nonneg hu] at hnorm
    have hM_lt : M₀ * u < (M₀ + 1) * (ε / (M₀ + 1)) := by
      have h1 : M₀ * u ≤ (M₀ + 1) * u := by nlinarith
      have h2 : (M₀ + 1) * u < (M₀ + 1) * (ε / (M₀ + 1)) :=
        mul_lt_mul_of_pos_left hu_lt (by positivity)
      exact lt_of_le_of_lt h1 h2
    have hcancel : (M₀ + 1) * (ε / (M₀ + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    linarith
  let Ψ : ℝ → ℝ := fun u => -(G u) ^ 3
  have hΨ_cont0 : ContinuousWithinAt Ψ (Ici (0 : ℝ)) 0 :=
    (hG_cont0.pow 3).neg
  have hΨ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt Ψ (3 * (G u) ^ 2 * f u) u := by
    intro u (hu : 0 < u)
    have hf₀_cont_u : ContinuousAt f₀ u := by
      refine (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hu)).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t (ht : 0 < t)
      exact (indicator_of_mem ht f).symm
    have hd_prim : HasDerivAt (fun w => ∫ t in (0 : ℝ)..w, f₀ t) (f u) u := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ))
        hf₀_int.intervalIntegrable
        (hf₀_int.aestronglyMeasurable.stronglyMeasurableAtFilter)
        hf₀_cont_u
      rwa [show f₀ u = f u from indicator_of_mem hu f] at h1
    have hd_G_rhs : HasDerivAt (fun w => G 0 - ∫ t in (0 : ℝ)..w, f₀ t) (-f u) u :=
      ((hasDerivAt_const u (G 0)).sub hd_prim).congr_deriv (zero_sub _)
    have hd_G : HasDerivAt G (-f u) u := by
      refine hd_G_rhs.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hu] with w (hw : 0 < w)
      exact hG_eq w hw.le
    have hd_Ψ := (hd_G.pow 3).neg
    refine hd_Ψ.congr_deriv ?_
    ring
  have hΨ'_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 3 * (G u) ^ 2 * f u := by
    intro u (hu : 0 < u)
    have := hf_nn u hu
    positivity
  have hΨ_lim : Tendsto Ψ atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = -(0 : ℝ) ^ 3 := by ring
    rw [h0]
    exact (h_atTop.pow 3).neg
  have hΨ'_int : IntegrableOn (fun u => 3 * (G u) ^ 2 * f u) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg hΨ_cont0 hΨ_deriv hΨ'_nn hΨ_lim
  have hΨ_eq : (∫ u in Ioi (0 : ℝ), 3 * (G u) ^ 2 * f u) = (G 0) ^ 3 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hΨ_cont0 hΨ_deriv hΨ'_nn hΨ_lim]
    dsimp [Ψ]
    ring
  rw [← hΨ_eq]
  refine setIntegral_mono_on hΨ'_int hB_int measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have hGu_nn : 0 ≤ G u := hG_nn u hu.le
  have hGu_le : G u ≤ B u := hB_tail u hu
  have hsq_le : (G u) ^ 2 ≤ (B u) ^ 2 :=
    pow_le_pow_left₀ hGu_nn hGu_le 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    (hf_nn u hu)

/-- Explicit standard product heat data on `(ε ℤ) × I` for a finite spatial graph `I` with site
weights `w : I → ℝ` (Sections 4, 7, 8, and 11 of the paper). -/
structure ProductHeatData (I : Type*) [Fintype I] where
  w : I → ℝ
  ε : ℝ
  C_sp : ℝ
  C_tm : ℝ
  hw_pos : ∀ i : I, 0 < w i
  hε_pos : 0 < ε
  hC_sp_pos : 0 < C_sp
  hC_tm_pos : 0 < C_tm
  /-- Spatial Markov heat kernel `p^x_u(i, j)` relative to site weights `w`. -/
  pSpace : ℝ → I → I → ℝ
  hpSpace_nn : ∀ u > 0, ∀ i j : I, 0 ≤ pSpace u i j
  hpSpace_markov : ∀ u > 0, ∀ i : I, ∑ j : I, w j * pSpace u i j = 1
  hpSpace_le : ∀ u > 0, ∀ i j : I, pSpace u i j ≤ C_sp * (1 + u⁻¹)
  hpSpace_cont : ∀ i j : I, ContinuousOn (fun u => pSpace u i j) (Ioi 0)
  /-- Line time-walk Markov heat kernel `p^t_u(n)` on `ε ℤ` relative to step weight `ε`. -/
  pTime : ℝ → ℤ → ℝ
  hpTime_nn : ∀ u > 0, ∀ n : ℤ, 0 ≤ pTime u n
  hpTime_even : ∀ u > 0, ∀ n : ℤ, pTime u (-n) = pTime u n
  hpTime_markov : ∀ u > 0, Summable (pTime u) ∧ ε * (∑' n : ℤ, pTime u n) = 1
  hpTime_le : ∀ u > 0, ∀ n : ℤ, pTime u n ≤ C_tm * (1 + (Real.sqrt u)⁻¹)
  hpTime_mom2_sum : ∀ u > 0, Summable (fun n : ℤ => ((n : ℝ) * ε) ^ 2 * pTime u n)
  hpTime_mom2_le : ∀ u > 0, ε * (∑' n : ℤ, ((n : ℝ) * ε) ^ 2 * pTime u n) ≤ 2 * u
  hpTime_cont : ∀ n : ℤ, ContinuousOn (fun u => pTime u n) (Ioi 0)

namespace ProductHeatData

variable {I : Type*} [Fintype I] (H : ProductHeatData I)

/-- Product space-time heat kernel `p_u((0, i), (n ε, j)) = p^t_u(n) p^x_u(i, j)`. -/
def pProd (u : ℝ) (i j : I) (n : ℤ) : ℝ :=
  H.pTime u n * H.pSpace u i j

/-- Mass-`v` line Green function `C_v((0, i), (n ε, j)) = ∫_0^∞ e^{-v u} p_u((0, i), (n ε, j)) du`. -/
def lineGreen (v : ℝ) (i j : I) (n : ℤ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * H.pProd u i j n

def cubicRow (v : ℝ) (i : I) (n : ℤ) : ℝ :=
  ∑ j : I, H.w j * (H.lineGreen v i j n) ^ 3

/-- Pointwise Markov upper bound `p^x_u(i, j) ≤ 1 / w_j` for all `u > 0`. -/
theorem pSpace_le_inv_weight {u : ℝ} (hu : 0 < u) (i j : I) :
    H.pSpace u i j ≤ 1 / H.w j := by
  have hwj : 0 < H.w j := H.hw_pos j
  rw [le_div_iff₀ hwj, mul_comm]
  calc
    H.w j * H.pSpace u i j
      ≤ ∑ k : I, H.w k * H.pSpace u i k :=
        Finset.single_le_sum (fun k _ => mul_nonneg (H.hw_pos k).le (H.hpSpace_nn u hu i k))
          (Finset.mem_univ j)
    _ = 1 := H.hpSpace_markov u hu i

/-- Pointwise Markov upper bound `p^t_u(n) ≤ 1 / ε` for all `u > 0`. -/
theorem pTime_le_inv_eps {u : ℝ} (hu : 0 < u) (n : ℤ) :
    H.pTime u n ≤ 1 / H.ε := by
  have hε : 0 < H.ε := H.hε_pos
  rw [le_div_iff₀ hε, mul_comm]
  have hmark := H.hpTime_markov u hu
  have hsingle : H.pTime u n ≤ ∑' m : ℤ, H.pTime u m := by
    simpa using Summable.sum_le_tsum ({n} : Finset ℤ)
      (fun m _ => H.hpTime_nn u hu m) hmark.1
  calc
    H.ε * H.pTime u n ≤ H.ε * ∑' m : ℤ, H.pTime u m :=
      mul_le_mul_of_nonneg_left hsingle hε.le
    _ = 1 := hmark.2

/-- Uniform mesh bound `0 ≤ p_u((0, i), (n ε, j)) ≤ 1 / (ε w_j)` for all `u > 0`. -/
theorem pProd_le_inv_mesh {u : ℝ} (hu : 0 < u) (i j : I) (n : ℤ) :
    H.pProd u i j n ≤ 1 / (H.ε * H.w j) := by
  unfold pProd
  have h1 := H.pTime_le_inv_eps hu n
  have h2 := H.pSpace_le_inv_weight hu i j
  calc
    H.pTime u n * H.pSpace u i j
      ≤ (1 / H.ε) * (1 / H.w j) :=
        mul_le_mul h1 h2 (H.hpSpace_nn u hu i j) (by have := H.hε_pos; positivity)
    _ = 1 / (H.ε * H.w j) := by ring

theorem pProd_le_three_halves {u : ℝ} (hu : 0 < u) (i j : I) (n : ℤ) :
    H.pProd u i j n ≤ 4 * H.C_tm * H.C_sp * (1 + 1 / (u * Real.sqrt u)) := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hprod_bound :
      (1 + (Real.sqrt u)⁻¹) * (1 + u⁻¹) ≤ 4 * (1 + 1 / (u * Real.sqrt u)) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hs1 : Real.sqrt u ≤ 1 := by
        have := Real.sqrt_le_sqrt hu1; simpa using this
      have hinv_s : 1 ≤ (Real.sqrt u)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hsu]; linarith
      have hinv_u : 1 ≤ u⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hu]; linarith
      calc
        (1 + (Real.sqrt u)⁻¹) * (1 + u⁻¹)
          ≤ (2 * (Real.sqrt u)⁻¹) * (2 * u⁻¹) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = 4 / (u * Real.sqrt u) := by field_simp [hu.ne', hsu.ne']; ring
        _ ≤ 4 * (1 + 1 / (u * Real.sqrt u)) := by
            have : 4 / (u * Real.sqrt u) = 4 * (1 / (u * Real.sqrt u)) := by ring
            linarith
    · have hs1 : 1 ≤ Real.sqrt u := by
        have := Real.sqrt_le_sqrt hu1.le; simpa using this
      have hinv_s : (Real.sqrt u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have hinv_u : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1.le
      calc
        (1 + (Real.sqrt u)⁻¹) * (1 + u⁻¹) ≤ 2 * 2 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ ≤ 4 * (1 + 1 / (u * Real.sqrt u)) := by
          have : 0 ≤ 1 / (u * Real.sqrt u) := by positivity
          linarith
  unfold pProd
  calc
    H.pTime u n * H.pSpace u i j
      ≤ (H.C_tm * (1 + (Real.sqrt u)⁻¹)) * (H.C_sp * (1 + u⁻¹)) :=
        mul_le_mul (H.hpTime_le u hu n) (H.hpSpace_le u hu i j)
          (H.hpSpace_nn u hu i j)
          (mul_nonneg H.hC_tm_pos.le (by positivity))
    _ = H.C_tm * H.C_sp * ((1 + (Real.sqrt u)⁻¹) * (1 + u⁻¹)) := by ring
    _ ≤ H.C_tm * H.C_sp * (4 * (1 + 1 / (u * Real.sqrt u))) :=
        mul_le_mul_of_nonneg_left hprod_bound
          (mul_nonneg H.hC_tm_pos.le H.hC_sp_pos.le)
    _ = 4 * H.C_tm * H.C_sp * (1 + 1 / (u * Real.sqrt u)) := by ring

theorem pTime_mom1_le {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℤ => |(n : ℝ) * H.ε| * H.pTime u n) ∧
      H.ε * (∑' n : ℤ, |(n : ℝ) * H.ε| * H.pTime u n) ≤ Real.sqrt (2 * u) := by
  let a : ℝ := Real.sqrt (2 * u)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * u := Real.sq_sqrt (by positivity)
  have hmark := H.hpTime_markov u hu
  have hmaj : Summable (fun n : ℤ =>
      (1 / (2 * a)) * (((n : ℝ) * H.ε) ^ 2 * H.pTime u n) + (a / 2) * H.pTime u n) :=
    ((H.hpTime_mom2_sum u hu).mul_left (1 / (2 * a))).add ((hmark.1).mul_left (a / 2))
  have hpt : ∀ n : ℤ,
      |(n : ℝ) * H.ε| * H.pTime u n ≤
        (1 / (2 * a)) * (((n : ℝ) * H.ε) ^ 2 * H.pTime u n) + (a / 2) * H.pTime u n := by
    intro n
    have hamgm : |(n : ℝ) * H.ε| ≤ ((n : ℝ) * H.ε) ^ 2 / (2 * a) + a / 2 := by
      have hsq_nn : 0 ≤ (|(n : ℝ) * H.ε| - a) ^ 2 := sq_nonneg _
      have habs_sq : |(n : ℝ) * H.ε| ^ 2 = ((n : ℝ) * H.ε) ^ 2 := sq_abs _
      have hrew : ((n : ℝ) * H.ε) ^ 2 / (2 * a) + a / 2 - |(n : ℝ) * H.ε| =
          (|(n : ℝ) * H.ε| - a) ^ 2 / (2 * a) := by
        field_simp [ha_pos.ne']
        nlinarith [habs_sq]
      have hdiv_nn : 0 ≤ (|(n : ℝ) * H.ε| - a) ^ 2 / (2 * a) := by positivity
      linarith
    calc
      |(n : ℝ) * H.ε| * H.pTime u n
        ≤ (((n : ℝ) * H.ε) ^ 2 / (2 * a) + a / 2) * H.pTime u n :=
          mul_le_mul_of_nonneg_right hamgm (H.hpTime_nn u hu n)
      _ = (1 / (2 * a)) * (((n : ℝ) * H.ε) ^ 2 * H.pTime u n) + (a / 2) * H.pTime u n := by
          ring
  have hsum1 : Summable (fun n : ℤ => |(n : ℝ) * H.ε| * H.pTime u n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (H.hpTime_nn u hu n)) hpt hmaj
  refine ⟨hsum1, ?_⟩
  have htsum_add :
      (∑' n : ℤ,
          ((1 / (2 * a)) * (((n : ℝ) * H.ε) ^ 2 * H.pTime u n) + (a / 2) * H.pTime u n)) =
        (1 / (2 * a)) * (∑' n : ℤ, ((n : ℝ) * H.ε) ^ 2 * H.pTime u n) +
          (a / 2) * (∑' n : ℤ, H.pTime u n) := by
    have h1 := ((H.hpTime_mom2_sum u hu).mul_left (1 / (2 * a))).hasSum
    have h2 := (hmark.1.mul_left (a / 2)).hasSum
    rw [(h1.add h2).tsum_eq, tsum_mul_left, tsum_mul_left]
  calc
    H.ε * (∑' n : ℤ, |(n : ℝ) * H.ε| * H.pTime u n)
      ≤ H.ε * (∑' n : ℤ,
          ((1 / (2 * a)) * (((n : ℝ) * H.ε) ^ 2 * H.pTime u n) + (a / 2) * H.pTime u n)) :=
        mul_le_mul_of_nonneg_left (hsum1.tsum_le_tsum hpt hmaj) H.hε_pos.le
    _ = (1 / (2 * a)) * (H.ε * ∑' n : ℤ, ((n : ℝ) * H.ε) ^ 2 * H.pTime u n) +
          (a / 2) * (H.ε * ∑' n : ℤ, H.pTime u n) := by
        rw [htsum_add]; ring
    _ ≤ (1 / (2 * a)) * (2 * u) + (a / 2) * 1 := by
        rw [hmark.2]
        have := H.hpTime_mom2_le u hu
        gcongr
    _ = a := by
        rw [← ha_sq]
        field_simp [ha_pos.ne']
        ring

/-- Short-time off-diagonal bound `p^t_u(n) ≤ (2 / ε^3) u` for `n ≠ 0` and `u > 0`, ensuring
integrability of `(1 + u⁻¹) p_u((0, i), (n ε, j))` near `u = 0`. -/
theorem pTime_offDiag_le {u : ℝ} (hu : 0 < u) {n : ℤ} (hn : n ≠ 0) :
    H.pTime u n ≤ (2 / H.ε ^ 3) * u := by
  have hε : 0 < H.ε := H.hε_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (n : ℝ)]
  have hε_sq : H.ε ^ 2 ≤ ((n : ℝ) * H.ε) ^ 2 := by
    calc
      H.ε ^ 2 = 1 * H.ε ^ 2 := (one_mul _).symm
      _ ≤ (n : ℝ) ^ 2 * H.ε ^ 2 := mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
      _ = ((n : ℝ) * H.ε) ^ 2 := by ring
  have hsingle :
      ((n : ℝ) * H.ε) ^ 2 * H.pTime u n ≤
        ∑' m : ℤ, ((m : ℝ) * H.ε) ^ 2 * H.pTime u m := by
    simpa using Summable.sum_le_tsum ({n} : Finset ℤ)
      (fun m _ => mul_nonneg (sq_nonneg _) (H.hpTime_nn u hu m))
      (H.hpTime_mom2_sum u hu)
  have hmul : H.ε ^ 3 * H.pTime u n ≤ 2 * u := by
    calc
      H.ε ^ 3 * H.pTime u n = H.ε * (H.ε ^ 2 * H.pTime u n) := by ring
      _ ≤ H.ε * (((n : ℝ) * H.ε) ^ 2 * H.pTime u n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hε_sq (H.hpTime_nn u hu n)) hε.le
      _ ≤ H.ε * ∑' m : ℤ, ((m : ℝ) * H.ε) ^ 2 * H.pTime u m :=
          mul_le_mul_of_nonneg_left hsingle hε.le
      _ ≤ 2 * u := H.hpTime_mom2_le u hu
  have hε3 : 0 < H.ε ^ 3 := pow_pos hε 3
  rw [show (2 / H.ε ^ 3) * u = (2 * u) / H.ε ^ 3 by ring, le_div_iff₀ hε3, mul_comm]
  exact hmul

/-- Integrability of the mass-`v` heat integrand on `(0, ∞)` for any `v > 0`. -/
theorem integrableOn_lineGreen_integrand {v : ℝ} (hv : 0 < v) (i j : I) (n : ℤ) :
    IntegrableOn (fun u : ℝ => Real.exp (-v * u) * H.pProd u i j n) (Ioi (0 : ℝ)) := by
  have hmaj : IntegrableOn
      (fun u : ℝ => (1 / (H.ε * H.w j)) * Real.exp (-v * u)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) 0).const_mul _
  have hcont : ContinuousOn
      (fun u : ℝ => Real.exp (-v * u) * H.pProd u i j n) (Ioi (0 : ℝ)) := by
    have hexp : ContinuousOn (fun u : ℝ => Real.exp (-v * u)) (Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hexp.mul ((H.hpTime_cont n).mul (H.hpSpace_cont i j))
  refine Integrable.mono' hmaj
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hnn : 0 ≤ Real.exp (-v * u) * H.pProd u i j n :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (H.hpTime_nn u hu n) (H.hpSpace_nn u hu i j))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm]
  exact mul_le_mul_of_nonneg_right (H.pProd_le_inv_mesh hu i j n) (Real.exp_pos _).le

theorem tail_heat_integral_le {v u : ℝ} (hv : 1 ≤ v) (hu : 0 < u) (i j : I) (n : ℤ) :
    (∫ t in Ioi u, Real.exp (-v * t) * H.pProd t i j n) ≤
      4 * H.C_tm * H.C_sp * (1 + 2 / Real.sqrt u) := by
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hint_f : IntegrableOn
      (fun t : ℝ => Real.exp (-v * t) * H.pProd t i j n) (Ioi u) :=
    (H.integrableOn_lineGreen_integrand hv_pos i j n).mono_set
      (fun t (ht : u < t) => lt_trans hu ht)
  have hmaj_prop := integral_Ioi_exp_add_inv_mul_sqrt hu
  have hmaj_int : IntegrableOn
      (fun t : ℝ => 4 * H.C_tm * H.C_sp * (Real.exp (-t) + 1 / (t * Real.sqrt t))) (Ioi u) :=
    hmaj_prop.1.const_mul _
  have hpt : ∀ t ∈ Ioi u,
      Real.exp (-v * t) * H.pProd t i j n ≤
        4 * H.C_tm * H.C_sp * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by
    intro t (ht_gt : u < t)
    have ht : 0 < t := lt_trans hu ht_gt
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hfactor :
        Real.exp (-v * t) * ((1 + (Real.sqrt t)⁻¹) * (1 + t⁻¹)) ≤
          4 * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have hs1 : Real.sqrt t ≤ 1 := by
          have := Real.sqrt_le_sqrt ht1; simpa using this
        have hinv_s : 1 ≤ (Real.sqrt t)⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hst]; linarith
        have hinv_t : 1 ≤ t⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ ht]; linarith
        have hexp_le1 : Real.exp (-v * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc
          Real.exp (-v * t) * ((1 + (Real.sqrt t)⁻¹) * (1 + t⁻¹))
            ≤ 1 * ((2 * (Real.sqrt t)⁻¹) * (2 * t⁻¹)) := by
              refine mul_le_mul hexp_le1 ?_ (by positivity) zero_le_one
              exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          _ = 4 / (t * Real.sqrt t) := by field_simp [ht.ne', hst.ne']; ring
          _ ≤ 4 * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by
              have := Real.exp_pos (-t)
              have : 4 / (t * Real.sqrt t) = 4 * (1 / (t * Real.sqrt t)) := by ring
              linarith
      · have hs1 : 1 ≤ Real.sqrt t := by
          have := Real.sqrt_le_sqrt ht1.le; simpa using this
        have hinv_s : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
        have hinv_t : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
        have hexp_le : Real.exp (-v * t) ≤ Real.exp (-t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc
          Real.exp (-v * t) * ((1 + (Real.sqrt t)⁻¹) * (1 + t⁻¹))
            ≤ Real.exp (-t) * (2 * 2) := by
              refine mul_le_mul hexp_le ?_ (by positivity) (Real.exp_pos _).le
              exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          _ ≤ 4 * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by
              have : 0 ≤ 1 / (t * Real.sqrt t) := by positivity
              linarith
    unfold pProd
    calc
      Real.exp (-v * t) * (H.pTime t n * H.pSpace t i j)
        ≤ Real.exp (-v * t) *
            ((H.C_tm * (1 + (Real.sqrt t)⁻¹)) * (H.C_sp * (1 + t⁻¹))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul (H.hpTime_le t ht n) (H.hpSpace_le t ht i j)
            (H.hpSpace_nn t ht i j) (mul_nonneg H.hC_tm_pos.le (by positivity))
      _ = H.C_tm * H.C_sp *
            (Real.exp (-v * t) * ((1 + (Real.sqrt t)⁻¹) * (1 + t⁻¹))) := by ring
      _ ≤ H.C_tm * H.C_sp * (4 * (Real.exp (-t) + 1 / (t * Real.sqrt t))) :=
          mul_le_mul_of_nonneg_left hfactor
            (mul_nonneg H.hC_tm_pos.le H.hC_sp_pos.le)
      _ = 4 * H.C_tm * H.C_sp * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by ring
  calc
    (∫ t in Ioi u, Real.exp (-v * t) * H.pProd t i j n)
      ≤ ∫ t in Ioi u,
          4 * H.C_tm * H.C_sp * (Real.exp (-t) + 1 / (t * Real.sqrt t)) :=
        setIntegral_mono_on hint_f hmaj_int measurableSet_Ioi hpt
    _ = 4 * H.C_tm * H.C_sp * (Real.exp (-u) + 2 / Real.sqrt u) := by
        rw [integral_const_mul, hmaj_prop.2]
    _ ≤ 4 * H.C_tm * H.C_sp * (1 + 2 / Real.sqrt u) := by
        have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hC_nn : 0 ≤ 4 * H.C_tm * H.C_sp := by
          have := H.hC_tm_pos; have := H.hC_sp_pos; positivity
        exact mul_le_mul_of_nonneg_left (by linarith) hC_nn

/-- Off-diagonal integrability of `e^{-v u} (1 + u⁻¹) p^t_u(n)` on `(0, ∞)` for `n ≠ 0` and `v ≥ 1`. -/
theorem integrableOn_weighted_pTime_offDiag {v : ℝ} (hv : 1 ≤ v) {n : ℤ} (hn : n ≠ 0) :
    IntegrableOn (fun u : ℝ => Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) (Ioi (0 : ℝ)) := by
  have hmaj_base := (integral_Ioi_two_mul_add_one_exp).1.const_mul (1 / H.ε ^ 3)
  have hcont : ContinuousOn
      (fun u : ℝ => Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) (Ioi (0 : ℝ)) := by
    have hexp : ContinuousOn (fun u : ℝ => Real.exp (-v * u)) (Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hinv : ContinuousOn (fun u : ℝ => 1 + u⁻¹) (Ioi (0 : ℝ)) :=
      continuousOn_const.add (continuousOn_id.inv₀ fun u (hu : 0 < u) => hu.ne')
    exact (hexp.mul hinv).mul (H.hpTime_cont n)
  refine Integrable.mono' hmaj_base (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hnn : 0 ≤ Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n := by
    have := H.hpTime_nn u hu n; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hexp_le : Real.exp (-v * u) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpt := H.pTime_offDiag_le hu hn
  calc
    Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n
      ≤ Real.exp (-u) * (1 + u⁻¹) * ((2 / H.ε ^ 3) * u) := by
        refine mul_le_mul ?_ hpt (H.hpTime_nn u hu n) (by positivity)
        exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = (1 / H.ε ^ 3) * (2 * (u + 1) * Real.exp (-u)) := by
        field_simp [hu.ne', H.hε_pos.ne']

/-- Off-diagonal integrability of `e^{-v u} (1 + u⁻¹) p_u((0, i), (n ε, j))` for `n ≠ 0` and `v ≥ 1`. -/
theorem integrableOn_weighted_pProd_offDiag {v : ℝ} (hv : 1 ≤ v) (i j : I) {n : ℤ} (hn : n ≠ 0) :
    IntegrableOn (fun u : ℝ => Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) (Ioi (0 : ℝ)) := by
  have hmaj := (H.integrableOn_weighted_pTime_offDiag hv hn).const_mul (1 / H.w j)
  have hcont : ContinuousOn
      (fun u : ℝ => Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) (Ioi (0 : ℝ)) := by
    have hexp : ContinuousOn (fun u : ℝ => Real.exp (-v * u)) (Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hinv : ContinuousOn (fun u : ℝ => 1 + u⁻¹) (Ioi (0 : ℝ)) :=
      continuousOn_const.add (continuousOn_id.inv₀ fun u (hu : 0 < u) => hu.ne')
    exact (hexp.mul hinv).mul ((H.hpTime_cont n).mul (H.hpSpace_cont i j))
  refine Integrable.mono' hmaj (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hnn : 0 ≤ Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n :=
    mul_nonneg (by positivity)
      (mul_nonneg (H.hpTime_nn u hu n) (H.hpSpace_nn u hu i j))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold pProd
  calc
    Real.exp (-v * u) * (1 + u⁻¹) * (H.pTime u n * H.pSpace u i j)
      = H.pSpace u i j * (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) := by ring
    _ ≤ (1 / H.w j) * (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) :=
        mul_le_mul_of_nonneg_right (H.pSpace_le_inv_weight hu i j)
          (by have := H.hpTime_nn u hu n; positivity)

theorem hm_cube_offDiag {v : ℝ} (hv : 1 ≤ v) (i j : I) {n : ℤ} (hn : n ≠ 0) :
    (H.lineGreen v i j n) ^ 3 ≤
      384 * (H.C_tm * H.C_sp) ^ 2 *
        ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n := by
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  let f : ℝ → ℝ := fun u => Real.exp (-v * u) * H.pProd u i j n
  let B : ℝ → ℝ := fun u => 4 * H.C_tm * H.C_sp * (1 + 2 / Real.sqrt u)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have hexp : ContinuousOn (fun u : ℝ => Real.exp (-v * u)) (Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hexp.mul ((H.hpTime_cont n).mul (H.hpSpace_cont i j))
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht =>
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (H.hpTime_nn t ht n) (H.hpSpace_nn t ht i j))
  have hf_le : ∀ t > 0, f t ≤ 1 / (H.ε * H.w j) := by
    intro t ht
    dsimp [f]
    have hexp1 : Real.exp (-v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      Real.exp (-v * t) * H.pProd t i j n
        ≤ 1 * (1 / (H.ε * H.w j)) :=
          mul_le_mul hexp1 (H.pProd_le_inv_mesh ht i j n)
            (mul_nonneg (H.hpTime_nn t ht n) (H.hpSpace_nn t ht i j)) zero_le_one
      _ = 1 / (H.ε * H.w j) := one_mul _
  have hf_int : IntegrableOn f (Ioi 0) := H.integrableOn_lineGreen_integrand hv_pos i j n
  have hB_sq_le : ∀ u > 0,
      3 * (B u) ^ 2 ≤ 384 * (H.C_tm * H.C_sp) ^ 2 * (1 + u⁻¹) := by
    intro u hu
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
    have hineq : (1 + 2 / Real.sqrt u) ^ 2 ≤ 8 * (1 + u⁻¹) := by
      have h2 : (1 + 2 / Real.sqrt u) ^ 2 ≤ 2 * (1 + (2 / Real.sqrt u) ^ 2) := by
        have := sq_nonneg (1 - 2 / Real.sqrt u)
        linarith
      have h3 : (2 / Real.sqrt u) ^ 2 = 4 * u⁻¹ := by
        rw [div_pow, hsq_u]; ring
      rw [h3] at h2
      have : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
      linarith
    dsimp [B]
    calc
      3 * (4 * H.C_tm * H.C_sp * (1 + 2 / Real.sqrt u)) ^ 2
        = 48 * (H.C_tm * H.C_sp) ^ 2 * (1 + 2 / Real.sqrt u) ^ 2 := by ring
      _ ≤ 48 * (H.C_tm * H.C_sp) ^ 2 * (8 * (1 + u⁻¹)) :=
          mul_le_mul_of_nonneg_left hineq (by positivity)
      _ = 384 * (H.C_tm * H.C_sp) ^ 2 * (1 + u⁻¹) := by ring
  have hmaj_int : IntegrableOn
      (fun u : ℝ => 384 * (H.C_tm * H.C_sp) ^ 2 *
        (Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n)) (Ioi 0) :=
    (H.integrableOn_weighted_pProd_offDiag hv i j hn).const_mul _
  have hB_int : IntegrableOn (fun u => 3 * (B u) ^ 2 * f u) (Ioi 0) := by
    have hcont_Bf : ContinuousOn (fun u => 3 * (B u) ^ 2 * f u) (Ioi 0) := by
      have hcont_B : ContinuousOn B (Ioi 0) := by
        refine continuousOn_const.mul (continuousOn_const.add ?_)
        exact continuousOn_const.div Real.continuous_sqrt.continuousOn
          fun u (hu : 0 < u) => (Real.sqrt_pos.mpr hu).ne'
      exact (continuousOn_const.mul (hcont_B.pow 2)).mul hf_cont
    refine Integrable.mono' hmaj_int (hcont_Bf.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hnn : 0 ≤ 3 * (B u) ^ 2 * f u :=
      mul_nonneg (by positivity) (hf_nn u hu)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      3 * (B u) ^ 2 * f u
        ≤ (384 * (H.C_tm * H.C_sp) ^ 2 * (1 + u⁻¹)) * f u :=
          mul_le_mul_of_nonneg_right (hB_sq_le u hu) (hf_nn u hu)
      _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
            (Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) := by
          dsimp [f]; ring
  have h_atTop : Tendsto (fun u => ∫ t in Ioi u, f t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let C_B : ℝ := 4 * H.C_tm * H.C_sp
    have hCB_pos : 0 < C_B := by dsimp [C_B]; have := H.hC_tm_pos; have := H.hC_sp_pos; positivity
    refine ⟨max 1 ((3 * C_B / δ) ^ 2 + 1), fun u hu => ?_⟩
    have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
    have huδ : (3 * C_B / δ) ^ 2 + 1 ≤ u := le_trans (le_max_right _ _) hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hnn_int : 0 ≤ ∫ t in Ioi u, f t :=
      setIntegral_nonneg measurableSet_Ioi fun t (ht : u < t) => hf_nn t (lt_trans hu_pos ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
    have hmaj_prop := integral_Ioi_exp_add_inv_mul_sqrt hu_pos
    -- Direct tighter `atTop` tail bound using `e^{-u} + 2 / √u ≤ 3 / √u` for `u ≥ 1`
    have htail_u : (∫ t in Ioi u, f t) ≤ C_B * (Real.exp (-u) + 2 / Real.sqrt u) := by
      -- Already proved inside `tail_heat_integral_le` before bounding `Real.exp (-u) ≤ 1`;
      -- let's reproduce the 3-line majorant directly:
      have hint_fu : IntegrableOn f (Ioi u) :=
        hf_int.mono_set fun t (ht : u < t) => lt_trans hu_pos ht
      have hmaj_u : IntegrableOn
          (fun t : ℝ => C_B * (Real.exp (-t) + 1 / (t * Real.sqrt t))) (Ioi u) :=
        hmaj_prop.1.const_mul _
      calc
        (∫ t in Ioi u, f t)
          ≤ ∫ t in Ioi u, C_B * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by
            refine setIntegral_mono_on hint_fu hmaj_u measurableSet_Ioi fun t (ht : u < t) => ?_
            have ht1 : 1 < t := lt_of_le_of_lt hu1 ht
            have ht_pos : 0 < t := lt_trans zero_lt_one ht1
            have hs1 : 1 ≤ Real.sqrt t := by
              have := Real.sqrt_le_sqrt ht1.le; simpa using this
            have hinv_s : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
            have hinv_t : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
            have hexp_le : Real.exp (-v * t) ≤ Real.exp (-t) :=
              Real.exp_le_exp.mpr (by nlinarith)
            dsimp [f, pProd, C_B]
            calc
              Real.exp (-v * t) * (H.pTime t n * H.pSpace t i j)
                ≤ Real.exp (-t) * ((H.C_tm * 2) * (H.C_sp * 2)) := by
                  refine mul_le_mul hexp_le ?_
                    (mul_nonneg (H.hpTime_nn t ht_pos n) (H.hpSpace_nn t ht_pos i j))
                    (Real.exp_pos _).le
                  exact mul_le_mul
                    ((H.hpTime_le t ht_pos n).trans (by nlinarith [H.hC_tm_pos]))
                    ((H.hpSpace_le t ht_pos i j).trans (by nlinarith [H.hC_sp_pos]))
                    (H.hpSpace_nn t ht_pos i j) (by have := H.hC_tm_pos; positivity)
              _ = 4 * H.C_tm * H.C_sp * Real.exp (-t) := by ring
              _ ≤ 4 * H.C_tm * H.C_sp * (Real.exp (-t) + 1 / (t * Real.sqrt t)) := by
                  have : 0 ≤ 1 / (t * Real.sqrt t) := by positivity
                  have := H.hC_tm_pos; have := H.hC_sp_pos
                  nlinarith
        _ = C_B * (Real.exp (-u) + 2 / Real.sqrt u) := by
            rw [integral_const_mul, hmaj_prop.2]
    have hexp_sqrt : Real.exp (-u) ≤ 1 / Real.sqrt u := by
      have h1 : Real.sqrt u ≤ u := by
        nlinarith [Real.sq_sqrt hu_pos.le, Real.sqrt_nonneg u]
      have h2 : Real.sqrt u ≤ Real.exp u :=
        le_trans h1 (by linarith [Real.add_one_le_exp u])
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hsu_pos h2
    have hle_3 : C_B * (Real.exp (-u) + 2 / Real.sqrt u) ≤ 3 * C_B / Real.sqrt u := by
      calc
        C_B * (Real.exp (-u) + 2 / Real.sqrt u)
          ≤ C_B * (1 / Real.sqrt u + 2 / Real.sqrt u) :=
            mul_le_mul_of_nonneg_left (by linarith) hCB_pos.le
        _ = 3 * C_B / Real.sqrt u := by ring
    have hs_gt : 3 * C_B / δ < Real.sqrt u := by
      have : (3 * C_B / δ) ^ 2 < u := by linarith
      exact (Real.lt_sqrt (by positivity)).mpr this
    have hlt_δ : 3 * C_B / Real.sqrt u < δ := by
      have hmul := (div_lt_iff₀ hδ).mp hs_gt
      rw [div_lt_iff₀ hsu_pos]
      linarith
    exact lt_of_le_of_lt (htail_u.trans hle_3) hlt_δ
  have hcube := cube_integral_Ioi_le
    (by have := H.hε_pos; have := H.hw_pos j; positivity)
    hf_cont hf_nn hf_le hf_int
    (fun u hu => H.tail_heat_integral_le hv hu i j n)
    hB_int h_atTop
  unfold lineGreen
  refine hcube.trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on hB_int hmaj_int measurableSet_Ioi fun u (hu : 0 < u) => ?_
  calc
    3 * (B u) ^ 2 * f u
      ≤ (384 * (H.C_tm * H.C_sp) ^ 2 * (1 + u⁻¹)) * f u :=
        mul_le_mul_of_nonneg_right (hB_sq_le u hu) (hf_nn u hu)
    _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
          (Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) := by
        dsimp [f]; ring

/-- Off-diagonal cubic row bound contracting spatial weights `∑_j w_j p^x_u(i, j) = 1`:
`B_{v, i}(n) ≤ 384 (C_tm C_sp)^2 ∫_0^∞ e^{-v u} (1 + u⁻¹) p^t_u(n) du` for `n ≠ 0` and `v ≥ 1`. -/
theorem cubicRow_offDiag_le {v : ℝ} (hv : 1 ≤ v) (i : I) {n : ℤ} (hn : n ≠ 0) :
    H.cubicRow v i n ≤
      384 * (H.C_tm * H.C_sp) ^ 2 *
        ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n := by
  unfold cubicRow
  calc
    ∑ j : I, H.w j * (H.lineGreen v i j n) ^ 3
      ≤ ∑ j : I, H.w j *
          (384 * (H.C_tm * H.C_sp) ^ 2 *
            ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (H.hm_cube_offDiag hv i j hn) (H.hw_pos j).le
    _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
          ∑ j : I,
            ∫ u in Ioi (0 : ℝ),
              H.w j * (Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (H.w j), mul_assoc, ← integral_const_mul]
    _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
          ∫ u in Ioi (0 : ℝ),
            ∑ j : I, H.w j * (Real.exp (-v * u) * (1 + u⁻¹) * H.pProd u i j n) := by
        rw [← integral_finsetSum Finset.univ
          (fun j _ => (H.integrableOn_weighted_pProd_offDiag hv i j hn).const_mul (H.w j))]
    _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
          ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
        unfold pProd
        have hsum_j :
            ∑ j : I, H.w j * (Real.exp (-v * u) * (1 + u⁻¹) * (H.pTime u n * H.pSpace u i j)) =
              (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) *
                (∑ j : I, H.w j * H.pSpace u i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_j, H.hpSpace_markov u hu i, mul_one]

/-- Nonnegativity and even time-reflection symmetry `B_{v, i}(-n) = B_{v, i}(n)` of `cubicRow`. -/
theorem cubicRow_nonneg_and_even {v : ℝ} (_hv : 0 < v) (i : I) (n : ℤ) :
    0 ≤ H.cubicRow v i n ∧ H.cubicRow v i (-n) = H.cubicRow v i n := by
  constructor
  · unfold cubicRow
    refine Finset.sum_nonneg fun j _ => mul_nonneg (H.hw_pos j).le ?_
    have hlg_nn : 0 ≤ H.lineGreen v i j n := by
      unfold lineGreen pProd
      exact setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) =>
        mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (H.hpTime_nn u hu n) (H.hpSpace_nn u hu i j))
    exact pow_nonneg hlg_nn 3
  · unfold cubicRow lineGreen pProd
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [H.hpTime_even u hu n]

theorem cubicRow_moments_le {v : ℝ} (hv : 1 ≤ v) (i : I) :
    let c₁ : ℝ := 4608 * Real.exp 1 * (H.C_tm * H.C_sp) ^ 2
    let c₂ : ℝ := 1536 * (H.C_tm * H.C_sp) ^ 2
    Summable (H.cubicRow v i) ∧
    (Summable (fun n : ℤ => |(n : ℝ) * H.ε| * H.cubicRow v i n) ∧
      H.ε * (∑' n : ℤ, |(n : ℝ) * H.ε| * H.cubicRow v i n) ≤ c₁) ∧
    (Summable (fun n : ℤ => ((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) ∧
      H.ε * (∑' n : ℤ, ((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) ≤ c₂) := by
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hε : 0 < H.ε := H.hε_pos
  let c₁ : ℝ := 4608 * Real.exp 1 * (H.C_tm * H.C_sp) ^ 2
  let c₂ : ℝ := 1536 * (H.C_tm * H.C_sp) ^ 2
  -- Second moment finite-subset bound
  have hfin_mom2 : ∀ F : Finset ℤ,
      ∑ n ∈ F, H.ε * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) ≤ c₂ := by
    intro F
    let F' : Finset ℤ := F.erase 0
    have herase_eq :
        ∑ n ∈ F, H.ε * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) =
          ∑ n ∈ F', H.ε * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) := by
      by_cases h0 : (0 : ℤ) ∈ F
      · rw [← Finset.add_sum_erase F _ h0]
        simp [F']
      · dsimp only [F']
        rw [Finset.erase_eq_of_notMem h0]
    rw [herase_eq]
    calc
      ∑ n ∈ F', H.ε * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n)
        ≤ ∑ n ∈ F', H.ε * (((n : ℝ) * H.ε) ^ 2 *
            (384 * (H.C_tm * H.C_sp) ^ 2 *
              ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (H.cubicRow_offDiag_le hv i hn0) (sq_nonneg _)) hε.le
      _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
            ∑ n ∈ F',
              ∫ u in Ioi (0 : ℝ),
                (H.ε * ((n : ℝ) * H.ε) ^ 2) *
                  (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← mul_assoc, ← mul_assoc, mul_comm (H.ε * ((n : ℝ) * H.ε) ^ 2),
            mul_assoc, ← integral_const_mul]
      _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
            ∫ u in Ioi (0 : ℝ),
              ∑ n ∈ F',
                (H.ε * ((n : ℝ) * H.ε) ^ 2) *
                  (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) := by
          rw [← integral_finsetSum F' fun n hn =>
            (H.integrableOn_weighted_pTime_offDiag hv (Finset.ne_of_mem_erase hn)).const_mul _]
      _ ≤ 384 * (H.C_tm * H.C_sp) ^ 2 *
            ∫ u in Ioi (0 : ℝ), 2 * (u + 1) * Real.exp (-u) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on
              (integrable_finsetSum F' fun n hn =>
                (H.integrableOn_weighted_pTime_offDiag hv (Finset.ne_of_mem_erase hn)).const_mul _)
              integral_Ioi_two_mul_add_one_exp.1
              measurableSet_Ioi fun u (hu : 0 < u) => ?_)
            (by positivity)
          have hfactor :
              (∑ n ∈ F',
                  (H.ε * ((n : ℝ) * H.ε) ^ 2) *
                    (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n)) =
                Real.exp (-v * u) * (1 + u⁻¹) *
                  (H.ε * ∑ n ∈ F', ((n : ℝ) * H.ε) ^ 2 * H.pTime u n) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
          rw [hfactor]
          have hpart_le :
              H.ε * ∑ n ∈ F', ((n : ℝ) * H.ε) ^ 2 * H.pTime u n ≤ 2 * u := by
            calc
              H.ε * ∑ n ∈ F', ((n : ℝ) * H.ε) ^ 2 * H.pTime u n
                ≤ H.ε * ∑' n : ℤ, ((n : ℝ) * H.ε) ^ 2 * H.pTime u n :=
                  mul_le_mul_of_nonneg_left
                    (Summable.sum_le_tsum F'
                      (fun m _ => mul_nonneg (sq_nonneg _) (H.hpTime_nn u hu m))
                      (H.hpTime_mom2_sum u hu))
                    hε.le
              _ ≤ 2 * u := H.hpTime_mom2_le u hu
          have hexp_le : Real.exp (-v * u) ≤ Real.exp (-u) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc
            Real.exp (-v * u) * (1 + u⁻¹) *
                (H.ε * ∑ n ∈ F', ((n : ℝ) * H.ε) ^ 2 * H.pTime u n)
              ≤ Real.exp (-u) * (1 + u⁻¹) * (2 * u) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (by positivity)) hpart_le
                  (mul_nonneg hε.le (Finset.sum_nonneg fun m _ =>
                    mul_nonneg (sq_nonneg _) (H.hpTime_nn u hu m)))
                  (by positivity)
            _ = 2 * (u + 1) * Real.exp (-u) := by field_simp [hu.ne']
      _ = c₂ := by
          rw [integral_Ioi_two_mul_add_one_exp.2]
          dsimp [c₂]; ring
  have hnn_mom2 : ∀ n : ℤ, 0 ≤ H.ε * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) :=
    fun n => mul_nonneg hε.le
      (mul_nonneg (sq_nonneg _) (H.cubicRow_nonneg_and_even hv_pos i n).1)
  have hsum_eps_mom2 : Summable (fun n : ℤ =>
      H.ε * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n)) :=
    summable_of_sum_le hnn_mom2 hfin_mom2
  have hsum_mom2 : Summable (fun n : ℤ => ((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) := by
    have h1 := hsum_eps_mom2.mul_left H.ε⁻¹
    refine h1.congr fun n => ?_
    field_simp [hε.ne']
  have hle_mom2 : H.ε * (∑' n : ℤ, ((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) ≤ c₂ := by
    rw [← tsum_mul_left]
    exact Real.tsum_le_of_sum_le hnn_mom2 hfin_mom2
  -- First moment finite-subset bound
  have hfin_mom1 : ∀ F : Finset ℤ,
      ∑ n ∈ F, H.ε * (|(n : ℝ) * H.ε| * H.cubicRow v i n) ≤ c₁ := by
    intro F
    let F' : Finset ℤ := F.erase 0
    have herase_eq :
        ∑ n ∈ F, H.ε * (|(n : ℝ) * H.ε| * H.cubicRow v i n) =
          ∑ n ∈ F', H.ε * (|(n : ℝ) * H.ε| * H.cubicRow v i n) := by
      by_cases h0 : (0 : ℤ) ∈ F
      · rw [← Finset.add_sum_erase F _ h0]
        simp [F']
      · dsimp only [F']
        rw [Finset.erase_eq_of_notMem h0]
    rw [herase_eq]
    calc
      ∑ n ∈ F', H.ε * (|(n : ℝ) * H.ε| * H.cubicRow v i n)
        ≤ ∑ n ∈ F', H.ε * (|(n : ℝ) * H.ε| *
            (384 * (H.C_tm * H.C_sp) ^ 2 *
              ∫ u in Ioi (0 : ℝ), Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hn
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (H.cubicRow_offDiag_le hv i hn0) (abs_nonneg _)) hε.le
      _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
            ∑ n ∈ F',
              ∫ u in Ioi (0 : ℝ),
                (H.ε * |(n : ℝ) * H.ε|) *
                  (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← mul_assoc, ← mul_assoc, mul_comm (H.ε * |(n : ℝ) * H.ε|),
            mul_assoc, ← integral_const_mul]
      _ = 384 * (H.C_tm * H.C_sp) ^ 2 *
            ∫ u in Ioi (0 : ℝ),
              ∑ n ∈ F',
                (H.ε * |(n : ℝ) * H.ε|) *
                  (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n) := by
          rw [← integral_finsetSum F' fun n hn =>
            (H.integrableOn_weighted_pTime_offDiag hv (Finset.ne_of_mem_erase hn)).const_mul _]
      _ ≤ 384 * (H.C_tm * H.C_sp) ^ 2 *
            ∫ u in Ioi (0 : ℝ),
              Real.exp 1 *
                (2 * (Real.sqrt u + 1 / Real.sqrt u) * Real.exp (-Real.sqrt u)) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on
              (integrable_finsetSum F' fun n hn =>
                (H.integrableOn_weighted_pTime_offDiag hv (Finset.ne_of_mem_erase hn)).const_mul _)
              (integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.1.const_mul (Real.exp 1))
              measurableSet_Ioi fun u (hu : 0 < u) => ?_)
            (by positivity)
          have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
          have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
          have hfactor :
              (∑ n ∈ F',
                  (H.ε * |(n : ℝ) * H.ε|) *
                    (Real.exp (-v * u) * (1 + u⁻¹) * H.pTime u n)) =
                Real.exp (-v * u) * (1 + u⁻¹) *
                  (H.ε * ∑ n ∈ F', |(n : ℝ) * H.ε| * H.pTime u n) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
          rw [hfactor]
          have hpart_le :
              H.ε * ∑ n ∈ F', |(n : ℝ) * H.ε| * H.pTime u n ≤ 2 * Real.sqrt u := by
            have hmom1 := H.pTime_mom1_le hu
            have hsqrt2 : Real.sqrt (2 * u) ≤ 2 * Real.sqrt u := by
              rw [Real.sqrt_mul two_pos.le]
              have : Real.sqrt 2 ≤ 2 := by
                have h4 : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
                have h4_eq : Real.sqrt 4 = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
                rwa [h4_eq] at h4
              exact mul_le_mul_of_nonneg_right this hsu.le
            calc
              H.ε * ∑ n ∈ F', |(n : ℝ) * H.ε| * H.pTime u n
                ≤ H.ε * ∑' n : ℤ, |(n : ℝ) * H.ε| * H.pTime u n :=
                  mul_le_mul_of_nonneg_left
                    (Summable.sum_le_tsum F'
                      (fun m _ => mul_nonneg (abs_nonneg _) (H.hpTime_nn u hu m))
                      hmom1.1)
                    hε.le
              _ ≤ Real.sqrt (2 * u) := hmom1.2
              _ ≤ 2 * Real.sqrt u := hsqrt2
          have hexp_le : Real.exp (-v * u) ≤ Real.exp 1 * Real.exp (-Real.sqrt u) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hvu : -v * u ≤ -u := by nlinarith
            have hsu_u : -u ≤ 1 - Real.sqrt u := by
              have := sq_nonneg (Real.sqrt u - 1 / 2)
              nlinarith [hsq_u]
            linarith
          calc
            Real.exp (-v * u) * (1 + u⁻¹) *
                (H.ε * ∑ n ∈ F', |(n : ℝ) * H.ε| * H.pTime u n)
              ≤ (Real.exp 1 * Real.exp (-Real.sqrt u)) * (1 + u⁻¹) * (2 * Real.sqrt u) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (by positivity)) hpart_le
                  (mul_nonneg hε.le (Finset.sum_nonneg fun m _ =>
                    mul_nonneg (abs_nonneg _) (H.hpTime_nn u hu m)))
                  (by positivity)
            _ = Real.exp 1 *
                  (2 * (Real.sqrt u + 1 / Real.sqrt u) * Real.exp (-Real.sqrt u)) := by
                field_simp [hu.ne', hsu.ne']
                nlinarith [hsq_u, Real.exp_pos (-Real.sqrt u)]
      _ = c₁ := by
          rw [integral_const_mul, integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.2]
          dsimp [c₁]; ring
  have hnn_mom1 : ∀ n : ℤ, 0 ≤ H.ε * (|(n : ℝ) * H.ε| * H.cubicRow v i n) :=
    fun n => mul_nonneg hε.le
      (mul_nonneg (abs_nonneg _) (H.cubicRow_nonneg_and_even hv_pos i n).1)
  have hsum_eps_mom1 : Summable (fun n : ℤ =>
      H.ε * (|(n : ℝ) * H.ε| * H.cubicRow v i n)) :=
    summable_of_sum_le hnn_mom1 hfin_mom1
  have hsum_mom1 : Summable (fun n : ℤ => |(n : ℝ) * H.ε| * H.cubicRow v i n) := by
    have h1 := hsum_eps_mom1.mul_left H.ε⁻¹
    refine h1.congr fun n => ?_
    field_simp [hε.ne']
  have hle_mom1 : H.ε * (∑' n : ℤ, |(n : ℝ) * H.ε| * H.cubicRow v i n) ≤ c₁ := by
    rw [← tsum_mul_left]
    exact Real.tsum_le_of_sum_le hnn_mom1 hfin_mom1
  -- Summability of `cubicRow v i` itself from `hsum_mom2` + single `n = 0` term
  have hsum_B : Summable (H.cubicRow v i) := by
    have hmaj_B : Summable (fun n : ℤ =>
        (1 / H.ε ^ 2) * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) +
          if n = 0 then H.cubicRow v i 0 else 0) :=
      (hsum_mom2.mul_left (1 / H.ε ^ 2)).add (hasSum_ite_eq (0 : ℤ) (H.cubicRow v i 0)).summable
    refine Summable.of_nonneg_of_le
      (fun n => (H.cubicRow_nonneg_and_even hv_pos i n).1) (fun n => ?_) hmaj_B
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
        nlinarith [sq_abs (n : ℝ)]
      have hratio : 1 ≤ (1 / H.ε ^ 2) * ((n : ℝ) * H.ε) ^ 2 := by
        have : (1 / H.ε ^ 2) * ((n : ℝ) * H.ε) ^ 2 = (n : ℝ) ^ 2 := by
          field_simp [hε.ne']
        rwa [this]
      calc
        H.cubicRow v i n = 1 * H.cubicRow v i n := (one_mul _).symm
        _ ≤ ((1 / H.ε ^ 2) * ((n : ℝ) * H.ε) ^ 2) * H.cubicRow v i n :=
            mul_le_mul_of_nonneg_right hratio (H.cubicRow_nonneg_and_even hv_pos i n).1
        _ = (1 / H.ε ^ 2) * (((n : ℝ) * H.ε) ^ 2 * H.cubicRow v i n) := by ring
  exact ⟨hsum_B, ⟨hsum_mom1, hle_mom1⟩, ⟨hsum_mom2, hle_mom2⟩⟩

end ProductHeatData

theorem cube_tsum_sub_tsum_cube_le {ι : Type*} [DecidableEq ι] {a : ι → ℝ} (i₀ : ι)
    (ha_nn : ∀ i : ι, 0 ≤ a i) (ha_sum : Summable a) :
    Summable (fun i : ι => (a i) ^ 3) ∧
    Summable (fun i : ι => if i = i₀ then 0 else a i) ∧
    (∑' i : ι, a i) ^ 3 - (∑' i : ι, (a i) ^ 3) ≤
      3 * (∑' i : ι, if i = i₀ then 0 else a i) * (∑' i : ι, a i) ^ 2 := by
  let S : ℝ := ∑' i : ι, a i
  have hle_S : ∀ i : ι, a i ≤ S := fun i => by
    simpa [S] using Summable.sum_le_tsum ({i} : Finset ι) (fun j _ => ha_nn j) ha_sum
  have hS_nn : 0 ≤ S := le_trans (ha_nn i₀) (hle_S i₀)
  have hcube_sum : Summable (fun i : ι => (a i) ^ 3) := by
    refine Summable.of_nonneg_of_le (fun i => pow_nonneg (ha_nn i) 3) (fun i => ?_)
      (ha_sum.mul_left (S ^ 2))
    calc
      (a i) ^ 3 = (a i) ^ 2 * a i := by ring
      _ ≤ S ^ 2 * a i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha_nn i) (hle_S i) 2) (ha_nn i)
  let r : ι → ℝ := fun i => if i = i₀ then 0 else a i
  have hr_nn : ∀ i : ι, 0 ≤ r i := fun i => by
    dsimp [r]; split_ifs <;> [exact le_rfl; exact ha_nn i]
  have hr_le : ∀ i : ι, r i ≤ a i := fun i => by
    dsimp [r]; split_ifs <;> [exact ha_nn i; exact le_rfl]
  have hr_sum : Summable r := Summable.of_nonneg_of_le hr_nn hr_le ha_sum
  let R : ℝ := ∑' i : ι, r i
  have hR_nn : 0 ≤ R := by
    dsimp [R]
    exact tsum_nonneg hr_nn
  have hS_eq : S = a i₀ + R := by
    have h1 := (hasSum_ite_eq i₀ (a i₀)).add hr_sum.hasSum
    have hcongr : (fun i : ι => (if i = i₀ then a i₀ else 0) + r i) = a := by
      ext i; dsimp [r]; by_cases h : i = i₀ <;> simp [h]
    rw [hcongr] at h1
    dsimp only [S, R]
    rw [← h1.tsum_eq]
  have hcube_ge : (a i₀) ^ 3 ≤ ∑' i : ι, (a i) ^ 3 := by
    simpa using Summable.sum_le_tsum ({i₀} : Finset ι)
      (fun j _ => pow_nonneg (ha_nn j) 3) hcube_sum
  refine ⟨hcube_sum, hr_sum, ?_⟩
  change S ^ 3 - (∑' i : ι, (a i) ^ 3) ≤ 3 * R * S ^ 2
  calc
    S ^ 3 - (∑' i : ι, (a i) ^ 3)
      ≤ S ^ 3 - (a i₀) ^ 3 := by linarith
    _ = (a i₀ + R) ^ 3 - (a i₀) ^ 3 := by rw [hS_eq]
    _ ≤ 3 * R * (a i₀ + R) ^ 2 := by
        have hdiff : 3 * R * (a i₀ + R) ^ 2 - ((a i₀ + R) ^ 3 - (a i₀) ^ 3) =
            3 * a i₀ * R ^ 2 + 2 * R ^ 3 := by ring
        have := ha_nn i₀
        have : 0 ≤ 3 * a i₀ * R ^ 2 + 2 * R ^ 3 := by positivity
        linarith
    _ = 3 * R * S ^ 2 := by rw [← hS_eq]

end Ordered.FiniteParts
