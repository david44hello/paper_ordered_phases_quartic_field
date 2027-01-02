-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatQuotients
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! One-dimensional tools. Uniform difference quotients of periodic functions, and the periodic solution of the Sturm-Liouville equation by a contraction. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology BoundedContinuousFunction
namespace Ordered.Charts.RingHeat


section Tail
variable {k : ℝ}

def tail (k : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ s in Ioi 0, exp (-k*s) * g (x - s)

theorem tail_shift (g : ℝ → ℝ) (c x : ℝ) : tail k (fun y => g (y + c)) x = tail k g (x + c) := by
  unfold tail
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  dsimp only
  rw [show x - s + c = x + c - s by ring]

variable {g : ℝ → ℝ} {B : ℝ}

theorem tail_int (hk : 0 < k) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    IntegrableOn (fun s => exp (-k*s) * g (x - s)) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -k) (by linarith) 0).mul_const B
  refine Integrable.mono' h (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_exp]
  exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le

theorem tail_bound (hk : 0 < k) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    |tail k g x| ≤ B/k := by
  have h := norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (a := -k) (by linarith) 0).mul_const B)
    (f := fun s => exp (-k*s) * g (x - s)) (ae_of_all _ fun s => by
      rw [norm_mul, Real.norm_eq_abs, abs_exp]
      exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le)
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -k) (by linarith) 0] at h
  refine h.trans_eq ?_
  simp only [mul_zero, exp_zero]
  field_simp

theorem tail_eq (g : ℝ → ℝ) (x : ℝ) :
    tail k g x = exp (-k*x) * ∫ y in Iic x, exp (k*y) * g y := by
  rw [integral_Iic_eq_integral_Iio, ← integral_const_mul, tail,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
    ← integral_sub_left_eq_self _ _ x]
  congr 1
  funext s
  by_cases hs : s < x
  · rw [indicator_of_mem (show x - s ∈ Ioi 0 by simpa using hs),
      indicator_of_mem (show s ∈ Iio x from hs), ← mul_assoc, ← exp_add, sub_sub_cancel]
    congr 2
    ring
  · rw [indicator_of_notMem (show x - s ∉ Ioi 0 by simpa using hs),
      indicator_of_notMem (show s ∉ Iio x from hs)]

theorem tail_deriv (hk : 0 < k) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    HasDerivAt (tail k g) (-k * tail k g x + g x) x := by
  let φ := fun y => exp (k*y) * g y
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hi (z : ℝ) : IntegrableOn φ (Iic z) := by
    have h := (integrableOn_exp_mul_Iic hk z).mul_const B
    refine Integrable.mono' h hφ.aestronglyMeasurable.restrict (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_exp]
    exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le
  have h1 : HasDerivAt (fun z => ∫ y in Iic z, φ y) (φ x) x := by
    have h2 := (hφ.integral_hasStrictDerivAt 0 x).hasDerivAt.add_const (∫ y in Iic 0, φ y)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change _ = (∫ y in (0:ℝ)..z, φ y) + _
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi z)]
    ring
  have h3 : HasDerivAt (fun z => exp (-k*z)) (exp (-k*x) * -k) x := by
    simpa using ((hasDerivAt_id' x).const_mul (-k)).exp
  have h4 := h3.mul h1
  have he : tail k g = fun z => exp (-k*z) * ∫ y in Iic z, φ y := funext fun z => tail_eq g z
  rw [he]
  refine h4.congr_deriv ?_
  dsimp only
  have h5 : exp (-k*x) * φ x = g x := by
    unfold φ
    rw [← mul_assoc, ← exp_add]
    simp
  rw [h5]
  ring

/-- The Green operator of k² - d²/dx² on bounded functions. -/
def green1 (k : ℝ) (g : ℝ → ℝ) (x : ℝ) := (tail k g x + tail k (fun y => g (-y)) (-x))/(2*k)
def green2 (k : ℝ) (g : ℝ → ℝ) (x : ℝ) := (tail k (fun y => g (-y)) (-x) - tail k g x)/2

theorem green_first (hk : 0 < k) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    HasDerivAt (green1 k g) (green2 k g x) x := by
  have h1 := tail_deriv hk hg hb x
  have h2 := (tail_deriv hk (hg.comp continuous_neg) (fun y => hb (-y)) (-x)).comp x
    (hasDerivAt_neg x)
  refine ((h1.add h2).div_const (2*k)).congr_deriv ?_
  simp only [green2, Function.comp_def, neg_neg]
  field_simp
  ring

theorem green_second (hk : 0 < k) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    HasDerivAt (green2 k g) (k^2 * green1 k g x - g x) x := by
  have h1 := tail_deriv hk hg hb x
  have h2 := (tail_deriv hk (hg.comp continuous_neg) (fun y => hb (-y)) (-x)).comp x
    (hasDerivAt_neg x)
  refine ((h2.sub h1).div_const 2).congr_deriv ?_
  simp only [green1, Function.comp_def, neg_neg]
  field_simp
  ring

theorem green_bound (hk : 0 < k) (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    |green1 k g x| ≤ B/k^2 := by
  have h1 := tail_bound hk hg hb x
  have h2 := tail_bound hk (hg.comp continuous_neg) (fun y => hb (-y)) (-x)
  rw [green1, abs_div, abs_of_pos (show 0 < 2*k by positivity), div_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  field_simp
  ring

theorem green_shift (g : ℝ → ℝ) (c x : ℝ) :
    green1 k (fun y => g (y+c)) x = green1 k g (x+c) := by
  unfold green1
  rw [tail_shift]
  have h := tail_shift (k := k) (fun y => g (-y)) (-c) (-x)
  simp only [neg_add, neg_neg] at h ⊢
  rw [h]

theorem tail_sub {f : ℝ → ℝ} {A : ℝ} (hk : 0 < k) (hf : Continuous f) (ha : ∀ x, |f x| ≤ A)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    tail k (fun y => f y - g y) x = tail k f x - tail k g x := by
  unfold tail
  rw [← integral_sub (tail_int hk hf ha x) (tail_int hk hg hb x)]
  simp only [mul_sub]

theorem green_sub {f : ℝ → ℝ} {A : ℝ} (hk : 0 < k) (hf : Continuous f) (ha : ∀ x, |f x| ≤ A)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) (x : ℝ) :
    green1 k (fun y => f y - g y) x = green1 k f x - green1 k g x := by
  have h1 := tail_sub hk hf ha hg hb x
  have h2 : tail k (fun y => f (-y) - g (-y)) (-x) = _ :=
    tail_sub hk (hf.comp continuous_neg) (fun y => ha (-y))
      (hg.comp continuous_neg) (fun y => hb (-y)) (-x)
  simp only [Function.comp_def] at h2
  unfold green1
  rw [h1, h2]
  ring

end Tail

theorem periodic_bounded {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic u T)
    (hu : Continuous u) : ∃ B, ∀ x, |u x| ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hu.continuousOn
  refine ⟨B, fun x => ?_⟩
  have h := hB (toIcoMod hT 0 x) (by
    have := toIcoMod_mem_Ico hT 0 x
    rw [zero_add] at this
    exact ⟨this.1,this.2.le⟩)
  rwa [Real.norm_eq_abs, toIcoMod, hp.sub_zsmul_eq] at h

/-- The periodic solution of -w'' + U w = h for U ≥ 1. -/
theorem sturm {T : ℝ} (hT : 0 < T) {U h : ℝ → ℝ} (hU : Continuous U) (hh : Continuous h)
    (pU : Function.Periodic U T) (ph : Function.Periodic h T) (h1 : ∀ x, 1 ≤ U x) :
    ∃ w v : ℝ → ℝ, Function.Periodic w T ∧ (∀ t, HasDerivAt w (v t) t) ∧
      ∀ t, HasDerivAt v (U t * w t - h t) t := by
  obtain ⟨M,hM⟩ := periodic_bounded hT pU hU
  obtain ⟨H,hH⟩ := periodic_bounded hT ph hh
  have hM1 : 1 ≤ M := (h1 0).trans ((le_abs_self _).trans (hM 0))
  have hM0 : 0 < M := by linarith
  let k := √M
  have hk : 0 < k := sqrt_pos.mpr hM0
  have hk2 : k^2 = M := sq_sqrt hM0.le
  have hc (x : ℝ) : |M - U x| ≤ M - 1 := by
    rw [abs_of_nonneg (by linarith [(le_abs_self _).trans (hM x)])]
    linarith [h1 x]
  let G (w : ℝ →ᵇ ℝ) (x : ℝ) := h x + (M - U x) * w x
  have hG (w : ℝ →ᵇ ℝ) : Continuous (G w) := by
    have := w.continuous
    unfold G; fun_prop
  have bG (w : ℝ →ᵇ ℝ) (x : ℝ) : |G w x| ≤ H + (M-1) * ‖w‖ := by
    refine (abs_add_le _ _).trans (add_le_add (hH x) ?_)
    rw [abs_mul]
    exact mul_le_mul (hc x) (w.norm_coe_le_norm x) (abs_nonneg _) (by linarith)
  let Ψ (w : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (green1 k (G w))
    (continuous_iff_continuousAt.mpr fun x => (green_first hk (hG w) (bG w) x).continuousAt)
    ((H + (M-1) * ‖w‖)/k^2) (green_bound hk (hG w) (bG w))
  have hΨ (w : ℝ →ᵇ ℝ) (x : ℝ) : Ψ w x = green1 k (G w) x := rfl
  let q : NNReal := ⟨(M-1)/M, div_nonneg (by linarith) hM0.le⟩
  have hq : ContractingWith q Ψ := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun w z => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      exact (div_lt_one hM0).mpr (by linarith)
    · rw [dist_eq_norm, dist_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
      change |green1 k (G w) x - green1 k (G z) x| ≤ (M-1)/M * ‖w - z‖
      rw [← green_sub hk (hG w) (bG w) (hG z) (bG z)]
      have hb : ∀ y, |G w y - G z y| ≤ (M-1) * ‖w - z‖ := fun y => by
        rw [show G w y - G z y = (M - U y) * (w - z) y by
          simp only [G, BoundedContinuousFunction.sub_apply]; ring, abs_mul]
        exact mul_le_mul (hc y) ((w-z).norm_coe_le_norm y) (abs_nonneg _) (by linarith)
      refine (green_bound hk ((hG w).sub (hG z)) hb x).trans_eq ?_
      rw [hk2]; ring
  let w := ContractingWith.fixedPoint Ψ hq
  have hw : Ψ w = w := hq.fixedPoint_isFixedPt
  have hwx (x : ℝ) : green1 k (G w) x = w x := by rw [← hΨ, hw]
  let s : ℝ →ᵇ ℝ := w.compContinuous ⟨fun x => x + T, by fun_prop⟩
  have hs : Ψ s = s := by
    ext x
    rw [hΨ]
    have e : G s = fun y => G w (y + T) := by
      funext y
      change h y + (M - U y) * w (y+T) = h (y+T) + (M - U (y+T)) * w (y+T)
      rw [ph, pU]
    rw [e, green_shift, hwx]
    rfl
  have hsw : s = w := hq.fixedPoint_unique hs
  refine ⟨w, green2 k (G w), fun x => ?_, fun t => ?_, fun t => ?_⟩
  · exact congrArg (fun f : ℝ →ᵇ ℝ => f x) hsw
  · have e := green_first hk (hG w) (bG w) t
    rwa [show green1 k (G w) = w from funext hwx] at e
  · have e := green_second hk (hG w) (bG w) t
    refine e.congr_deriv ?_
    rw [hwx, hk2]
    unfold G
    ring

end Ordered.Charts.RingHeat
end
