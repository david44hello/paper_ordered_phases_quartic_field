-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.SimpleRing.Principal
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

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Section 9. Fixed rings, time lattice and free normalization

The time spacing is `e`, the number of time steps is `N`, and `w` is a
single positive spatial frequency. The time symbol includes the factor
`e²`. Factors which are constant per step will cancel between periods.
-/

def step (e w : ℝ) : ℝ := 2 * arsinh (e * w / 2)

def eta (e w : ℝ) : ℝ := step e w / e

def timeDet (N : ℕ) (e w : ℝ) : ℝ :=
  ∏ j ∈ range N, ((e * w) ^ 2 + 4 * sin (π * j / N) ^ 2)

def oscillator (P w : ℝ) : ℝ := (1 - exp (-(P * w)))⁻¹

theorem step_pos {e w : ℝ} (he : 0 < e) (hw : 0 < w) : 0 < step e w :=
  mul_pos two_pos (arsinh_pos_iff.mpr (by positivity))

theorem eta_pos {e w : ℝ} (he : 0 < e) (hw : 0 < w) : 0 < eta e w :=
  div_pos (step_pos he hw) he

theorem oscillator_pos {P w : ℝ} (hP : 0 < P) (hw : 0 < w) : 0 < oscillator P w :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by simpa using mul_pos hP hw)))

theorem step_cosh (e w : ℝ) : 2 * cosh (step e w) = 2 + (e * w) ^ 2 := by
  rw [step, cosh_two_mul, cosh_sq', sinh_arsinh]
  ring

theorem step_sinh (e w : ℝ) :
    2 * sinh (step e w) = e * (2 * w * √(1 + (e * w / 2) ^ 2)) := by
  rw [step, sinh_two_mul, sinh_arsinh, cosh_arsinh]
  ring

private theorem time_factor (e w t : ℝ) :
    (e * w) ^ 2 + 4 * sin t ^ 2 =
      Complex.normSq ((exp (step e w) : ℂ) -
        Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) / exp (step e w) := by
  rw [Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.conj_re,
    Complex.exp_ofReal_mul_I_re, cos_two_mul_eq_one_sub, eq_div_iff (exp_pos _).ne']
  have h := step_cosh e w
  rw [cosh_eq, exp_neg] at h
  field_simp at h
  linarith

open Polynomial in
private theorem root_product {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∏ j ∈ range N, ((x : ℂ) - Complex.exp (((2 * (π * j / N) : ℝ) : ℂ) * Complex.I)) =
      ((x ^ N - 1 : ℝ) : ℂ) := by
  have h := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp N hN.ne') hN (one_pow N)
  apply_fun Polynomial.eval (x : ℂ) at h
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at h
  rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, h]
  refine prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_natCast_mul]
  push_cast
  congr 2
  ring

/-- The finite cyclic determinant, with no assumption on the parity of the mesh. -/
theorem timeDet_eq {N : ℕ} (hN : 0 < N) (e w : ℝ) :
    timeDet N e w = (exp (N * step e w) - 1) ^ 2 / exp (N * step e w) := by
  unfold timeDet
  simp_rw [time_factor]
  rw [prod_div_distrib, ← map_prod, root_product hN, Complex.normSq_ofReal,
    prod_const, card_range, exp_natCast_mul, sq]

theorem timeDet_sinh {N : ℕ} (hN : 0 < N) (e w : ℝ) :
    timeDet N e w = 4 * sinh (N * step e w / 2) ^ 2 := by
  rw [timeDet_eq hN, sinh_eq, exp_neg]
  have h : exp (N * step e w) = exp (N * step e w / 2) ^ 2 := by
    rw [sq, ← exp_add, add_halves]
  rw [h]
  field_simp
  ring

theorem log_timeDet {N : ℕ} {e w : ℝ} (hN : 0 < N) (he : 0 < e) (hw : 0 < w) :
    -(log (timeDet N e w)) / 2 =
      log (oscillator (N * e) (eta e w)) - N * step e w / 2 := by
  have hs : 0 < N * step e w := mul_pos (by positivity) (step_pos he hw)
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have ht : (N : ℝ) * e * eta e w = N * step e w := by
    unfold eta
    field_simp
  rw [timeDet_eq hN, log_div (pow_ne_zero _ hp.ne') (exp_pos _).ne', log_pow,
    oscillator, ht, log_inv, exp_neg, show 1 - (exp (N * step e w))⁻¹ =
      (exp (N * step e w) - 1) / exp (N * step e w) by field_simp,
    log_div hp.ne' (exp_pos _).ne', log_exp]
  push_cast
  ring

/-- The scalar free log ratio in log-coth form. -/
theorem timeDet_ratio {N : ℕ} {e w : ℝ} (hN : 0 < N) (he : 0 < e) (hw : 0 < w) :
    2 * (-log (timeDet N e w) / 2) - (-log (timeDet (2*N) e w) / 2) =
      log ((1 + exp (-(N * e * eta e w))) / (1 - exp (-(N * e * eta e w)))) := by
  rw [log_timeDet hN he hw, log_timeDet (by positivity) he hw]
  push_cast
  set q := exp (-(N * e * eta e w))
  have hq : 0 < q := exp_pos _
  have ho : 0 < 1 - q := sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (by positivity) (eta_pos he hw))))
  have hq2 : exp (-(2 * N * e * eta e w)) = q ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  unfold oscillator
  rw [hq2, show 1 - q ^ 2 = (1 + q) * (1 - q) by ring,
    log_inv, log_inv, log_mul (by positivity) ho.ne', log_div (by positivity) ho.ne']
  ring

theorem eta_le {e w : ℝ} (he : 0 < e) (hw : 0 ≤ w) : eta e w ≤ w := by
  have h := self_le_sinh_iff.mpr (arsinh_nonneg_iff.mpr
    (show 0 ≤ e * w / 2 by positivity))
  rw [sinh_arsinh] at h
  rw [eta, step, div_le_iff₀ he]
  linarith

theorem eta_lower {e w : ℝ} (he : 0 < e) (hw : 0 ≤ w) :
    w / (1 + e * w / 2) ≤ eta e w := by
  have hl : 1 + e * w / 2 ≤ e * w / 2 + √(1 + (e * w / 2) ^ 2) := by
    have : 1 ≤ √(1 + (e * w / 2) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (e * w / 2)]
    linarith
  rw [eta, step, arsinh]
  have h := (one_sub_inv_le_log_of_pos (show 0 < 1 + e * w / 2 by positivity)).trans
    (log_le_log (by positivity) hl)
  rw [le_div_iff₀ he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith

/-- Both the spacing and frequency may vary along the limit. -/
theorem tendsto_eta {e w : ℕ → ℝ} {v : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 v)) (he' : ∀ n, 0 < e n) (hw' : ∀ n, 0 ≤ w n) :
    Tendsto (fun n => eta (e n) (w n)) atTop (𝓝 v) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ hw
    (fun n => eta_lower (he' n) (hw' n)) (fun n => eta_le (he' n) (hw' n))
  simpa using! hw.div ((tendsto_const_nhds (x := (1:ℝ))).add
    ((he.mul hw).div_const 2)) (by norm_num)

/-! ## The basic longitude set and the time dispersion on a refining grid -/

/-- Representatives with the positive Nyquist mode when `m` is even. -/
def basic (m : ℕ) : Finset ℤ := Ioc (-(((m : ℤ) + 1) / 2)) ((m : ℤ) / 2)

theorem card_basic (m : ℕ) : #(basic m) = m := by
  rw [basic, Int.card_Ioc]
  omega

theorem mem_basic {k : ℤ} {m : ℕ} :
    k ∈ basic m ↔ -(m : ℤ) < 2 * k ∧ 2 * k ≤ (m : ℤ) := by
  rw [basic, mem_Ioc]
  omega

theorem eventually_basic {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (k : ℤ) :
    ∀ᶠ i in atTop, k ∈ basic (m i) := by
  filter_upwards [hm.eventually (eventually_ge_atTop (2 * k.natAbs + 1))] with i hi
  rw [mem_basic]
  omega

/-- Effective absolute wave number for the longitude difference operator. -/
def wave (m : ℕ) (k : ℤ) : ℝ := |(k : ℝ)| * sinc (π * |(k : ℝ)| / m)

theorem wave_sq {m : ℕ} (hm : 0 < m) (k : ℤ) :
    wave m k ^ 2 = 4 / (2 * π / m) ^ 2 * sin (k * (2 * π / m) / 2) ^ 2 := by
  by_cases hk : k = 0
  · simp [hk, wave]
  have h : 0 < π * |(k : ℝ)| / m := by positivity
  rw [wave, sinc_of_ne_zero h.ne']
  have ht : k * (2 * π / m) / 2 = π * (k : ℝ) / m := by ring
  rw [ht]
  have hs : sin (π * |(k : ℝ)| / m) ^ 2 = sin (π * (k : ℝ) / m) ^ 2 := by
    rcases le_total 0 (k : ℝ) with hp | hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp, mul_neg, neg_div, sin_neg, neg_sq]
  rw [mul_pow, div_pow, hs]
  field_simp
  ring

theorem wave_bounds {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ∈ basic m) :
    2 / π * |(k : ℝ)| ≤ wave m k ∧ wave m k ≤ |(k : ℝ)| := by
  rw [wave]
  constructor
  · rw [mul_comm (2 / π)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases h : k = 0
    · simpa [h] using (div_le_one pi_pos).mpr Real.two_le_pi
    have ht : 0 < π * |(k : ℝ)| / m := by positivity
    have hk' : 2 * |(k : ℝ)| ≤ m := by
      rw [mem_basic] at hk
      have h' : (2 : ℤ) * |k| ≤ m := by
        rw [abs_eq_max_neg]
        omega
      exact_mod_cast h'
    rw [sinc_of_ne_zero ht.ne', le_div_iff₀ ht]
    apply Real.mul_le_sin ht.le
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hk' pi_pos.le]
  · exact mul_le_of_le_one_right (abs_nonneg _) (sinc_le_one _)

theorem tendsto_wave {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (k : ℤ) :
    Tendsto (fun i => wave (m i) k) atTop (𝓝 |(k : ℝ)|) := by
  have h := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
    (a := π * |(k : ℝ)|)
  simpa [wave, Function.comp_def] using!
    (continuous_sinc.continuousAt.tendsto.comp h).const_mul |(k : ℝ)|

/-- The proof also works without the even-step restriction. -/
structure Grid (b R : ℝ) where
  m : ℕ
  N : ℕ
  e : ℝ
  hm : 0 < m
  hN : 0 < N
  he : 0 < e
  period : N * e = b
  aspect : e ≤ R * (2 * π / m)

/-- Input on the fixed meridian operator, parameterized by the absolute
wave number `q`. The same band is used for the mesh and the continuum.
Only continuity and two linear envelopes enter the limit argument. -/
structure Band where
  freq : ℝ → ℝ
  cont : Continuous freq
  a : ℝ
  A : ℝ
  ha : 0 < a
  hA : 0 < A
  lower : ∀ q, 0 ≤ q → a * (1 + q) ≤ freq q
  upper : ∀ q, 0 ≤ q → freq q ≤ A * (1 + q)

variable {b R : ℝ}

theorem Grid.b_pos (g : Grid b R) : 0 < b :=
  g.period ▸ mul_pos (Nat.cast_pos.mpr g.hN) g.he

theorem Grid.R_pos (g : Grid b R) : 0 < R :=
  pos_of_mul_pos_left (g.he.trans_le g.aspect) (by positivity)

theorem Grid.tendsto_e {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop) :
    Tendsto (fun i => (g i).e) atTop (𝓝 0) := by
  have h : Tendsto (fun i => 2 * π / ((g i).m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => (g i).he.le) (fun i => (g i).aspect)
  simpa using! h.const_mul R

def Band.rate (f : Band) (g : Grid b R) (k : ℤ) := eta g.e (f.freq (wave g.m k))

def Band.slope (f : Band) (R : ℝ) := f.a * (2 / π) / (1 + f.A * R * (2 * π))

theorem Band.slope_pos (f : Band) (hR : 0 < R) : 0 < f.slope R := by
  have := f.ha
  have := f.hA
  unfold slope
  positivity

theorem Band.freq_pos (f : Band) {q : ℝ} (hq : 0 ≤ q) : 0 < f.freq q :=
  (mul_pos f.ha (by positivity)).trans_le (f.lower q hq)

theorem wave_nonneg {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ∈ basic m) : 0 ≤ wave m k :=
  (show 0 ≤ 2 / π * |(k : ℝ)| by positivity).trans (wave_bounds hm hk).1

theorem Band.rate_lower (f : Band) (g : Grid b R) {k : ℤ} (hk : k ∈ basic g.m) :
    f.slope R * (1 + |(k : ℝ)|) ≤ f.rate g k := by
  have he := g.he
  have hR := g.R_pos
  have hA := f.hA
  have ha := f.ha
  have hq := wave_nonneg g.hm hk
  have hw := f.freq_pos hq
  obtain ⟨h₁,h₂⟩ := wave_bounds g.hm hk
  have hm : 1 ≤ (g.m : ℝ) := by exact_mod_cast g.hm
  have hk' : |(k : ℝ)| ≤ g.m := by
    rw [mem_basic] at hk
    have : |k| ≤ (g.m : ℤ) := by rw [abs_le]; omega
    exact_mod_cast this
  have hsmall : g.e * g.m ≤ R * (2 * π) := by
    rw [← le_div_iff₀ (by linarith : (0:ℝ) < g.m), mul_div_assoc]
    exact g.aspect
  have hub : g.e * f.freq (wave g.m k) / 2 ≤ f.A * R * (2 * π) := by
    have h₃ : f.freq (wave g.m k) ≤ f.A * (2 * g.m) :=
      (f.upper _ hq).trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)
    linarith [mul_le_mul_of_nonneg_left h₃ he.le, mul_le_mul_of_nonneg_left hsmall hA.le]
  refine le_trans ?_ (eta_lower he hw.le)
  rw [slope, div_mul_eq_mul_div]
  refine div_le_div₀ hw.le ?_ (by positivity) (by linarith)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) (f.lower _ hq)
  linarith [(div_le_one pi_pos).mpr Real.two_le_pi]

theorem Band.tendsto_rate (f : Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℤ) :
    Tendsto (fun i => f.rate (g i) k) atTop (𝓝 (f.freq |(k : ℝ)|)) := by
  have hw := f.cont.continuousAt.tendsto.comp (tendsto_wave hm k)
  have hpos := hw.eventually (lt_mem_nhds (f.freq_pos (abs_nonneg _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ?_ hw (hpos.mono fun i hi => eta_lower (g i).he (le_of_lt hi))
    (hpos.mono fun i hi => eta_le (g i).he (le_of_lt hi))
  simpa [Function.comp_def] using! hw.div ((tendsto_const_nhds (x := (1:ℝ))).add
    (((Grid.tendsto_e hm).mul hw).div_const 2)) (by norm_num)

/-! ## Summability and convergence to the full free product -/

def geom (d : ℝ) (k : ℤ) : ℝ := exp (-d) ^ k.natAbs / (1 - exp (-d))

theorem summable_geom {d : ℝ} (hd : 0 < d) : Summable (geom d) := by
  have h := (summable_geometric_of_lt_one (exp_pos (-d)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hd))).div_const (1 - exp (-d))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [geom] using h

theorem geom_nonneg {d : ℝ} (hd : 0 < d) (k : ℤ) : 0 ≤ geom d k :=
  div_nonneg (by positivity) (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))

theorem occupation_bound {x d : ℝ} {k : ℤ} (hd : 0 < d)
    (hx : d * (1 + |(k : ℝ)|) ≤ x) :
    exp (-x) / (1 - exp (-x)) ≤ geom d k := by
  have hd' : d ≤ x := by nlinarith [mul_nonneg hd.le (abs_nonneg (k : ℝ))]
  have he : exp (-x) ≤ exp (-d) := exp_le_exp.mpr (by linarith)
  have h : 0 < 1 - exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold geom
  refine div_le_div₀ (by positivity) ?_ h (by linarith)
  have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [← exp_natCast_mul, exp_le_exp, habs]
  linarith

theorem log_oscillator_bound {P v c : ℝ} {k : ℤ} (hP : 0 < P) (hc : 0 < c)
    (hv : c * (1 + |(k : ℝ)|) ≤ v) :
    ‖log (oscillator P v)‖ ≤ geom (P * c) k := by
  have h : 0 < 1 - exp (-(P * v)) := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP ((by positivity : 0 < c * (1 + |(k:ℝ)|)).trans_le hv))))
  have ho : 1 ≤ oscillator P v := (one_le_inv₀ h).mpr (by linarith [exp_pos (-(P * v))])
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg ho)]
  refine (log_le_sub_one_of_pos (by linarith : 0 < oscillator P v)).trans ?_
  have ht : oscillator P v - 1 = exp (-(P * v)) / (1 - exp (-(P * v))) := by
    unfold oscillator
    field_simp
    ring
  rw [ht]
  exact occupation_bound (mul_pos hP hc) (by rw [mul_assoc]; gcongr)

theorem tendsto_log_oscillator {P v : ℝ} (hP : 0 < P) (hv : 0 < v) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i => log (oscillator P (u i))) atTop (𝓝 (log (oscillator P v))) := by
  have h : 0 < 1 - exp (-(P * v)) := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP hv)))
  exact (((tendsto_const_nhds.sub (hu.const_mul P).neg.rexp).inv₀ h.ne').log
    (oscillator_pos hP hv).ne')

/-- Pointwise convergence and a linear lower bound suffice for taking
the longitude limit of mode sums. This also applies to time images. -/
theorem tendsto_basic_sum {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {F : ℕ → ℤ → ℝ} {f a : ℤ → ℝ} (ha : Summable a)
    (hb : ∀ i k, k ∈ basic (m i) → ‖F i k‖ ≤ a k)
    (ht : ∀ k, Tendsto (fun i => F i k) atTop (𝓝 (f k))) :
    Tendsto (fun i => ∑ k ∈ basic (m i), F i k) atTop (𝓝 (∑' k, f k)) := by
  let T (i : ℕ) (k : ℤ) := if k ∈ basic (m i) then F i k else 0
  have heq (i : ℕ) : ∑ k ∈ basic (m i), F i k = ∑' k, T i k := by
    rw [tsum_eq_sum (s := basic (m i)) (fun k hk => ite_eq_right hk)]
    exact sum_congr rfl fun k hk => (ite_eq_left hk).symm
  simp_rw [heq]
  apply tendsto_tsum_of_dominated_convergence (f := T) ha
  · intro k
    exact (ht k).congr' ((eventually_basic hm k).mono fun i hi => (ite_eq_left hi).symm)
  · refine Eventually.of_forall fun i k => ?_
    by_cases hk : k ∈ basic (m i)
    · simpa [T, hk] using hb i k hk
    · simp only [T, hk, ↓reduceIte, norm_zero]
      obtain ⟨j,hj⟩ := (eventually_basic hm k).exists
      exact (norm_nonneg _).trans (hb j k hj)

variable {ι : Type*} [Fintype ι]

def freeProduct (F : ι → Band) (P : ℝ) : ℝ :=
  ∏' k : ℤ, ∏ j, oscillator P ((F j).freq |(k : ℝ)|)

def gridLog (F : ι → Band) (g : Grid b R) (P : ℝ) : ℝ :=
  ∑ k ∈ basic g.m, ∑ j, log (oscillator P ((F j).rate g k))

theorem Band.summable_log (f : Band) {P : ℝ} (hP : 0 < P) :
    Summable (fun k : ℤ => log (oscillator P (f.freq |(k : ℝ)|))) :=
  (summable_geom (mul_pos hP f.ha)).of_norm_bounded
    (fun _ => log_oscillator_bound hP f.ha (f.lower _ (abs_nonneg _)))

theorem freeProduct_eq (F : ι → Band) {P : ℝ} (hP : 0 < P) :
    freeProduct F P =
      exp (∑ j, ∑' k : ℤ, log (oscillator P ((F j).freq |(k : ℝ)|))) := by
  have hp (k : ℤ) (j : ι) := oscillator_pos hP ((F j).freq_pos (abs_nonneg (k : ℝ)))
  have hs : HasSum (fun k : ℤ => log (∏ j, oscillator P ((F j).freq |(k : ℝ)|)))
      (∑ j, ∑' k : ℤ, log (oscillator P ((F j).freq |(k : ℝ)|))) := by
    simp_rw [log_prod (fun j _ => (hp _ j).ne')]
    exact hasSum_sum fun j _ => ((F j).summable_log hP).hasSum
  exact (Real.hasProd_of_hasSum_log (fun k => prod_pos fun j _ => hp k j) hs).tprod_eq

theorem freeProduct_pos (F : ι → Band) {P : ℝ} (hP : 0 < P) : 0 < freeProduct F P := by
  rw [freeProduct_eq F hP]
  exact exp_pos _

theorem tendsto_gridLog (F : ι → Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun i => gridLog F (g i) P) atTop (𝓝 (log (freeProduct F P))) := by
  rw [freeProduct_eq F hP, log_exp]
  unfold gridLog
  simp_rw [sum_comm (s := basic _)]
  refine tendsto_finsetSum _ fun j _ => ?_
  have hc := (F j).slope_pos (g 0).R_pos
  exact tendsto_basic_sum hm (summable_geom (mul_pos hP hc))
    (fun i k hk => log_oscillator_bound hP hc ((F j).rate_lower _ hk))
    (fun k => tendsto_log_oscillator hP ((F j).freq_pos (abs_nonneg _))
      ((F j).tendsto_rate hm k))

/-- Product of inverse square roots of the finite determinants. -/
def freeGrid (F : ι → Band) (g : Grid b R) (N : ℕ) : ℝ :=
  ∏ k ∈ basic g.m, ∏ j, (√(timeDet N g.e ((F j).freq (wave g.m k))))⁻¹

theorem timeDet_pos {N : ℕ} {e w : ℝ} (hN : 0 < N) (he : 0 < e) (hw : 0 < w) :
    0 < timeDet N e w := by
  rw [timeDet_eq hN]
  have h := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos
    (Nat.cast_pos.mpr hN : (0:ℝ) < N) (step_pos he hw)))
  positivity

theorem freeGrid_pos (F : ι → Band) (g : Grid b R) {N : ℕ} (hN : 0 < N) :
    0 < freeGrid F g N :=
  prod_pos fun _ hk => prod_pos fun j _ => inv_pos.mpr (sqrt_pos.mpr
    (timeDet_pos hN g.he ((F j).freq_pos (wave_nonneg g.hm hk))))

def vacuum (F : ι → Band) (g : Grid b R) :=
  ∑ k ∈ basic g.m, ∑ j, step g.e ((F j).freq (wave g.m k)) / 2

theorem log_freeGrid (F : ι → Band) (g : Grid b R) {N : ℕ} (hN : 0 < N) :
    log (freeGrid F g N) = gridLog F g (N * g.e) - N * vacuum F g := by
  have hp (k : ℤ) (hk : k ∈ basic g.m) (j : ι) :=
    timeDet_pos hN g.he ((F j).freq_pos (wave_nonneg g.hm hk))
  unfold freeGrid gridLog vacuum
  rw [log_prod (fun k hk => (prod_pos fun j _ => inv_pos.mpr
    (sqrt_pos.mpr (hp k hk j))).ne'), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [log_prod (fun j _ => (inv_pos.mpr (sqrt_pos.mpr (hp k hk j))).ne'),
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [log_inv, log_sqrt (hp k hk j).le, ← neg_div, ← mul_div_assoc,
    log_timeDet hN g.he ((F j).freq_pos (wave_nonneg g.hm hk))]
  rfl

/-- All per-step factors, including the vacuum energy and the coordinate
normalization `a`, cancel exactly. -/
theorem free_ratio (F : ι → Band) (g : Grid b R) {a : ℝ} (ha : 0 < a) :
    2 * log (a ^ g.N * freeGrid F g g.N) - log (a ^ (2*g.N) * freeGrid F g (2*g.N)) =
      2 * gridLog F g b - gridLog F g (2*b) := by
  have hd : 0 < 2 * g.N := Nat.mul_pos (by decide) g.hN
  rw [log_mul (pow_pos ha _).ne' (freeGrid_pos F g g.hN).ne',
    log_mul (pow_pos ha _).ne' (freeGrid_pos F g hd).ne', log_pow, log_pow,
    log_freeGrid F g g.hN, log_freeGrid F g hd, g.period, Nat.cast_mul,
    Nat.cast_ofNat, mul_assoc 2 _ g.e, g.period]
  ring

theorem tendsto_free_ratio (F : ι → Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) :
    Tendsto (fun i => 2 * log (a i ^ (g i).N * freeGrid F (g i) (g i).N) -
      log (a i ^ (2*(g i).N) * freeGrid F (g i) (2*(g i).N))) atTop
      (𝓝 (2 * log (freeProduct F b) - log (freeProduct F (2*b)))) := by
  have hb := (g 0).b_pos
  exact ((tendsto_gridLog F hm hb).const_mul 2 |>.sub
    (tendsto_gridLog F hm (mul_pos two_pos hb))).congr'
    (Eventually.of_forall fun i => (free_ratio F (g i) (ha i)).symm)

end Ordered.Longitude
