-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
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

/-!
# Backward inequality and differentiated collar pressure

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

/-!
The independent variable t in this file is 1 + the scale in the paper.
The exponents below absorb a log at cost t^(1/8). For the backward
inequality it suffices to use the larger of the two integrable kernels.
The integrating factor avoids any uniform bound on the terminal gradient.
-/

def decay (t : ℝ) := t ^ (-1/8 : ℝ)
def source (t : ℝ) := t ^ (-9/8 : ℝ)
def errorConst (c : ℝ) := 8 * c * Real.exp (8 * c)

theorem decay_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt decay ((-1/8) * source t) t := by
  unfold decay source
  convert Real.hasDerivAt_rpow_const (p := -1/8) (Or.inl ht.ne') using 1
  norm_num

theorem decay_limit : Tendsto decay atTop (𝓝 0) := by
  unfold decay
  simpa [neg_div] using tendsto_rpow_neg_atTop (y := 1/8) (by norm_num)

theorem source_int : IntegrableOn source (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num : (-9/8 : ℝ) < -1) one_pos

theorem source_total : (∫ t in Ioi (1 : ℝ), source t) = 8 := by
  unfold source
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-9/8 : ℝ) < -1) one_pos]
  norm_num

theorem decay_le {t : ℝ} (ht : 1 ≤ t) : decay t ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)

/-- Backward estimate. The function g can be the sum of the norms of
the terms under the conditional expectation in (cr:back), continued
constantly to the left of 1. Integrability here is only at fixed graph. -/
theorem backward {c : ℝ} (hc : 0 ≤ c) {g y : ℝ → ℝ}
    (hcont : Continuous g) (hint : IntegrableOn g (Ioi 1))
    (hback : ∀ t, 1 ≤ t → y t ≤ ∫ s in Ioi t, g s)
    (henv : ∀ t, 1 ≤ t → g t ≤ c * source t * (1 + y t))
    {t : ℝ} (ht : 1 ≤ t) : y t ≤ errorConst c * decay t := by
  let u (x : ℝ) := (1 + ∫ s in Ioi (1 : ℝ), g s) - ∫ s in (1 : ℝ)..x, g s
  let w (x : ℝ) := Real.exp (-(8 * c) * decay x)
  have hu (x : ℝ) (hx : 1 ≤ x) : u x = 1 + ∫ s in Ioi x, g s := by
    have he := intervalIntegral.integral_interval_add_Ioi hint
      (hint.mono_set (Ioi_subset_Ioi hx))
    unfold u
    linarith
  have deriv (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (fun z => u z * w z)
      ((-g x) * w x + u x * (w x * (c * source x))) x := by
    have hd : HasDerivAt u (-g x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 1 x)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_sub _
    have hw : HasDerivAt w (w x * (c * source x)) x := by
      convert ((decay_deriv (zero_lt_one.trans_le hx)).const_mul (-(8*c))).exp using 1
      unfold w
      ring
    exact hd.mul hw
  have hm : MonotoneOn (fun z => u z * w z) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun x hx => (deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (deriv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    have hp : 0 ≤ c * source x := mul_nonneg hc
      (Real.rpow_nonneg (zero_le_one.trans hx') _)
    have hb : 1 + y x ≤ u x := by rw [hu x hx']; exact add_le_add_right (hback x hx') _
    have hg := (henv x hx').trans (mul_le_mul_of_nonneg_left hb hp)
    linarith [mul_le_mul_of_nonneg_right hg (show 0 ≤ w x from (Real.exp_pos _).le)]
  have hw : Tendsto w atTop (𝓝 1) := by
    simpa [w,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      (decay_limit.const_mul (-(8*c)))
  have hul : Tendsto u atTop (𝓝 1) := by
    have hz : Tendsto (fun x : ℝ => ∫ s in Ioi x, g s) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    rw [← add_zero (1 : ℝ)]
    exact (hz.const_add 1).congr' ((eventually_ge_atTop 1).mono fun x hx => (hu x hx).symm)
  have he : u t * w t ≤ 1 := by
    simpa using ge_of_tendsto (hul.mul hw)
      ((eventually_ge_atTop t).mono fun x hx => hm ht (ht.trans hx) hx)
  have hpos : 0 ≤ decay t := Real.rpow_nonneg (zero_le_one.trans ht) _
  have h1 : 1 + y t ≤ u t := by rw [hu t ht]; exact add_le_add_right (hback t ht) _
  let a := 8 * c * decay t
  have h2 : u t ≤ Real.exp a := by
    rw [show w t = (Real.exp a)⁻¹ by unfold w a; rw [neg_mul, Real.exp_neg], ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos a), one_mul] at he
    exact he
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show a ≤ 8 * c from mul_le_of_le_one_right (by positivity) (decay_le ht)))
    (show 0 ≤ a by unfold a; positivity)
  rw [show errorConst c * decay t = a * Real.exp (8*c) by unfold errorConst a; ring]
  linarith

theorem unit_slope {f : ℝ → ℝ} {B : ℝ} (h : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt f d t ∧ |d| ≤ B) :
    |f 1 - f 0| ≤ B := by
  have hv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (deriv f t) t :=
    (hd t ht).choose_spec.1.differentiableAt.hasDerivAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) zero_lt_one h hv
  obtain ⟨d, hd', hb⟩ := hd t ht
  simpa [hd'.deriv] using show |(f 1 - f 0) / (1 - 0)| ≤ B by rwa [← he, hd'.deriv]

/-- Bookkeeping for products of weighted norm bounds. -/
structure Rate (t x A p : ℝ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ A * t ^ p

namespace Rate

variable {t x y A B p q : ℝ}

theorem weaken (h : Rate t x A p) (ht : 1 ≤ t) (hpq : p ≤ q) : Rate t x A q := by
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) p
  have ha := nonneg_of_mul_nonneg_left (h.nonneg.trans h.bound) hp
  exact ⟨h.nonneg, h.bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    ht hpq) ha)⟩

theorem mul (hx : Rate t x A p) (hy : Rate t y B q) (ht : 1 ≤ t) :
    Rate t (x*y) (A*B) (p+q) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg, ?_⟩
  rw [Real.rpow_add (zero_lt_one.trans_le ht), mul_mul_mul_comm]
  exact mul_le_mul hx.bound hy.bound hy.nonneg (hx.nonneg.trans hx.bound)

theorem add (hx : Rate t x A p) (hy : Rate t y B p) : Rate t (x+y) (A+B) p := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg, ?_⟩
  rw [add_mul]
  exact add_le_add hx.bound hy.bound

theorem mono (hx : Rate t x A p) (hy : 0 ≤ y) (hle : y ≤ x) :
    Rate t y A p := ⟨hy, hle.trans hx.bound⟩

end Rate

open scoped InnerProductSpace

/-- Elements of E model fields with the normalized weighted probability
L² norm. Dotted gradients are divided by w. H acts on undotted fields.
J t u is the expected differentiated mixed term divided by M along the
segment from Y to X. Only this one-variable derivative is required. -/
structure ScalePath (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) where
  X : ℝ → E
  Y : ℝ → E
  p : ℝ → E
  r : ℝ → E
  e : ℝ → E
  dp : ℝ → E
  dr : ℝ → E
  H : ℝ → E →L[ℝ] E
  J : ℝ → ℝ → ℝ
  residual : ℝ → ℝ
  nonneg : 0 ≤ c
  row : ∀ t, 1 ≤ t → ‖H t‖ ≤ c * t ^ (-2 : ℝ)
  first : ∀ t, 1 ≤ t → ‖p t‖ ≤ c * t ^ (3/4 : ℝ)
  firstDot : ∀ t, 1 ≤ t → ‖dp t‖ ≤ c * t ^ (3/4 : ℝ)
  second : ∀ t, 1 ≤ t → ‖r t‖ ≤ c * t ^ (3/8 : ℝ)
  secondDot : ∀ t, 1 ≤ t → ‖dr t‖ ≤ c * t ^ (3/8 : ℝ)
  continuous : Continuous residual
  integrable : IntegrableOn residual (Ioi 1)
  conditional : ∀ t, 1 ≤ t → ‖e t‖ ≤ ∫ s in Ioi t, residual s
  hessians : ∀ t, 1 ≤ t → residual t ≤
    c * source t + c * t ^ (-11/8 : ℝ) * ‖e t‖
  sameNoise : ∀ t, 1 ≤ t → ‖X t - Y t‖ ≤
    ∫ s in Ioc 1 t, ‖H s (p s + r s + e s)‖
  mixed : ∀ t, 1 ≤ t → J t 1 = ⟪dp t, H t (r t)⟫_ℝ + ⟪dr t, H t (p t)⟫_ℝ
  segment : ∀ t, 1 ≤ t → ContinuousOn (J t) (Icc 0 1)
  gradient : ∀ t, 1 ≤ t → ∀ u ∈ Ioo (0 : ℝ) 1, ∃ d,
    HasDerivAt (J t) d u ∧ |d| ≤ c * source t * ‖X t - Y t‖

def flowConst (c : ℝ) := c * (c + c + errorConst c)
def driftConst (c : ℝ) := c * (8 * flowConst c) + c * (c*c) + (c+c) * (c * errorConst c)

namespace ScalePath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c t : ℝ} (P : ScalePath E c)

theorem remainder (ht : 1 ≤ t) : Rate t ‖P.e t‖ (errorConst c) (-1/8) := by
  refine ⟨norm_nonneg _, backward P.nonneg P.continuous P.integrable P.conditional ?_ ht⟩
  intro s hs
  apply (P.hessians s hs).trans
  rw [mul_add, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (-11/8 : ℝ) ≤ -9/8))
      P.nonneg) (norm_nonneg _)) _

theorem apply_H {x : E} {A p : ℝ} (ht : 1 ≤ t) (hx : Rate t ‖x‖ A p) :
    Rate t ‖P.H t x‖ (c*A) (-2+p) :=
  ((Rate.mul ⟨norm_nonneg _, P.row t ht⟩ hx ht).mono (norm_nonneg _) ((P.H t).le_opNorm x))

theorem flow (ht : 1 ≤ t) :
    Rate t ‖P.H t (P.p t + P.r t + P.e t)‖ (flowConst c) (-5/4) := by
  have hp : Rate t ‖P.p t‖ c (3/4) := ⟨norm_nonneg _, P.first t ht⟩
  have hr : Rate t ‖P.r t‖ c (3/8) := ⟨norm_nonneg _, P.second t ht⟩
  have hs := (hp.add (hr.weaken ht (by norm_num))).mono (norm_nonneg _) (norm_add_le _ _)
  have hg := (hs.add ((P.remainder ht).weaken ht (by norm_num))).mono
    (norm_nonneg _) (norm_add_le _ _)
  convert P.apply_H ht hg using 1 <;> norm_num [flowConst]

theorem coupled (ht : 1 ≤ t) : ‖P.X t - P.Y t‖ ≤ 8 * flowConst c := by
  have hc := P.nonneg
  have hf : 0 ≤ flowConst c := by unfold flowConst errorConst; positivity
  have hi : IntegrableOn (fun s => flowConst c * source s) (Ioi 1) :=
    source_int.const_mul (flowConst c)
  refine (P.sameNoise t ht).trans ?_
  have he : (∫ s in Ioi (1 : ℝ), flowConst c * source s) = 8 * flowConst c := by
    rw [integral_const_mul, source_total, mul_comm]
  rw [← he]
  refine (Real.le_norm_self _).trans
    ((norm_integral_le_of_norm_le (hi.mono_set Ioc_subset_Ioi_self) ?_).trans
      (setIntegral_mono_set hi ?_ Ioc_subset_Ioi_self.eventuallySubset))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_norm]
    exact ((P.flow hs.1.le).weaken hs.1.le (by norm_num : (-5/4 : ℝ) ≤ -9/8)).bound
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg hf (Real.rpow_nonneg (zero_le_one.trans hs.le) _)

end ScalePath

namespace ScalePath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c t : ℝ} (P : ScalePath E c)

/-- The Itô drift of the dotted first two polynomials, per unit M. -/
def drift (t : ℝ) :=
  ⟪P.dp t, P.H t (P.p t)⟫_ℝ -
    ⟪P.dp t + P.dr t, P.H t (P.p t + P.r t + P.e t)⟫_ℝ

theorem drift_eq (ht : 1 ≤ t) :
    P.drift t + P.J t 0 = (P.J t 0 - P.J t 1) -
      ⟪P.dr t, P.H t (P.r t)⟫_ℝ -
      ⟪P.dp t + P.dr t, P.H t (P.e t)⟫_ℝ := by
  rw [P.mixed t ht, drift]
  simp only [map_add, inner_add_left, inner_add_right]
  ring

theorem segment_cost (ht : 1 ≤ t) :
    Rate t |P.J t 0 - P.J t 1| (c * (8 * flowConst c)) (-9/8) := by
  refine ⟨abs_nonneg _, ?_⟩
  rw [abs_sub_comm, mul_right_comm c]
  refine unit_slope (P.segment t ht) (fun u hu => ?_)
  obtain ⟨d,hd,hle⟩ := P.gradient t ht u hu
  exact ⟨d,hd,hle.trans (mul_le_mul_of_nonneg_left (P.coupled ht)
    (mul_nonneg P.nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _)))⟩

theorem drift_bound (ht : 1 ≤ t) :
    |P.drift t + P.J t 0| ≤ driftConst c * source t := by
  have hp : Rate t ‖P.dp t‖ c (3/4) := ⟨norm_nonneg _, P.firstDot t ht⟩
  have hr : Rate t ‖P.dr t‖ c (3/8) := ⟨norm_nonneg _, P.secondDot t ht⟩
  have hr' : Rate t ‖P.r t‖ c (3/8) := ⟨norm_nonneg _, P.second t ht⟩
  have hs := (hp.add (hr.weaken ht (by norm_num))).mono (norm_nonneg _) (norm_add_le _ _)
  have hrr := (hr.mul (P.apply_H ht hr') ht).weaken ht
    (by norm_num : (3/8 : ℝ) + (-2 + 3/8) ≤ -9/8)
  have hse := (hs.mul (P.apply_H ht (P.remainder ht)) ht).weaken ht
    (by norm_num : (3/4 : ℝ) + (-2 + -1/8) ≤ -9/8)
  rw [P.drift_eq ht]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_real_inner_le_norm _ _)).trans ?_)
  exact ((P.segment_cost ht).add (hrr.mono (abs_nonneg _) (abs_real_inner_le_norm _ _))
    |>.add hse).bound

theorem drift_integral (hint : IntegrableOn P.drift (Ioi 1))
    (hj : IntegrableOn (fun s => P.J s 0) (Ioi 1)) :
    |(∫ s in Ioi (1 : ℝ), P.drift s) + ∫ s in Ioi (1 : ℝ), P.J s 0| ≤
      driftConst c * 8 := by
  rw [← integral_add hint hj, ← Real.norm_eq_abs]
  have hi := source_int.const_mul (driftConst c)
  have h := norm_integral_le_of_norm_le (f := fun s => P.drift s + P.J s 0) hi
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs]; exact P.drift_bound ht.le)
  rwa [integral_const_mul, source_total] at h

/-- Fixed-graph identities still needed at one interpolation parameter.
F is the compact log integral, V the sum of the three vacuum coefficients.
low is the derivative of the first two, terminal the expected derivative
of U+W. The last field is the Gaussian backward heat equation for the
third coefficient, evaluated at zero. -/
structure Identities (F V : ℝ → ℝ) (M u : ℝ) : Prop where
  drift_int : IntegrableOn P.drift (Ioi 1)
  gaussian_int : IntegrableOn (fun s => P.J s 0) (Ioi 1)
  formulas : ∃ low terminal : ℝ, HasDerivAt F (-terminal) u ∧
    terminal = low + M * (∫ s in Ioi (1 : ℝ), P.drift s) ∧
    HasDerivAt V (low - M * ∫ s in Ioi (1 : ℝ), P.J s 0) u

theorem first_cost {F V : ℝ → ℝ} {M u : ℝ} (hM : 0 ≤ M) (h : P.Identities F V M u) :
    ∃ d, HasDerivAt (fun x => F x + V x) d u ∧ |d| ≤ M * (driftConst c * 8) := by
  obtain ⟨low,terminal,hF,he,hV⟩ := h.formulas
  refine ⟨_, hF.add hV, ?_⟩
  rw [he, show -(low + M * ∫ s in Ioi (1 : ℝ), P.drift s) +
      (low - M * ∫ s in Ioi (1 : ℝ), P.J s 0) =
      -(M * ((∫ s in Ioi (1 : ℝ), P.drift s) + ∫ s in Ioi (1 : ℝ), P.J s 0)) by ring,
    abs_neg, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (P.drift_integral h.drift_int h.gaussian_int) hM

end ScalePath

/-- Integrated (cr:first). The path representation may vary with u. -/
theorem first_integrated {F V : ℝ → ℝ} {M c : ℝ} (hM : 0 ≤ M)
    (hc : ContinuousOn (fun x => F x + V x) (Icc 0 1))
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ (E : Type) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace ℝ E) (P : ScalePath E c), P.Identities F V M u) :
    |(F 1 + V 1) - (F 0 + V 0)| ≤ M * (driftConst c * 8) := by
  apply unit_slope hc
  intro u hu
  obtain ⟨E, _, _, P, hP⟩ := h u hu
  exact P.first_cost hM hP

end Ordered.Collars
