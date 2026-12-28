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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section
namespace Ordered.Thermal

open scoped BigOperators
open MeasureTheory

/-!
# Finite Weighted Graphs, Operator Norms, and Latitude Nash Heat Bounds

Foundational weighted $L^p$ algebra, dyadic generalized Young inequalities, Schur test,
graph Laplacian maximum principle and Dirichlet form identities, and the Section 6
latitude ring spatial weights and Nash-to-heat-kernel derivation.
-/

section WeightedAlgebra

variable {Ω : Type*} [Fintype Ω]

/-- Weighted sum (discrete integral) with site weights `ω`. -/
def wInt (ω : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, ω x * f x

/-- Weighted inner product with site weights `ω`. -/
def wInner (ω : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  ∑ x, ω x * f x * g x

/-- Weighted $L^1$ norm. -/
def wL1 (ω : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, ω x * |f x|

/-- Weighted $L^2$ squared norm. -/
def wL2Sq (ω : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, ω x * (f x) ^ 2

/-- Weighted $L^2$ norm. -/
def wL2 (ω : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (wL2Sq ω f)

/-- Integral operator action with respect to weights `ω`. -/
def kAct (ω : Ω → ℝ) (K : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ y, ω y * K x y * f y

/-- Composition of two kernels with respect to weights `ω`. -/
def kComp (ω : Ω → ℝ) (K₁ K₂ : Ω → Ω → ℝ) (x z : Ω) : ℝ :=
  ∑ y, ω y * K₁ x y * K₂ y z

lemma wL2Sq_nonneg {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) (f : Ω → ℝ) :
    0 ≤ wL2Sq ω f := by
  unfold wL2Sq
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (sq_nonneg (f x))

lemma wL2_nonneg (ω : Ω → ℝ) (f : Ω → ℝ) : 0 ≤ wL2 ω f :=
  Real.sqrt_nonneg _

lemma sq_wL2 {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) (f : Ω → ℝ) :
    (wL2 ω f) ^ 2 = wL2Sq ω f :=
  Real.sq_sqrt (wL2Sq_nonneg hω f)

lemma wInner_self_eq_wL2Sq (ω : Ω → ℝ) (f : Ω → ℝ) :
    wInner ω f f = wL2Sq ω f := by
  unfold wInner wL2Sq
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma wL1_nonneg {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) (f : Ω → ℝ) :
    0 ≤ wL1 ω f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (abs_nonneg (f x))

/-- Weighted Cauchy-Schwarz inequality in squared form. -/
theorem wInner_sq_le {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) (f g : Ω → ℝ) :
    (wInner ω f g) ^ 2 ≤ wL2Sq ω f * wL2Sq ω g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (ω x) * f x) (fun x => Real.sqrt (ω x) * g x)
  have h1 : (∑ x, (Real.sqrt (ω x) * f x) * (Real.sqrt (ω x) * g x)) = wInner ω f g := by
    unfold wInner
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs : Real.sqrt (ω x) * Real.sqrt (ω x) = ω x := Real.mul_self_sqrt (hω x)
    calc (Real.sqrt (ω x) * f x) * (Real.sqrt (ω x) * g x)
        = (Real.sqrt (ω x) * Real.sqrt (ω x)) * f x * g x := by ring
      _ = ω x * f x * g x := by rw [hs]
  have h2 : (∑ x, (Real.sqrt (ω x) * f x) ^ 2) = wL2Sq ω f := by
    unfold wL2Sq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hω x)]
  have h3 : (∑ x, (Real.sqrt (ω x) * g x) ^ 2) = wL2Sq ω g := by
    unfold wL2Sq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (hω x)]
  rw [h1, h2, h3] at hcs
  exact hcs

/-- Weighted Cauchy-Schwarz inequality. -/
theorem abs_wInner_le {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) (f g : Ω → ℝ) :
    |wInner ω f g| ≤ wL2 ω f * wL2 ω g := by
  rw [← Real.sqrt_sq_eq_abs, wL2, wL2, ← Real.sqrt_mul (wL2Sq_nonneg hω f)]
  exact Real.sqrt_le_sqrt (wInner_sq_le hω f g)

/-- Triangle inequality for the weighted $L^2$ norm. -/
theorem wL2_add_le {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) (f g : Ω → ℝ) :
    wL2 ω (fun x => f x + g x) ≤ wL2 ω f + wL2 ω g := by
  have h0 : 0 ≤ wL2 ω f + wL2 ω g := add_nonneg (wL2_nonneg ω f) (wL2_nonneg ω g)
  rw [← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have hexp : wL2Sq ω (fun x => f x + g x) =
      wL2Sq ω f + 2 * wInner ω f g + wL2Sq ω g := by
    unfold wL2Sq wInner
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hcs : wInner ω f g ≤ wL2 ω f * wL2 ω g :=
    (le_abs_self _).trans (abs_wInner_le hω f g)
  calc wL2Sq ω (fun x => f x + g x)
      = wL2Sq ω f + 2 * wInner ω f g + wL2Sq ω g := hexp
    _ ≤ (wL2 ω f) ^ 2 + 2 * (wL2 ω f * wL2 ω g) + (wL2 ω g) ^ 2 := by
        rw [sq_wL2 hω f, sq_wL2 hω g]
        linarith
    _ = (wL2 ω f + wL2 ω g) ^ 2 := by ring

theorem wL2_mono {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x) {f g : Ω → ℝ}
    (h : ∀ x, |f x| ≤ g x) :
    wL2 ω f ≤ wL2 ω g := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hω x)
  have hx := h x
  calc (f x) ^ 2 = |f x| ^ 2 := (sq_abs (f x)).symm
    _ ≤ (g x) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (f x)]) hx

/-! ### Helper `rpow` splitting on `[0, ∞)` and dyadic Hölder / Young bounds -/

lemma rpow_split {a : ℝ} (ha : 0 ≤ a) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    a ^ (p + q) = a ^ p * a ^ q := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [Real.zero_rpow (by positivity), Real.zero_rpow hp.ne', zero_mul]
  · exact Real.rpow_add ha' p q

lemma rpow_sq_nonneg {a : ℝ} (ha : 0 ≤ a) (p : ℝ) :
    (a ^ p) ^ 2 = a ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  ring_nf

/-- Weighted $(4/3, 4)$ Hölder inequality in 4th-power form, proved by two Cauchy-Schwarzes. -/
theorem wHolder_43_4 {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {a b : Ω → ℝ} (ha : ∀ x, 0 ≤ a x) :
    (∑ x, ω x * a x * b x) ^ 4 ≤
      (∑ x, ω x * (a x) ^ ((4 : ℝ) / 3)) ^ 3 * (∑ x, ω x * (b x) ^ 4) := by
  have hsplit : ∀ x, ω x * a x * b x =
      ω x * (a x) ^ ((2 : ℝ) / 3) * ((a x) ^ ((1 : ℝ) / 3) * b x) := by
    intro x
    have hax : a x = (a x) ^ ((2 : ℝ) / 3) * (a x) ^ ((1 : ℝ) / 3) := by
      have := rpow_split (ha x) (p := (2 : ℝ) / 3) (q := (1 : ℝ) / 3)
        (by norm_num) (by norm_num)
      norm_num at this
      exact this
    calc ω x * a x * b x
        = ω x * ((a x) ^ ((2 : ℝ) / 3) * (a x) ^ ((1 : ℝ) / 3)) * b x := by rw [← hax]
      _ = ω x * (a x) ^ ((2 : ℝ) / 3) * ((a x) ^ ((1 : ℝ) / 3) * b x) := by ring
  have hcs1 := wInner_sq_le hω (fun x => (a x) ^ ((2 : ℝ) / 3))
    (fun x => (a x) ^ ((1 : ℝ) / 3) * b x)
  have hl1 : wInner ω (fun x => (a x) ^ ((2 : ℝ) / 3))
      (fun x => (a x) ^ ((1 : ℝ) / 3) * b x) = ∑ x, ω x * a x * b x := by
    unfold wInner
    exact Finset.sum_congr rfl fun x _ => (hsplit x).symm
  have hr1 : wL2Sq ω (fun x => (a x) ^ ((2 : ℝ) / 3)) =
      ∑ x, ω x * (a x) ^ ((4 : ℝ) / 3) := by
    unfold wL2Sq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rpow_sq_nonneg (ha x)]; norm_num
  have hr2 : wL2Sq ω (fun x => (a x) ^ ((1 : ℝ) / 3) * b x) =
      ∑ x, ω x * (a x) ^ ((2 : ℝ) / 3) * (b x) ^ 2 := by
    unfold wL2Sq
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, rpow_sq_nonneg (ha x)]
    norm_num; ring
  rw [hl1, hr1, hr2] at hcs1
  have hcs2 := wInner_sq_le hω (fun x => (a x) ^ ((2 : ℝ) / 3)) (fun x => (b x) ^ 2)
  have hr3 : wL2Sq ω (fun x => (b x) ^ 2) = ∑ x, ω x * (b x) ^ 4 := by
    unfold wL2Sq
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hr1, hr3] at hcs2
  unfold wInner at hcs2
  have hA0 : 0 ≤ ∑ x, ω x * (a x) ^ ((4 : ℝ) / 3) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (Real.rpow_nonneg (ha x) _)
  have hM0 : 0 ≤ ∑ x, ω x * (a x) ^ ((2 : ℝ) / 3) * (b x) ^ 2 :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (hω x) (Real.rpow_nonneg (ha x) _)) (sq_nonneg _)
  calc (∑ x, ω x * a x * b x) ^ 4
      = ((∑ x, ω x * a x * b x) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ x, ω x * (a x) ^ ((4 : ℝ) / 3)) *
          (∑ x, ω x * (a x) ^ ((2 : ℝ) / 3) * (b x) ^ 2)) ^ 2 :=
        sq_le_sq' (by linarith [sq_nonneg (∑ x, ω x * a x * b x), mul_nonneg hA0 hM0]) hcs1
    _ = (∑ x, ω x * (a x) ^ ((4 : ℝ) / 3)) ^ 2 *
          (∑ x, ω x * (a x) ^ ((2 : ℝ) / 3) * (b x) ^ 2) ^ 2 := by ring
    _ ≤ (∑ x, ω x * (a x) ^ ((4 : ℝ) / 3)) ^ 2 *
          ((∑ x, ω x * (a x) ^ ((4 : ℝ) / 3)) * (∑ x, ω x * (b x) ^ 4)) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (∑ x, ω x * (a x) ^ ((4 : ℝ) / 3)) ^ 3 * (∑ x, ω x * (b x) ^ 4) := by ring

/-- Generalized Young inequality instance $H : L^{4/3} \to L^2$ for kernel with $L^{4/3}$ rows/cols $\le B$. -/
theorem young_L43_to_L2 {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {H : Ω → Ω → ℝ} (hH : ∀ y z, 0 ≤ H y z)
    {B : ℝ} (hB : 0 ≤ B)
    (hRow : ∀ y, ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) ≤ B)
    (hCol : ∀ z, ∑ y, ω y * (H y z) ^ ((4 : ℝ) / 3) ≤ B)
    {f : Ω → ℝ} (hf : ∀ z, 0 ≤ f z) :
    (wL2Sq ω (kAct ω H f)) ^ 2 ≤
      B ^ 3 * (∑ z, ω z * (f z) ^ ((4 : ℝ) / 3)) ^ 3 := by
  let Nf : ℝ := ∑ z, ω z * (f z) ^ ((4 : ℝ) / 3)
  have hNf : 0 ≤ Nf :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hω z) (Real.rpow_nonneg (hf z) _)
  have hpt : ∀ y, (kAct ω H f y) ^ 2 ≤
      (∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (f z) ^ ((4 : ℝ) / 3)) *
      (∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3)) := by
    intro y
    have hcs := wInner_sq_le hω
      (fun z => (H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3))
      (fun z => (H y z) ^ ((1 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3))
    have hl : wInner ω
        (fun z => (H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3))
        (fun z => (H y z) ^ ((1 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3)) = kAct ω H f y := by
      unfold wInner kAct
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : (H y z) ^ ((2 : ℝ) / 3) * (H y z) ^ ((1 : ℝ) / 3) = H y z := by
        have := (rpow_split (hH y z) (p := (2 : ℝ) / 3) (q := (1 : ℝ) / 3)
          (by norm_num) (by norm_num)).symm
        norm_num at this; exact this
      have h2 : (f z) ^ ((2 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3) = f z := by
        have := (rpow_split (hf z) (p := (2 : ℝ) / 3) (q := (1 : ℝ) / 3)
          (by norm_num) (by norm_num)).symm
        norm_num at this; exact this
      calc ω z * ((H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3)) *
            ((H y z) ^ ((1 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3))
          = ω z * ((H y z) ^ ((2 : ℝ) / 3) * (H y z) ^ ((1 : ℝ) / 3)) *
            ((f z) ^ ((2 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3)) := by ring
        _ = ω z * H y z * f z := by rw [h1, h2]
    have hr1 : wL2Sq ω (fun z => (H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3)) =
        ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (f z) ^ ((4 : ℝ) / 3) := by
      unfold wL2Sq
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, rpow_sq_nonneg (hH y z), rpow_sq_nonneg (hf z)]
      norm_num; ring
    have hr2 : wL2Sq ω (fun z => (H y z) ^ ((1 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3)) =
        ∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3) := by
      unfold wL2Sq
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, rpow_sq_nonneg (hH y z), rpow_sq_nonneg (hf z)]
      norm_num; ring
    rw [hl, hr1, hr2] at hcs
    exact hcs
  have hpt2 : ∀ y, (∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (f z) ^ ((2 : ℝ) / 3)) ≤
      Real.sqrt (B * Nf) := by
    intro y
    have hcs := wInner_sq_le hω (fun z => (H y z) ^ ((2 : ℝ) / 3))
      (fun z => (f z) ^ ((2 : ℝ) / 3))
    have hr1 : wL2Sq ω (fun z => (H y z) ^ ((2 : ℝ) / 3)) ≤ B := by
      have : wL2Sq ω (fun z => (H y z) ^ ((2 : ℝ) / 3)) =
          ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) := by
        unfold wL2Sq
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [rpow_sq_nonneg (hH y z)]; norm_num
      rw [this]; exact hRow y
    have hr2 : wL2Sq ω (fun z => (f z) ^ ((2 : ℝ) / 3)) = Nf := by
      unfold wL2Sq
      dsimp [Nf]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [rpow_sq_nonneg (hf z)]; norm_num
    rw [hr2] at hcs
    have hle : (wInner ω (fun z => (H y z) ^ ((2 : ℝ) / 3))
        (fun z => (f z) ^ ((2 : ℝ) / 3))) ^ 2 ≤ B * Nf :=
      hcs.trans (mul_le_mul_of_nonneg_right hr1 hNf)
    have h0 : 0 ≤ wInner ω (fun z => (H y z) ^ ((2 : ℝ) / 3))
        (fun z => (f z) ^ ((2 : ℝ) / 3)) :=
      Finset.sum_nonneg fun z _ =>
        mul_nonneg (mul_nonneg (hω z) (Real.rpow_nonneg (hH y z) _))
          (Real.rpow_nonneg (hf z) _)
    change wInner ω (fun z => (H y z) ^ ((2 : ℝ) / 3))
      (fun z => (f z) ^ ((2 : ℝ) / 3)) ≤ Real.sqrt (B * Nf)
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hle
  let S : ℝ := Real.sqrt (B * Nf)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hsum : wL2Sq ω (kAct ω H f) ≤ S * (B * Nf) := by
    unfold wL2Sq
    calc ∑ y, ω y * (kAct ω H f y) ^ 2
        ≤ ∑ y, ω y * ((∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (f z) ^ ((4 : ℝ) / 3)) * S) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω y)
          refine (hpt y).trans (mul_le_mul_of_nonneg_left (hpt2 y) ?_)
          exact Finset.sum_nonneg fun z _ =>
            mul_nonneg (mul_nonneg (hω z) (Real.rpow_nonneg (hH y z) _))
              (Real.rpow_nonneg (hf z) _)
      _ = S * ∑ z, ω z * (f z) ^ ((4 : ℝ) / 3) * (∑ y, ω y * (H y z) ^ ((4 : ℝ) / 3)) := by
          have hswap :
              (∑ y, ω y * ((∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (f z) ^ ((4 : ℝ) / 3)) * S)) =
              ∑ y, ∑ z, S * (ω z * (f z) ^ ((4 : ℝ) / 3) * (ω y * (H y z) ^ ((4 : ℝ) / 3))) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hcomm : ω y * ((∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (f z) ^ ((4 : ℝ) / 3)) * S) =
                S * (ω y * ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (f z) ^ ((4 : ℝ) / 3)) := by ring
            rw [hcomm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            ring
          rw [hswap, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ S * (∑ z, ω z * (f z) ^ ((4 : ℝ) / 3) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ hS
          refine Finset.sum_le_sum fun z _ => ?_
          exact mul_le_mul_of_nonneg_left (hCol z)
            (mul_nonneg (hω z) (Real.rpow_nonneg (hf z) _))
      _ = S * (B * Nf) := by
          dsimp [Nf]; rw [← Finset.sum_mul]; ring
  have hBN : 0 ≤ B * Nf := mul_nonneg hB hNf
  have hRHS0 : 0 ≤ S * (B * Nf) := mul_nonneg hS hBN
  calc (wL2Sq ω (kAct ω H f)) ^ 2
      ≤ (S * (B * Nf)) ^ 2 :=
        sq_le_sq' (by linarith [wL2Sq_nonneg hω (kAct ω H f)]) hsum
    _ = S ^ 2 * (B * Nf) ^ 2 := by ring
    _ = (B * Nf) * (B * Nf) ^ 2 := by dsimp [S]; rw [Real.sq_sqrt hBN]
    _ = B ^ 3 * Nf ^ 3 := by ring

/-- Generalized Young inequality instance $H : L^2 \to L^4$ for kernel with $L^{4/3}$ rows/cols $\le B$. -/
theorem young_L2_to_L4 {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {H : Ω → Ω → ℝ} (hH : ∀ y z, 0 ≤ H y z)
    {B : ℝ} (hB : 0 ≤ B)
    (hRow : ∀ y, ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) ≤ B)
    (hCol : ∀ z, ∑ y, ω y * (H y z) ^ ((4 : ℝ) / 3) ≤ B)
    (g : Ω → ℝ) :
    ∑ y, ω y * (kAct ω H g y) ^ 4 ≤ B ^ 3 * (wL2Sq ω g) ^ 2 := by
  have hpt : ∀ y, (kAct ω H g y) ^ 4 ≤
      B ^ 2 * wL2Sq ω g * ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (g z) ^ 2 := by
    intro y
    have hcs1 := wInner_sq_le hω (fun z => (H y z) ^ ((2 : ℝ) / 3))
      (fun z => (H y z) ^ ((1 : ℝ) / 3) * g z)
    have hl1 : wInner ω (fun z => (H y z) ^ ((2 : ℝ) / 3))
        (fun z => (H y z) ^ ((1 : ℝ) / 3) * g z) = kAct ω H g y := by
      unfold wInner kAct
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : (H y z) ^ ((2 : ℝ) / 3) * (H y z) ^ ((1 : ℝ) / 3) = H y z := by
        have := (rpow_split (hH y z) (p := (2 : ℝ) / 3) (q := (1 : ℝ) / 3)
          (by norm_num) (by norm_num)).symm
        norm_num at this; exact this
      calc ω z * (H y z) ^ ((2 : ℝ) / 3) * ((H y z) ^ ((1 : ℝ) / 3) * g z)
          = ω z * ((H y z) ^ ((2 : ℝ) / 3) * (H y z) ^ ((1 : ℝ) / 3)) * g z := by ring
        _ = ω z * H y z * g z := by rw [h1]
    have hr1 : wL2Sq ω (fun z => (H y z) ^ ((2 : ℝ) / 3)) ≤ B := by
      have : wL2Sq ω (fun z => (H y z) ^ ((2 : ℝ) / 3)) =
          ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) := by
        unfold wL2Sq
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [rpow_sq_nonneg (hH y z)]; norm_num
      rw [this]; exact hRow y
    have hr2 : wL2Sq ω (fun z => (H y z) ^ ((1 : ℝ) / 3) * g z) =
        ∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (g z) ^ 2 := by
      unfold wL2Sq
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, rpow_sq_nonneg (hH y z)]
      norm_num; ring
    rw [hl1, hr2] at hcs1
    have hM0 : 0 ≤ ∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (g z) ^ 2 :=
      Finset.sum_nonneg fun z _ =>
        mul_nonneg (mul_nonneg (hω z) (Real.rpow_nonneg (hH y z) _)) (sq_nonneg _)
    have h1 : (kAct ω H g y) ^ 2 ≤ B * ∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (g z) ^ 2 :=
      hcs1.trans (mul_le_mul_of_nonneg_right hr1 hM0)
    have hcs2 := wInner_sq_le hω (fun z => (H y z) ^ ((2 : ℝ) / 3) * g z) g
    have hl2 : wInner ω (fun z => (H y z) ^ ((2 : ℝ) / 3) * g z) g =
        ∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (g z) ^ 2 := by
      unfold wInner
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    have hr3 : wL2Sq ω (fun z => (H y z) ^ ((2 : ℝ) / 3) * g z) =
        ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (g z) ^ 2 := by
      unfold wL2Sq
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, rpow_sq_nonneg (hH y z)]
      norm_num; ring
    rw [hl2, hr3] at hcs2
    calc (kAct ω H g y) ^ 4
        = ((kAct ω H g y) ^ 2) ^ 2 := by ring
      _ ≤ (B * ∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (g z) ^ 2) ^ 2 :=
          sq_le_sq' (by linarith [sq_nonneg (kAct ω H g y), mul_nonneg hB hM0]) h1
      _ = B ^ 2 * (∑ z, ω z * (H y z) ^ ((2 : ℝ) / 3) * (g z) ^ 2) ^ 2 := by ring
      _ ≤ B ^ 2 * ((∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (g z) ^ 2) * wL2Sq ω g) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg B)
      _ = B ^ 2 * wL2Sq ω g * ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (g z) ^ 2 := by ring
  calc ∑ y, ω y * (kAct ω H g y) ^ 4
      ≤ ∑ y, ω y * (B ^ 2 * wL2Sq ω g * ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) * (g z) ^ 2) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hω y)
    _ = B ^ 2 * wL2Sq ω g *
          ∑ z, ω z * (g z) ^ 2 * (∑ y, ω y * (H y z) ^ ((4 : ℝ) / 3)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    _ ≤ B ^ 2 * wL2Sq ω g * ∑ z, ω z * (g z) ^ 2 * B := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg B) (wL2Sq_nonneg hω g))
        refine Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul_of_nonneg_left (hCol z) (mul_nonneg (hω z) (sq_nonneg (g z)))
    _ = B ^ 3 * (wL2Sq ω g) ^ 2 := by
        rw [← Finset.sum_mul]; unfold wL2Sq; ring

/-- Generalized Young inequality instance $G : L^{4/3} \to L^4$ for kernel with $L^2$ rows/cols $\le B₂$. -/
theorem young_L43_to_L4 {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {G : Ω → Ω → ℝ} {B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hRow : ∀ y, ∑ z, ω z * (G y z) ^ 2 ≤ B₂)
    (hCol : ∀ z, ∑ y, ω y * (G y z) ^ 2 ≤ B₂)
    {f : Ω → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∑ y, ω y * (kAct ω G f y) ^ 4 ≤
      B₂ ^ 2 * (∑ z, ω z * (f z) ^ ((4 : ℝ) / 3)) ^ 3 := by
  let Nf : ℝ := ∑ z, ω z * (f z) ^ ((4 : ℝ) / 3)
  have hNf : 0 ≤ Nf :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hω z) (Real.rpow_nonneg (hf z) _)
  have hpt : ∀ y, (kAct ω G f y) ^ 4 ≤
      Nf ^ 2 * B₂ * ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3) := by
    intro y
    have hcs1 := wInner_sq_le hω (fun z => (f z) ^ ((2 : ℝ) / 3))
      (fun z => G y z * (f z) ^ ((1 : ℝ) / 3))
    have hl1 : wInner ω (fun z => (f z) ^ ((2 : ℝ) / 3))
        (fun z => G y z * (f z) ^ ((1 : ℝ) / 3)) = kAct ω G f y := by
      unfold wInner kAct
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : (f z) ^ ((2 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3) = f z := by
        have := (rpow_split (hf z) (p := (2 : ℝ) / 3) (q := (1 : ℝ) / 3)
          (by norm_num) (by norm_num)).symm
        norm_num at this; exact this
      calc ω z * (f z) ^ ((2 : ℝ) / 3) * (G y z * (f z) ^ ((1 : ℝ) / 3))
          = ω z * G y z * ((f z) ^ ((2 : ℝ) / 3) * (f z) ^ ((1 : ℝ) / 3)) := by ring
        _ = ω z * G y z * f z := by rw [h1]
    have hr1 : wL2Sq ω (fun z => (f z) ^ ((2 : ℝ) / 3)) = Nf := by
      unfold wL2Sq; dsimp [Nf]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [rpow_sq_nonneg (hf z)]; norm_num
    have hr2 : wL2Sq ω (fun z => G y z * (f z) ^ ((1 : ℝ) / 3)) =
        ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((2 : ℝ) / 3) := by
      unfold wL2Sq
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, rpow_sq_nonneg (hf z)]
      norm_num; ring
    rw [hl1, hr1, hr2] at hcs1
    have hM0 : 0 ≤ ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((2 : ℝ) / 3) :=
      Finset.sum_nonneg fun z _ =>
        mul_nonneg (mul_nonneg (hω z) (sq_nonneg _)) (Real.rpow_nonneg (hf z) _)
    have hcs2 := wInner_sq_le hω (fun z => G y z * (f z) ^ ((2 : ℝ) / 3)) (fun z => G y z)
    have hl2 : wInner ω (fun z => G y z * (f z) ^ ((2 : ℝ) / 3)) (fun z => G y z) =
        ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((2 : ℝ) / 3) := by
      unfold wInner
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    have hr3 : wL2Sq ω (fun z => G y z * (f z) ^ ((2 : ℝ) / 3)) =
        ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3) := by
      unfold wL2Sq
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, rpow_sq_nonneg (hf z)]
      norm_num; ring
    have hr4 : wL2Sq ω (fun z => G y z) ≤ B₂ := hRow y
    rw [hl2, hr3] at hcs2
    have hR0 : 0 ≤ ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3) :=
      Finset.sum_nonneg fun z _ =>
        mul_nonneg (mul_nonneg (hω z) (sq_nonneg _)) (Real.rpow_nonneg (hf z) _)
    have h2 : (∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((2 : ℝ) / 3)) ^ 2 ≤
        (∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3)) * B₂ :=
      hcs2.trans (mul_le_mul_of_nonneg_left hr4 hR0)
    calc (kAct ω G f y) ^ 4
        = ((kAct ω G f y) ^ 2) ^ 2 := by ring
      _ ≤ (Nf * ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((2 : ℝ) / 3)) ^ 2 :=
          sq_le_sq' (by linarith [sq_nonneg (kAct ω G f y), mul_nonneg hNf hM0]) hcs1
      _ = Nf ^ 2 * (∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((2 : ℝ) / 3)) ^ 2 := by ring
      _ ≤ Nf ^ 2 * ((∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3)) * B₂) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg Nf)
      _ = Nf ^ 2 * B₂ * ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3) := by ring
  calc ∑ y, ω y * (kAct ω G f y) ^ 4
      ≤ ∑ y, ω y * (Nf ^ 2 * B₂ * ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hω y)
    _ = Nf ^ 2 * B₂ *
          ∑ z, ω z * (f z) ^ ((4 : ℝ) / 3) * (∑ y, ω y * (G y z) ^ 2) := by
        have hswap :
            (∑ y, ω y * (Nf ^ 2 * B₂ * ∑ z, ω z * (G y z) ^ 2 * (f z) ^ ((4 : ℝ) / 3))) =
            ∑ y, ∑ z, (Nf ^ 2 * B₂) * (ω z * (f z) ^ ((4 : ℝ) / 3) * (ω y * (G y z) ^ 2)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
        rw [hswap, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ Nf ^ 2 * B₂ * ∑ z, ω z * (f z) ^ ((4 : ℝ) / 3) * B₂ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg Nf) hB₂)
        refine Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul_of_nonneg_left (hCol z)
          (mul_nonneg (hω z) (Real.rpow_nonneg (hf z) _))
    _ = B₂ ^ 2 * Nf ^ 3 := by
        dsimp [Nf]; rw [← Finset.sum_mul]; ring

/-- Schur test for nonnegative integral kernels on weighted $L^2$. -/
theorem schur_bilinear_le {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {F : Ω → Ω → ℝ} (hF : ∀ y z, 0 ≤ F y z)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hRow : ∀ y, ∑ z, ω z * F y z ≤ R₁)
    (hCol : ∀ z, ∑ y, ω y * F y z ≤ R₂)
    (g h : Ω → ℝ) :
    |wInner ω g (kAct ω F h)| ≤ Real.sqrt (R₁ * R₂) * wL2 ω g * wL2 ω h := by
  have htri : |wInner ω g (kAct ω F h)| ≤
      ∑ y, ∑ z, ω y * ω z * |g y| * F y z * |h z| := by
    unfold wInner kAct
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hω y),
      abs_of_nonneg (hω z), abs_of_nonneg (hF y z)]
    ring_nf; rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × Ω))
    (fun p => Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |g p.1|)
    (fun p => Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |h p.2|)
  have hl : (∑ p : Ω × Ω,
      (Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |g p.1|) *
      (Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |h p.2|)) =
      ∑ y, ∑ z, ω y * ω z * |g y| * F y z * |h z| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    have h0 : 0 ≤ ω y * ω z * F y z :=
      mul_nonneg (mul_nonneg (hω y) (hω z)) (hF y z)
    have hs := Real.mul_self_sqrt h0
    calc (Real.sqrt (ω y * ω z * F y z) * |g y|) *
          (Real.sqrt (ω y * ω z * F y z) * |h z|)
        = (Real.sqrt (ω y * ω z * F y z) * Real.sqrt (ω y * ω z * F y z)) * |g y| * |h z| := by
          ring
      _ = ω y * ω z * |g y| * F y z * |h z| := by rw [hs]; ring
  have hr1 : (∑ p : Ω × Ω, (Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |g p.1|) ^ 2) ≤
      R₁ * wL2Sq ω g := by
    rw [Fintype.sum_prod_type]
    calc ∑ y, ∑ z, (Real.sqrt (ω y * ω z * F y z) * |g y|) ^ 2
        = ∑ y, ω y * (g y) ^ 2 * (∑ z, ω z * F y z) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h0 : 0 ≤ ω y * ω z * F y z :=
            mul_nonneg (mul_nonneg (hω y) (hω z)) (hF y z)
          rw [mul_pow, Real.sq_sqrt h0, sq_abs]; ring
      _ ≤ ∑ y, ω y * (g y) ^ 2 * R₁ := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (hRow y) (mul_nonneg (hω y) (sq_nonneg _))
      _ = R₁ * wL2Sq ω g := by rw [← Finset.sum_mul]; unfold wL2Sq; ring
  have hr2 : (∑ p : Ω × Ω, (Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |h p.2|) ^ 2) ≤
      R₂ * wL2Sq ω h := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ z, ∑ y, (Real.sqrt (ω y * ω z * F y z) * |h z|) ^ 2
        = ∑ z, ω z * (h z) ^ 2 * (∑ y, ω y * F y z) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have h0 : 0 ≤ ω y * ω z * F y z :=
            mul_nonneg (mul_nonneg (hω y) (hω z)) (hF y z)
          rw [mul_pow, Real.sq_sqrt h0, sq_abs]; ring
      _ ≤ ∑ z, ω z * (h z) ^ 2 * R₂ := by
          refine Finset.sum_le_sum fun z _ => ?_
          exact mul_le_mul_of_nonneg_left (hCol z) (mul_nonneg (hω z) (sq_nonneg _))
      _ = R₂ * wL2Sq ω h := by rw [← Finset.sum_mul]; unfold wL2Sq; ring
  rw [hl] at hcs
  have hsq : (∑ y, ∑ z, ω y * ω z * |g y| * F y z * |h z|) ^ 2 ≤
      (R₁ * R₂) * wL2Sq ω g * wL2Sq ω h := by
    have hA0 : 0 ≤ ∑ p : Ω × Ω, (Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |h p.2|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ y, ∑ z, ω y * ω z * |g y| * F y z * |h z|) ^ 2
        ≤ (R₁ * wL2Sq ω g) *
            (∑ p : Ω × Ω, (Real.sqrt (ω p.1 * ω p.2 * F p.1 p.2) * |h p.2|) ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_right hr1 hA0)
      _ ≤ (R₁ * wL2Sq ω g) * (R₂ * wL2Sq ω h) :=
          mul_le_mul_of_nonneg_left hr2 (mul_nonneg hR₁ (wL2Sq_nonneg hω g))
      _ = (R₁ * R₂) * wL2Sq ω g * wL2Sq ω h := by ring
  have hS0 : 0 ≤ ∑ y, ∑ z, ω y * ω z * |g y| * F y z * |h z| :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hω y) (hω z)) (abs_nonneg _)) (hF y z))
        (abs_nonneg _)
  have hR₁₂ : 0 ≤ R₁ * R₂ := mul_nonneg hR₁ hR₂
  refine htri.trans ?_
  rw [← Real.sqrt_sq hS0]
  calc Real.sqrt ((∑ y, ∑ z, ω y * ω z * |g y| * F y z * |h z|) ^ 2)
      ≤ Real.sqrt ((R₁ * R₂) * wL2Sq ω g * wL2Sq ω h) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (R₁ * R₂) * wL2 ω g * wL2 ω h := by
        rw [Real.sqrt_mul (mul_nonneg hR₁₂ (wL2Sq_nonneg hω g)),
          Real.sqrt_mul hR₁₂, wL2, wL2]

theorem schur_L2_le {ω : Ω → ℝ} (hω : ∀ x, 0 ≤ ω x)
    {F : Ω → Ω → ℝ} (hF : ∀ y z, 0 ≤ F y z)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hRow : ∀ y, ∑ z, ω z * F y z ≤ R₁)
    (hCol : ∀ z, ∑ y, ω y * F y z ≤ R₂)
    (h : Ω → ℝ) :
    wL2 ω (kAct ω F h) ≤ Real.sqrt (R₁ * R₂) * wL2 ω h := by
  by_cases hn : wL2 ω (kAct ω F h) = 0
  · rw [hn]
    exact mul_nonneg (Real.sqrt_nonneg _) (wL2_nonneg ω h)
  · have hpos : 0 < wL2 ω (kAct ω F h) := lt_of_le_of_ne (wL2_nonneg _ _) (Ne.symm hn)
    have hb := schur_bilinear_le hω hF hR₁ hR₂ hRow hCol (kAct ω F h) h
    have heq : wInner ω (kAct ω F h) (kAct ω F h) = (wL2 ω (kAct ω F h)) ^ 2 := by
      rw [sq_wL2 hω, wInner_self_eq_wL2Sq]
    rw [heq, abs_of_nonneg (sq_nonneg _)] at hb
    have hb' : wL2 ω (kAct ω F h) * wL2 ω (kAct ω F h) ≤
        wL2 ω (kAct ω F h) * (Real.sqrt (R₁ * R₂) * wL2 ω h) := by
      linarith
    exact le_of_mul_le_mul_left hb' hpos

end WeightedAlgebra

/-! ### Graph Laplacian Structure and Maximum Principle -/

/-- Nonnegative self-adjoint graph Laplacian with respect to positive site weights `ω`,
having nonpositive off-diagonal matrix entries and zero row sums (`(L f) x = ∑ y, L x y * f y`). -/
structure GraphLaplacian {Ω : Type*} [Fintype Ω] (ω : Ω → ℝ) (L : Ω → Ω → ℝ) : Prop where
  symm : ∀ x y, ω x * L x y = ω y * L y x
  off_diag_nonpos : ∀ x y, x ≠ y → L x y ≤ 0
  row_sum_zero : ∀ x, ∑ y, L x y = 0

section GraphLaplacianLemmas

variable {Ω : Type*} [Fintype Ω] {ω : Ω → ℝ} {L : Ω → Ω → ℝ}

/-- Action of a matrix `L` on `f : Ω → ℝ` (already normalized relative to site measure). -/
def matAct (L : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ y, L x y * f y

lemma GraphLaplacian.apply_const (hL : GraphLaplacian ω L) (c : ℝ) (x : Ω) :
    matAct L (fun _ => c) x = 0 := by
  unfold matAct
  rw [← Finset.sum_mul, hL.row_sum_zero x, zero_mul]

lemma GraphLaplacian.diff_form (hL : GraphLaplacian ω L) (f : Ω → ℝ) (x : Ω) :
    matAct L f x = ∑ y, (- L x y) * (f x - f y) := by
  have h0 : ∑ y, L x y * f x = 0 := by
    rw [← Finset.sum_mul, hL.row_sum_zero x, zero_mul]
  unfold matAct
  calc ∑ y, L x y * f y
      = ∑ y, L x y * f y - ∑ y, L x y * f x := by rw [h0, sub_zero]
    _ = ∑ y, (- L x y) * (f x - f y) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring

/-- At any global maximum `x₀` of `f`, `(L f)(x₀) ≥ 0`. -/
theorem GraphLaplacian.nonneg_at_max (hL : GraphLaplacian ω L)
    (f : Ω → ℝ) {x₀ : Ω} (hmax : ∀ y, f y ≤ f x₀) :
    0 ≤ matAct L f x₀ := by
  rw [hL.diff_form f x₀]
  refine Finset.sum_nonneg fun y _ => ?_
  by_cases hxy : x₀ = y
  · subst hxy; simp
  · exact mul_nonneg (neg_nonneg.mpr (hL.off_diag_nonpos x₀ y hxy)) (sub_nonneg.mpr (hmax y))

theorem GraphLaplacian.self_adjoint (hL : GraphLaplacian ω L) (f g : Ω → ℝ) :
    wInner ω f (matAct L g) = wInner ω (matAct L f) g := by
  unfold wInner matAct
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hs := hL.symm x y
  calc ω x * f x * (L x y * g y)
      = (ω x * L x y) * f x * g y := by ring
    _ = (ω y * L y x) * f x * g y := by rw [hs]
    _ = ω y * (L y x * f x) * g y := by ring

end GraphLaplacianLemmas

/-! ### Section 6: Latitude Ring Weights and Nash-to-Heat-Kernel Theorem -/

/-- Latitude cell weight `w_i = ∫_{(i)*h}^{(i+1)*h} R sin(s/R) ds` on a sphere of radius `R`,
for `i ∈ Fin n` and `h = π R / n`. -/
def latitudeCellWeight (R : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  let h := Real.pi * R / (n : ℝ)
  ∫ s in ((i.1 : ℝ) * h)..(((i.1 : ℝ) + 1) * h), R * Real.sin (s / R)

lemma latitudeCellWeight_eq_cos (R : ℝ) (hR : R ≠ 0) (n : ℕ) (i : Fin n) :
    latitudeCellWeight R n i =
      R ^ 2 * (Real.cos ((i.1 : ℝ) * Real.pi / (n : ℝ)) -
               Real.cos (((i.1 : ℝ) + 1) * Real.pi / (n : ℝ))) := by
  unfold latitudeCellWeight
  set h := Real.pi * R / (n : ℝ)
  have hderiv : ∀ s ∈ Set.uIcc ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h),
      HasDerivAt (fun x => - (R ^ 2) * Real.cos (x / R)) (R * Real.sin (s / R)) s := by
    intro s _
    have h1 : HasDerivAt (fun x => x / R) (1 / R) s := by
      simpa using (hasDerivAt_id s).div_const R
    have h2 : HasDerivAt (fun x => Real.cos (x / R)) (- Real.sin (s / R) * (1 / R)) s :=
      h1.cos
    have h3 := h2.const_mul (- (R ^ 2))
    convert h3 using 1
    field_simp [hR]
  have hint : IntervalIntegrable (fun s => R * Real.sin (s / R)) volume
      ((i.1 : ℝ) * h) (((i.1 : ℝ) + 1) * h) :=
    (Continuous.mul continuous_const
      (Real.continuous_sin.comp (continuous_id.div_const R))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha : (i.1 : ℝ) * h / R = (i.1 : ℝ) * Real.pi / (n : ℝ) := by
    dsimp [h]; field_simp [hR]
  have hb : ((i.1 : ℝ) + 1) * h / R = ((i.1 : ℝ) + 1) * Real.pi / (n : ℝ) := by
    dsimp [h]; field_simp [hR]
  rw [ha, hb]
  ring

/-- Every latitude cell weight `w_i` is strictly positive (`R > 0`, `n ≥ 1`). -/
theorem latitudeCellWeight_pos {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    0 < latitudeCellWeight R n i := by
  rw [latitudeCellWeight_eq_cos R hR.ne' n i]
  refine mul_pos (sq_pos_of_pos hR) (sub_pos.mpr ?_)
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (i.1 : ℝ) * Real.pi / (n : ℝ) := by positivity
  have hlt : (i.1 : ℝ) * Real.pi / (n : ℝ) < ((i.1 : ℝ) + 1) * Real.pi / (n : ℝ) := by
    refine div_lt_div_of_pos_right ?_ hn'
    nlinarith [Real.pi_pos]
  have hle : ((i.1 : ℝ) + 1) * Real.pi / (n : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hn']
    have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.2)
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0, hlt.le.trans hle⟩)
    (Set.mem_Icc.mpr ⟨h0.trans hlt.le, hle⟩) hlt

/-- The total spatial measure on the latitude-longitude graph equals `4 π R²` (Section 6). -/
theorem latitude_total_spatial_weight {R : ℝ} (hR : 0 < R) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    (∑ _θ : Fin m, ∑ i : Fin n,
      (2 * Real.pi / (m : ℝ)) * latitudeCellWeight R n i) = 4 * Real.pi * R ^ 2 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hsum : (∑ i : Fin n, latitudeCellWeight R n i) = 2 * R ^ 2 := by
    have hcongr : (∑ i : Fin n, latitudeCellWeight R n i) =
        ∑ k ∈ Finset.range n,
          R ^ 2 * (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) -
                   Real.cos (((k : ℝ) + 1) * Real.pi / (n : ℝ))) := by
      calc (∑ i : Fin n, latitudeCellWeight R n i)
          = ∑ i : Fin n,
              R ^ 2 * (Real.cos ((i.1 : ℝ) * Real.pi / (n : ℝ)) -
                       Real.cos (((i.1 : ℝ) + 1) * Real.pi / (n : ℝ))) := by
              refine Finset.sum_congr rfl fun i _ => latitudeCellWeight_eq_cos R hR.ne' n i
        _ = ∑ k ∈ Finset.range n,
              R ^ 2 * (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) -
                       Real.cos (((k : ℝ) + 1) * Real.pi / (n : ℝ))) :=
              Fin.sum_univ_eq_sum_range (fun k =>
                R ^ 2 * (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) -
                         Real.cos (((k : ℝ) + 1) * Real.pi / (n : ℝ)))) n
    rw [hcongr, ← Finset.mul_sum]
    have htele := Finset.sum_range_sub' (fun k : ℕ => Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) n
    have htele' : (∑ k ∈ Finset.range n,
        (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) -
         Real.cos (((k : ℝ) + 1) * Real.pi / (n : ℝ)))) =
        Real.cos (0 : ℝ) - Real.cos ((n : ℝ) * Real.pi / (n : ℝ)) := by
      have h0cos : Real.cos ((0 : ℕ) * Real.pi / (n : ℝ)) = Real.cos (0 : ℝ) := by simp
      rw [← h0cos]
      convert htele using 2 with k
      push_cast; rfl
    rw [htele']
    have hpi : (n : ℝ) * Real.pi / (n : ℝ) = Real.pi := by field_simp [hn']
    rw [hpi, Real.cos_zero, Real.cos_pi]
    ring
  rw [hsum]
  field_simp [hm']
  ring

/-- Differential Nash decay ODE lemma (Section 6, `rh:heat`): if `φ : ℝ → ℝ` is continuous on
`[0, u]`, differentiable on `(0, u)` with `φ t > 0` and `deriv φ t ≤ - c * (φ t)^2` (`c > 0`),
then `φ u ≤ 1 / (c * u)`. -/
theorem nash_ode_decay {φ : ℝ → ℝ} {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hpos : ∀ t ∈ Set.Icc 0 u, 0 < φ t)
    (hcont : ContinuousOn φ (Set.Icc 0 u))
    (hdiff : ∀ t ∈ Set.Ioo 0 u, DifferentiableAt ℝ φ t)
    (hderiv : ∀ t ∈ Set.Ioo 0 u, deriv φ t ≤ - c * (φ t) ^ 2) :
    φ u ≤ 1 / (c * u) := by
  let ψ : ℝ → ℝ := fun t => (φ t)⁻¹ - c * t
  have hψcont : ContinuousOn ψ (Set.Icc 0 u) :=
    (hcont.inv₀ fun t ht => (hpos t ht).ne').sub (continuousOn_const.mul continuousOn_id)
  have hψderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt ψ (- deriv φ t / (φ t) ^ 2 - c) t := by
    intro t ht
    have hd : HasDerivAt φ (deriv φ t) t := (hdiff t ht).hasDerivAt
    have hne : φ t ≠ 0 := (hpos t ⟨ht.1.le, ht.2.le⟩).ne'
    exact (hd.inv hne).sub ((hasDerivAt_id t).const_mul c |>.congr_deriv (by ring))
  have hψnonneg : ∀ t ∈ Set.Ioo 0 u, 0 ≤ - deriv φ t / (φ t) ^ 2 - c := by
    intro t ht
    have hφ2 : 0 < (φ t) ^ 2 := sq_pos_of_pos (hpos t ⟨ht.1.le, ht.2.le⟩)
    rw [sub_nonneg, le_div_iff₀ hφ2]
    linarith [hderiv t ht]
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope ψ (fun t => - deriv φ t / (φ t) ^ 2 - c)
    hu hψcont hψderiv
  have h0le : 0 ≤ (ψ u - ψ 0) / (u - 0) := hmvt ▸ hψnonneg ξ hξ
  have hdiff_ge : ψ 0 ≤ ψ u := by
    rw [sub_zero, div_nonneg_iff] at h0le
    rcases h0le with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hψ0 : 0 < ψ 0 := by
    dsimp [ψ]; simp [inv_pos.mpr (hpos 0 ⟨le_refl 0, hu.le⟩)]
  have hψu : c * u < (φ u)⁻¹ := by
    dsimp [ψ] at hdiff_ge; linarith
  have hφu : 0 < φ u := hpos u ⟨hu.le, le_refl u⟩
  rw [lt_inv_comm₀ (mul_pos hc hu) hφu] at hψu
  simpa [one_div] using hψu.le

/-- Section 6 (`rh:heat`) semigroup step: from the $L^1 \to L^2$ damped semigroup bound
`‖e^{-u} p_u f‖₂² ≤ (C_N / (2 u)) ‖f‖₁²`, symmetry, semigroup property, and Markov contraction,
deduce the uniform heat kernel bound `0 ≤ p u y z ≤ C * (1 + u⁻¹)` for all `u > 0`. -/
theorem nash_semigroup_to_heat_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ω : Ω → ℝ} (hω : ∀ x, 0 < ω x)
    {p : ℝ → Ω → Ω → ℝ} {C_N : ℝ} (hCN : 0 < C_N)
    (hnonneg : ∀ u > 0, ∀ y z, 0 ≤ p u y z)
    (hsymm : ∀ u > 0, ∀ y z, p u y z = p u z y)
    (hmarkov : ∀ u > 0, ∀ y, ∑ z, ω z * p u y z = 1)
    (hsemi : ∀ u > 0, ∀ v > 0, ∀ y z, ∑ x, ω x * p u y x * p v x z = p (u + v) y z)
    (hL1L2 : ∀ u > 0, ∀ f : Ω → ℝ,
      wL2Sq ω (kAct ω (fun y z => Real.exp (-u) * p u y z) f) ≤
        (C_N / (2 * u)) * (wL1 ω f) ^ 2) :
    ∀ u > 0, ∀ y z, p u y z ≤ (Real.exp 1 * C_N) * (1 + u⁻¹) := by
  have hω0 : ∀ x, 0 ≤ ω x := fun x => (hω x).le
  have hshort : ∀ u > 0, ∀ y z, p u y z ≤ Real.exp u * C_N / u := by
    intro u hu y z
    have hu2 : 0 < u / 2 := half_pos hu
    let δy : Ω → ℝ := fun x => if x = y then (ω y)⁻¹ else 0
    have hL1y : wL1 ω δy = 1 := by
      unfold wL1 δy
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, abs_of_pos (inv_pos.mpr (hω y)), mul_inv_cancel₀ (hω y).ne']
      · intro x _ hxy; simp [hxy]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    have hActy : ∀ x, kAct ω (fun a b => Real.exp (-(u / 2)) * p (u / 2) a b) δy x =
        Real.exp (-(u / 2)) * p (u / 2) y x := by
      intro x
      unfold kAct δy
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        rw [hsymm (u / 2) hu2 x y]
        field_simp [(hω y).ne']
      · intro b _ hby; simp [hby]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    have h2y : wL2Sq ω (fun x => Real.exp (-(u / 2)) * p (u / 2) y x) ≤ C_N / u := by
      have hb := hL1L2 (u / 2) hu2 δy
      rw [hL1y, one_pow, mul_one] at hb
      have h2u : 2 * (u / 2) = u := by ring
      rw [h2u] at hb
      have heq : wL2Sq ω (fun x => Real.exp (-(u / 2)) * p (u / 2) y x) =
          wL2Sq ω (kAct ω (fun a b => Real.exp (-(u / 2)) * p (u / 2) a b) δy) := by
        unfold wL2Sq
        refine Finset.sum_congr rfl fun x _ => by rw [hActy x]
      rw [heq]; exact hb
    let δz : Ω → ℝ := fun x => if x = z then (ω z)⁻¹ else 0
    have hL1z : wL1 ω δz = 1 := by
      unfold wL1 δz
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, abs_of_pos (inv_pos.mpr (hω z)), mul_inv_cancel₀ (hω z).ne']
      · intro x _ hxz; simp [hxz]
      · intro hz; exact False.elim (hz (Finset.mem_univ z))
    have hActz : ∀ x, kAct ω (fun a b => Real.exp (-(u / 2)) * p (u / 2) a b) δz x =
        Real.exp (-(u / 2)) * p (u / 2) z x := by
      intro x
      unfold kAct δz
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte]
        rw [hsymm (u / 2) hu2 x z]
        field_simp [(hω z).ne']
      · intro b _ hbz; simp [hbz]
      · intro hz; exact False.elim (hz (Finset.mem_univ z))
    have h2z : wL2Sq ω (fun x => Real.exp (-(u / 2)) * p (u / 2) z x) ≤ C_N / u := by
      have hb := hL1L2 (u / 2) hu2 δz
      rw [hL1z, one_pow, mul_one] at hb
      have h2u : 2 * (u / 2) = u := by ring
      rw [h2u] at hb
      have heq : wL2Sq ω (fun x => Real.exp (-(u / 2)) * p (u / 2) z x) =
          wL2Sq ω (kAct ω (fun a b => Real.exp (-(u / 2)) * p (u / 2) a b) δz) := by
        unfold wL2Sq
        refine Finset.sum_congr rfl fun x _ => by rw [hActz x]
      rw [heq]; exact hb
    have hcomp : Real.exp (-u) * p u y z =
        wInner ω (fun x => Real.exp (-(u / 2)) * p (u / 2) y x)
                 (fun x => Real.exp (-(u / 2)) * p (u / 2) z x) := by
      unfold wInner
      have h1 : u / 2 + u / 2 = u := by ring
      have hexp : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← h1, ← hsemi (u / 2) hu2 (u / 2) hu2 y z, h1, hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsymm (u / 2) hu2 x z]
      ring
    have hcs := abs_wInner_le hω0
      (fun x => Real.exp (-(u / 2)) * p (u / 2) y x)
      (fun x => Real.exp (-(u / 2)) * p (u / 2) z x)
    rw [← hcomp, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg u hu y z))] at hcs
    have hbound : Real.exp (-u) * p u y z ≤ C_N / u := by
      have hCNu : 0 ≤ C_N / u := div_nonneg hCN.le hu.le
      calc Real.exp (-u) * p u y z
          ≤ wL2 ω (fun x => Real.exp (-(u / 2)) * p (u / 2) y x) *
            wL2 ω (fun x => Real.exp (-(u / 2)) * p (u / 2) z x) := hcs
        _ ≤ Real.sqrt (C_N / u) * Real.sqrt (C_N / u) :=
            mul_le_mul (Real.sqrt_le_sqrt h2y) (Real.sqrt_le_sqrt h2z)
              (wL2_nonneg _ _) (Real.sqrt_nonneg _)
        _ = C_N / u := Real.mul_self_sqrt hCNu
    calc p u y z = Real.exp u * (Real.exp (-u) * p u y z) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp u * (C_N / u) := mul_le_mul_of_nonneg_left hbound (Real.exp_pos u).le
      _ = Real.exp u * C_N / u := by ring
  intro u hu y z
  by_cases hu1 : u ≤ 1
  · calc p u y z ≤ Real.exp u * C_N / u := hshort u hu y z
      _ ≤ Real.exp 1 * C_N / u := by
          refine div_le_div_of_nonneg_right ?_ hu.le
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu1) hCN.le
      _ = (Real.exp 1 * C_N) * u⁻¹ := by ring
      _ ≤ (Real.exp 1 * C_N) * (1 + u⁻¹) := by
          have : 0 < Real.exp 1 * C_N := mul_pos (Real.exp_pos 1) hCN
          nlinarith
  · have hu1' : 1 < u := lt_of_not_ge hu1
    have hdiff : 0 < u - 1 := sub_pos.mpr hu1'
    have hsemi1 := hsemi (u - 1) hdiff 1 zero_lt_one y z
    have hsum1 : u - 1 + 1 = u := sub_add_cancel u 1
    rw [hsum1] at hsemi1
    rw [← hsemi1]
    calc ∑ x, ω x * p (u - 1) y x * p 1 x z
        ≤ ∑ x, ω x * p (u - 1) y x * (Real.exp 1 * C_N / 1) := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_left (hshort 1 zero_lt_one x z)
            (mul_nonneg (hω0 x) (hnonneg (u - 1) hdiff y x))
      _ = (∑ x, ω x * p (u - 1) y x) * (Real.exp 1 * C_N) := by
          rw [← Finset.sum_mul]; ring
      _ = Real.exp 1 * C_N := by rw [hmarkov (u - 1) hdiff y, one_mul]
      _ ≤ (Real.exp 1 * C_N) * (1 + u⁻¹) := by
          have hpos : 0 < Real.exp 1 * C_N := mul_pos (Real.exp_pos 1) hCN
          have hinv : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
          nlinarith

end Ordered.Thermal
end
end
