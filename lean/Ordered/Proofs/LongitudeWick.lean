-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFree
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
public import Mathlib.RingTheory.PiTensorProduct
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Line Wick ordering and the mass-one reference measure -/

open MeasureTheory

def wick₂ (v x : ℝ) := x ^ 2 - v
def wick₄ (v x : ℝ) := x ^ 4 - 6 * v * x ^ 2 + 3 * v ^ 2

def mass (L v J d : ℝ) := 1 - 12 * L * v + 96 * L * J + d
def quadratic (L J d : ℝ) := 48 * L * J + d / 2
def site (L v J d x : ℝ) := L * wick₄ v x + quadratic L J d * wick₂ v x
def bare (L r x : ℝ) := L * x ^ 4 + (r - 1) * x ^ 2 / 2

theorem wick₂_change (v a x : ℝ) : wick₂ v x = wick₂ (v + a) x + a := by
  unfold wick₂
  ring

theorem wick₄_change (v a x : ℝ) :
    wick₄ v x = wick₄ (v + a) x + 6 * a * wick₂ (v + a) x + 3 * a ^ 2 := by
  unfold wick₄ wick₂
  ring

/-- Switch to periodic Wick ordering with image variance `a`. -/
theorem site_change (L v J d a x : ℝ) :
    site L v J d x = L * wick₄ (v + a) x +
      (quadratic L J d + 6 * L * a) * wick₂ (v + a) x +
      (3 * L * a ^ 2 + quadratic L J d * a) := by
  unfold site
  rw [wick₄_change v a, wick₂_change v a]
  ring

theorem site_zero (L v J d : ℝ) : site L v J d 0 = 3 * L * v ^ 2 - quadratic L J d * v := by
  unfold site wick₄ wick₂
  ring

theorem mass_match (L v J d x : ℝ) :
    site L v J d x = bare L (mass L v J d) x + site L v J d 0 := by
  unfold site bare mass quadratic wick₂ wick₄
  ring

theorem mass_difference (L v v' J J' d : ℝ) :
    mass L v J d - mass L v' J' d = -12 * L * (v - v') + 96 * L * (J - J') := by
  unfold mass
  ring

theorem mass_difference_bound {L v v' J J' d A B : ℝ} (hL : 0 ≤ L)
    (hv : |v - v'| ≤ A) (hJ : |J - J'| ≤ B) :
    |mass L v J d - mass L v' J' d| ≤ 12 * L * A + 96 * L * B := by
  rw [mass_difference]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (96 * L), abs_of_nonpos (by linarith : -12 * L ≤ 0),
    abs_of_nonneg (by positivity : 0 ≤ 96 * L)]
  linarith [mul_le_mul_of_nonneg_left hv hL, mul_le_mul_of_nonneg_left hJ hL]

/-- A lower bound uniform in the field, with the variance dependence explicit. -/
theorem site_lower {L : ℝ} (hL : 0 < L) (v J d x : ℝ) :
    -(10 * L * v ^ 2 + (quadratic L J d) ^ 2 / (2 * L)) ≤ site L v J d x := by
  let u := wick₂ v x
  let q := quadratic L J d
  have h : site L v J d x = L * (u ^ 2 - 4 * v * u - 2 * v ^ 2) + q * u := by
    unfold site u q wick₄ wick₂
    ring
  rw [h]
  change -(10 * L * v ^ 2 + q ^ 2 / (2 * L)) ≤ _
  field_simp
  linarith [sq_nonneg (L * u - 4 * L * v), sq_nonneg (L * u + q)]

theorem site_lower_uniform {L v J d a A B K l : ℝ} (ha : 0 < a) (hL : a ≤ L) (hu : L ≤ A)
    (hv : |v| ≤ K * l) (hq : |quadratic L J d| ≤ B) (hl : 1 ≤ l) (x : ℝ) :
    -(10 * A * K ^ 2 + B ^ 2 / (2 * a)) * l ^ 2 ≤ site L v J d x := by
  refine le_trans ?_ (site_lower (ha.trans_le hL) v J d x)
  have h₁ : L * v ^ 2 ≤ A * (K * l) ^ 2 := by
    rw [← sq_abs v]
    exact mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) hv _) (sq_nonneg _) (by linarith)
  have h₂ : (quadratic L J d) ^ 2 / (2 * L) ≤ B ^ 2 / (2 * a) := by
    rw [← sq_abs (quadratic L J d)]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity)
      (by linarith)
  linarith [le_mul_of_one_le_right (by positivity : 0 ≤ B ^ 2 / (2 * a))
    (show 1 ≤ l ^ 2 by nlinarith)]

/-- Fixed spatial slice data. The site index can be the product of rings
and longitudes. Weights here exclude the time spacing. -/
structure Slice (ι : Type*) where
  weight : ι → ℝ
  L : ι → ℝ
  v : ι → ℝ
  J : ι → ℝ
  d : ι → ℝ

namespace Slice

variable {ι : Type*} [Fintype ι] (S : Slice ι) {N : ℕ}

def shift (e : ℝ) := e * ∑ i, S.weight i * site (S.L i) (S.v i) (S.J i) (S.d i) 0

def wickAction (e : ℝ) (X : Fin N → ι → ℝ) :=
  ∑ t, e * ∑ i, S.weight i * site (S.L i) (S.v i) (S.J i) (S.d i) (X t i)

def bareAction (e : ℝ) (X : Fin N → ι → ℝ) :=
  ∑ t, e * ∑ i, S.weight i *
    bare (S.L i) (mass (S.L i) (S.v i) (S.J i) (S.d i)) (X t i)

theorem wickAction_eq (e : ℝ) (X : Fin N → ι → ℝ) :
    S.wickAction e X = S.bareAction e X + N * S.shift e := by
  unfold wickAction bareAction shift
  simp_rw [mass_match _ _ _ _ (X _ _), mul_add, sum_add_distrib, mul_add, sum_add_distrib]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem wickAction_lower {e a A B K l : ℝ} (he : 0 ≤ e)
    (hweight : ∀ i, 0 ≤ S.weight i) (ha : 0 < a) (hL : ∀ i, S.L i ∈ Set.Icc a A)
    (hv : ∀ i, |S.v i| ≤ K * l) (hq : ∀ i, |quadratic (S.L i) (S.J i) (S.d i)| ≤ B)
    (hl : 1 ≤ l) (X : Fin N → ι → ℝ) :
    -((N * e) * (∑ i, S.weight i) * (10 * A * K ^ 2 + B ^ 2 / (2 * a))) * l ^ 2 ≤
      S.wickAction e X := by
  have h := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (site_lower_uniform ha (hL i).1 (hL i).2 (hv i) (hq i) hl (X t i)) (hweight i)) he
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at h
  unfold wickAction
  linarith

/-- Exact normalization even if the spatial weights and line counterterms
depend on the mesh. The same slice must be used at both periods. -/
theorem bare_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e : ℝ) (X : Ω → Fin N → ι → ℝ) :
    (∫ z, exp (-S.bareAction e (X z)) ∂μ) = exp (S.shift e) ^ N *
      ∫ z, exp (-S.wickAction e (X z)) ∂μ := by
  rw [← exp_natCast_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [wickAction_eq, ← exp_add]
    congr 1
    ring

end Slice

end Ordered.Longitude
