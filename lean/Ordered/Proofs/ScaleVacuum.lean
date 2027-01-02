-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-!
# Finite graph vacuum subtractions

Weighted sums in §15 of the paper.
All kernel powers in this file are entrywise. Coincident sites are included.
-/

@[expose] public section
noncomputable section

namespace Ordered.Scale

variable {ι : Type*} [Fintype ι]

def single (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

def pair (w : ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * f i j

def triple (w : ι → ℝ) (f : ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, w i * w j * w k * f i j k

section Sums

variable (w : ι → ℝ)

lemma pair_congr {f g : ι → ι → ℝ} (h : ∀ i j, f i j = g i j) :
    pair w f = pair w g := congrArg (pair w) (funext fun i => funext (h i))

lemma triple_congr {f g : ι → ι → ι → ℝ} (h : ∀ i j k, f i j k = g i j k) :
    triple w f = triple w g :=
  congrArg (triple w) (funext fun i => funext fun j => funext (h i j))

lemma pair_swap (f : ι → ι → ℝ) : pair w (fun i j => f j i) = pair w f := by
  unfold pair
  rw [Finset.sum_comm]
  simp_rw [mul_comm (w _) (w _)]

lemma triple_swap (f : ι → ι → ι → ℝ) :
    triple w (fun i j k => f i k j) = triple w f := by
  unfold triple
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma triple_cycle (f : ι → ι → ι → ℝ) :
    triple w (fun i j k => f j k i) = triple w f := by
  unfold triple
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pair_add (f g : ι → ι → ℝ) :
    pair w (fun i j => f i j + g i j) = pair w f + pair w g := by
  simp only [pair, mul_add, Finset.sum_add_distrib]

lemma pair_mul (c : ℝ) (f : ι → ι → ℝ) :
    pair w (fun i j => c * f i j) = c * pair w f := by
  unfold pair
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma triple_add (f g : ι → ι → ι → ℝ) :
    triple w (fun i j k => f i j k + g i j k) = triple w f + triple w g := by
  simp only [triple, mul_add, Finset.sum_add_distrib]

lemma triple_mul (c : ℝ) (f : ι → ι → ι → ℝ) :
    triple w (fun i j k => c * f i j k) = c * triple w f := by
  unfold triple
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pair_symm (f : ι → ι → ℝ) :
    pair w (fun i j => (f i j + f j i) / 2) = pair w f := by
  simp only [div_eq_inv_mul, pair_mul, pair_add, pair_swap]
  ring

lemma triple_symm (f : ι → ι → ι → ℝ) :
    triple w (fun i j k => (f i j k + f i k j) / 2) = triple w f := by
  simp only [div_eq_inv_mul, triple_mul, triple_add, triple_swap]
  ring

lemma triple_average (f : ι → ι → ι → ℝ) :
    triple w (fun i j k => (f i j k + f j k i + f k i j) / 3) = triple w f := by
  have h := triple_cycle w (fun i j k => f j k i)
  rw [triple_cycle w f] at h
  rw [show (fun i j k => (f i j k + f j k i + f k i j) / 3) =
    (fun i j k => (3 : ℝ)⁻¹ * (f i j k + f j k i + f k i j)) by
      funext i j k; ring, triple_mul, triple_add, triple_add, h, triple_cycle w f]
  ring

end Sums

/-- Graph volume, site coefficients and the two symmetric covariance kernels.
The finite identities do not require any positivity assumptions. -/
structure Graph (ι : Type*) where
  w : ι → ℝ
  lam : ι → ℝ
  b : ι → ℝ
  C : ι → ι → ℝ
  K : ι → ι → ℝ
  symC : ∀ i j, C j i = C i j
  symK : ∀ i j, K j i = K i j

def triangle (C : ι → ι → ℝ) (i j k : ι) := C i j ^ 2 * C j k ^ 2 * C k i ^ 2

namespace Graph

variable (g : Graph ι)

def Q (i j : ι) := g.C i j - g.K i j
def D (i : ι) := g.Q i i
def beta (i : ι) := g.b i - 6 * g.lam i * g.D i

def a₂ (i j : ι) := g.lam i ^ 2 * g.C i j ^ 4
def a₃ (i j k : ι) := g.lam i ^ 3 * triangle g.C i j k
def A₂ := pair g.w g.a₂
def A₃ := triple g.w g.a₃

def first (i : ι) := 3 * g.lam i * g.D i ^ 2 - g.b i * g.D i

def second (i j : ι) :=
  -48 * g.lam i * g.lam j * g.C i j ^ 3 * g.D i -
    g.beta i * g.beta j * g.K i j ^ 2 - 12 * g.lam i * g.lam j * g.K i j ^ 4

def third (i j k : ι) :=
  4 / 3 * g.beta i * g.beta j * g.beta k * g.K i j * g.K j k * g.K k i +
  12 * g.lam i * g.beta j * g.beta k * g.K i j ^ 2 * g.K i k ^ 2 +
  96 * g.beta i * g.lam j * g.lam k *
    (g.K i j * g.K i k * g.K j k ^ 3 - g.K i j ^ 2 * g.C j k ^ 3) +
  288 * g.lam i * g.lam j * g.lam k * triangle g.K i j k

def P := single g.w g.first
def S := pair g.w g.second
def T := triple g.w g.third
def V₀ := g.P + g.S + g.T

/-- No linear Q term survives outside the covariance increment.
The last term has at most two unbounded kernel factors. -/
def finitePair (i j : ι) :=
  6 * (g.lam i - g.lam j) ^ 2 * g.C i j ^ 4 -
  24 * g.lam i * g.lam j * g.C i j ^ 3 * (g.D i + g.D j - 2 * g.Q i j) -
  g.beta i * g.beta j * g.K i j ^ 2 -
  12 * g.lam i * g.lam j * g.Q i j ^ 2 *
    (6 * g.C i j ^ 2 - 4 * g.C i j * g.Q i j + g.Q i j ^ 2)

theorem second_subtraction : g.S + 12 * g.A₂ = pair g.w g.finitePair := by
  unfold S A₂
  rw [← pair_mul, ← pair_add, ← pair_symm]
  apply pair_congr
  intro i j
  unfold second a₂ finitePair Q
  rw [g.symC i j, g.symK i j]
  ring


/-- Expand one changed squared edge at a time, recording a gain of one Q. -/
def triangleChange (i j k : ι) :=
  -(g.Q i j * (g.K i j + g.C i j) * g.K j k ^ 2 * g.K k i ^ 2 +
    g.C i j ^ 2 * g.Q j k * (g.K j k + g.C j k) * g.K k i ^ 2 +
    g.C i j ^ 2 * g.C j k ^ 2 * g.Q k i * (g.K k i + g.C k i))

omit [Fintype ι] in
theorem triangleChange_eq (i j k : ι) :
    g.triangleChange i j k = triangle g.K i j k - triangle g.C i j k := by
  unfold triangleChange triangle Q
  ring

/-- The change of the triangle coefficient has two powers of a site difference. -/
def lambdaChange (i j k : ι) :=
  (g.lam i + g.lam j + g.lam k) / 6 *
    ((g.lam i - g.lam j) ^ 2 + (g.lam j - g.lam k) ^ 2 + (g.lam k - g.lam i) ^ 2)

omit [Fintype ι] in
theorem lambdaChange_eq (i j k : ι) : g.lambdaChange i j k =
    (g.lam i ^ 3 + g.lam j ^ 3 + g.lam k ^ 3) / 3 - g.lam i * g.lam j * g.lam k := by
  unfold lambdaChange
  ring

/-- Residual kernels after subtracting all local cube terms. In the third
summand the only cubic singularity is multiplied by a squared increment. -/
def finiteTriple (i j k : ι) :=
  4 / 3 * g.beta i * g.beta j * g.beta k * g.K i j * g.K j k * g.K k i +
  12 * g.lam i * g.beta j * g.beta k * g.K i j ^ 2 * g.K i k ^ 2 -
  48 * g.beta i * g.lam j * g.lam k * g.C j k ^ 3 * (g.K i j - g.K i k) ^ 2 -
  96 * g.beta i * g.lam j * g.lam k * g.K i j * g.K i k * g.Q j k *
    (g.C j k ^ 2 + g.C j k * g.K j k + g.K j k ^ 2) +
  288 * (g.lam i * g.lam j * g.lam k * g.triangleChange i j k -
    g.lambdaChange i j k * triangle g.C i j k)

theorem third_subtraction : g.T - 288 * g.A₃ = triple g.w g.finiteTriple := by
  unfold T A₃
  rw [← triple_symm g.w g.third, ← triple_average g.w g.a₃,
    sub_eq_add_neg, ← neg_mul, ← triple_mul, ← triple_add]
  apply triple_congr
  intro i j k
  unfold third a₃ finiteTriple
  rw [g.triangleChange_eq, g.lambdaChange_eq]
  unfold triangle Q
  simp only [g.symC j k, g.symC i k, g.symK i j, g.symK j k, g.symK i k]
  ring

def finitePart := g.P + pair g.w g.finitePair + triple g.w g.finiteTriple

theorem finitePart_eq : g.finitePart = g.V₀ + 12 * g.A₂ - 288 * g.A₃ := by
  rw [finitePart, ← g.second_subtraction, ← g.third_subtraction, V₀]
  ring

/-- Exact identity for the quantity in (vac:lemma) including any remaining
stopping error. -/
theorem subtracted_identity (F : ℝ) :
    F - 12 * g.A₂ + 288 * g.A₃ = F + g.V₀ - g.finitePart := by
  rw [g.finitePart_eq]
  ring


end Graph
end Ordered.Scale
