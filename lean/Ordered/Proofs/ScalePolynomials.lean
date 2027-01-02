-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWick
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.ENatToNat

/-!
# §§12 and 14. Averaging the two lower polynomials at arbitrary fields

Resolve the two-vertex
contractions before taking any graph limit. The cubic subtraction is exact.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Ordered.Scale

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Index j corresponds to chaos order j+1. -/
def hermite (v y : ℝ) : Fin 4 → ℝ :=
  ![y, y ^ 2 - v, y ^ 3 - 3 * v * y, y ^ 4 - 6 * v * y ^ 2 + 3 * v ^ 2]

/-- Two-factor Gaussian Hermite orthogonality, the two-vertex case of
the Wick diagram formula. It applies also when i and j coincide. -/
structure HermiteRule (μ : Measure Ω) (K : ι → ι → ℝ) (Y : ι → Ω → ℝ) : Prop where
  one : ∀ i a, HasMean μ (fun ω => hermite (K i i) (Y i ω) a) 0
  two : ∀ i j a b, HasMean μ
    (fun ω => hermite (K i i) (Y i ω) a * hermite (K j j) (Y j ω) b)
    (if a = b then (((a.val + 1).factorial : ℕ) : ℝ) * K i j ^ (a.val + 1) else 0)

namespace Graph

variable (g : Graph ι)

/-- The local averaged polynomial and its first two derivatives. -/
def localP (i : ι) (x : ℝ) :=
  g.lam i * wick (g.D i) x true + g.b i * wick (g.D i) x false

def deriv₁ (i : ι) (x : ℝ) := 4 * g.lam i * (x ^ 3 - 3 * g.D i * x) + 2 * g.b i * x

def deriv₂ (i : ι) (x : ℝ) := 12 * g.lam i * (x ^ 2 - g.D i) + 2 * g.b i

theorem localP_deriv (i : ι) (x : ℝ) : HasDerivAt (g.localP i) (g.deriv₁ i x) x := by
  unfold localP deriv₁
  simp only [wick, Bool.false_eq_true, ite_false, ite_true]
  convert (((((hasDerivAt_id' x).pow 4).sub
    (((hasDerivAt_id' x).pow 2).const_mul (6 * g.D i))).add_const
      (3 * g.D i ^ 2)).const_mul (g.lam i)).add
        ((((hasDerivAt_id' x).pow 2).sub_const (g.D i)).const_mul (g.b i)) using 1
  ring

theorem deriv₁_deriv (i : ι) (x : ℝ) : HasDerivAt (g.deriv₁ i) (g.deriv₂ i x) x := by
  unfold deriv₁ deriv₂
  convert ((((hasDerivAt_id' x).pow 3).sub ((hasDerivAt_id' x).const_mul
    (3 * g.D i))).const_mul (4 * g.lam i)).add
      ((hasDerivAt_id' x).const_mul (2 * g.b i)) using 1
  ring

def wickCoeff (i : ι) (x : ℝ) : Fin 4 → ℝ :=
  ![g.deriv₁ i x, g.deriv₂ i x / 2, 4 * g.lam i * x, g.lam i]

def fluctuation (i : ι) (x y : ℝ) :=
  ∑ a : Fin 4, g.wickCoeff i x a * hermite (g.K i i) y a

theorem translate (i : ι) (x y : ℝ) :
    g.site i (x + y) = g.localP i x + g.fluctuation i x y := by
  simp [site, localP, fluctuation, wickCoeff, hermite, Fin.sum_univ_four,
    D, Q, wick, deriv₁, deriv₂]
  ring

def contractions (i j : ι) (x y : ℝ) :=
  g.deriv₁ i x * g.deriv₁ j y * g.K i j +
  g.deriv₂ i x * g.deriv₂ j y * g.K i j ^ 2 / 2 +
  96 * g.lam i * g.lam j * x * y * g.K i j ^ 3 +
  24 * g.lam i * g.lam j * g.K i j ^ 4

theorem diagonal_sum (i j : ι) (x y : ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, (g.wickCoeff i x a * g.wickCoeff j y b) *
      (if a = b then (((a.val + 1).factorial : ℕ) : ℝ) * g.K i j ^ (a.val + 1) else 0)) =
      g.contractions i j x y := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  norm_num [Fin.sum_univ_four, wickCoeff, contractions, Nat.factorial]
  ring

variable {g} {Y : ι → Ω → ℝ}

theorem fluctuation_zero (h : HermiteRule μ g.K Y) (i : ι) (x : ℝ) :
    HasMean μ (fun ω => g.fluctuation i x (Y i ω)) 0 := by
  refine (HasMean.sum fun a => (h.one i a).mul (g.wickCoeff i x a)).congr (fun _ => rfl) ?_
  simp

theorem fluctuation_pair (h : HermiteRule μ g.K Y) (i j : ι) (x y : ℝ) :
    HasMean μ (fun ω => g.fluctuation i x (Y i ω) * g.fluctuation j y (Y j ω))
      (g.contractions i j x y) := by
  refine (HasMean.sum fun a => HasMean.sum fun b =>
    (h.two i j a b).mul (g.wickCoeff i x a * g.wickCoeff j y b)).congr
      (fun ω => ?_) (g.diagonal_sum i j x y)
  unfold fluctuation
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable [Fintype ι]

def shifted (x : ι → ℝ) (Y : ι → Ω → ℝ) (i : ι) (ω : Ω) := x i + Y i ω

def Pfield (g : Graph ι) (x : ι → ℝ) := single g.w (fun i => g.localP i (x i))

omit [MeasurableSpace Ω] in
theorem translate_U (g : Graph ι) (x : ι → ℝ) (Y : ι → Ω → ℝ) (ω : Ω) :
    g.U (shifted x Y) ω =
      g.Pfield x + single g.w (fun i => g.fluctuation i (x i) (Y i ω)) := by
  simp only [U, shifted, translate, Pfield, single, mul_add, Finset.sum_add_distrib]

variable [IsProbabilityMeasure μ]

theorem mean_shifted_U (h : HermiteRule μ g.K Y) (x : ι → ℝ) :
    HasMean μ (g.U (shifted x Y)) (g.Pfield x) := by
  refine ((HasMean.const (μ := μ) (g.Pfield x)).add (HasMean.sum fun i =>
    (fluctuation_zero h i (x i)).mul (g.w i))).congr (fun ω => (g.translate_U x Y ω).symm) ?_
  simp

theorem var_shifted_U (h : HermiteRule μ g.K Y) (x : ι → ℝ) :
    HasMean μ (fun ω => (g.U (shifted x Y) ω - ∫ z, g.U (shifted x Y) z ∂μ) ^ 2)
      (pair g.w fun i j => g.contractions i j (x i) (x j)) := by
  refine (HasMean.sum fun i => HasMean.sum fun j =>
    (fluctuation_pair h i j (x i) (x j)).mul (g.w i * g.w j)).congr (fun ω => ?_) rfl
  rw [(mean_shifted_U h x).2, translate_U, add_sub_cancel_left, pow_two, single_mul_single]
  rfl

theorem mean_shifted_W (h : HermiteRule μ g.K Y) (x : ι → ℝ) :
    HasMean μ (g.W (shifted x Y)) (pair g.w fun i j => g.wCoeff i j * (x i ^ 2 - g.D i)) := by
  have hw (i : ι) : HasMean μ (fun ω => wick (g.C i i) (x i + Y i ω) false)
      (x i ^ 2 - g.D i) := by
    refine (((HasMean.const (μ := μ) (x i ^ 2 - g.D i)).add ((h.one i 0).mul (2 * x i))).add
      (h.one i 1)).congr (fun ω => ?_) (by ring)
    simp [hermite, wick, D, Q]
    ring
  exact HasMean.sum fun i => HasMean.sum fun j =>
    ((hw i).mul (g.wCoeff i j)).mul (g.w i * g.w j)


/-- The second polynomial with its constants left in. -/
def localR (g : Graph ι) (i j : ι) (x y : ℝ) :=
  48 * g.lam i * g.lam j * (g.C i j ^ 3 * (x ^ 2 - g.D i) - g.K i j ^ 3 * x * y) -
  (g.K i j * g.deriv₁ i x * g.deriv₁ j y +
    g.K i j ^ 2 / 2 * g.deriv₂ i x * g.deriv₂ j y) / 2 -
  12 * g.lam i * g.lam j * g.K i j ^ 4

def Rfield (g : Graph ι) (x : ι → ℝ) :=
  pair g.w fun i j => g.localR i j (x i) (x j)

/-- (sc:R), as the translated expectation minus half the variance. -/
theorem Rfield_eq (h : HermiteRule μ g.K Y) (x : ι → ℝ) :
    g.Rfield x = (∫ ω, g.W (shifted x Y) ω ∂μ) -
      (∫ ω, (g.U (shifted x Y) ω - ∫ z, g.U (shifted x Y) z ∂μ) ^ 2 ∂μ) / 2 := by
  rw [(mean_shifted_W h x).2, (var_shifted_U h x).2, div_eq_inv_mul, sub_eq_add_neg,
    ← neg_mul, ← pair_mul, ← pair_add]
  apply pair_congr
  intro i j
  unfold localR wCoeff contractions
  ring

lemma Pfield_zero (g : Graph ι) : g.Pfield 0 = g.P := by
  unfold Pfield P single
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [localP, first, wick]
  ring

lemma Rfield_zero (g : Graph ι) : g.Rfield 0 = g.S := by
  apply pair_congr
  intro i j
  simp [localR, second, deriv₁, deriv₂, beta]
  ring

/-- The nonlocal term is the sum of the integrable row difference
and the symmetrized increment form used in §14. -/
theorem cubic_symmetrization (g : Graph ι) (x : ι → ℝ) :
    pair g.w (fun i j => g.lam i * g.lam j *
      (g.C i j ^ 3 * x i ^ 2 - g.K i j ^ 3 * x i * x j)) =
    pair g.w (fun i j => g.lam i * g.lam j *
      ((g.C i j ^ 3 - g.K i j ^ 3) * x i ^ 2 + g.K i j ^ 3 * (x i - x j) ^ 2 / 2)) := by
  conv_lhs => rw [← pair_symm]
  conv_rhs => rw [← pair_symm]
  apply pair_congr
  intro i j
  rw [g.symC i j, g.symK i j]
  ring


end Graph
end Ordered.Scale
