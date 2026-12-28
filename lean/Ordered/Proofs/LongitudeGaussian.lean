-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeWick
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Wick covariance from the laws of Gaussian linear combinations

A pair may be singular. Its law is specified by the one-dimensional
laws of all linear combinations, including their covariance parameter.
Mixed moments follow by polarizing ordinary real Gaussian moments.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrability is included so that linearity of the integral always applies. -/
structure Mean (μ : Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop where
  integrable : Integrable X μ
  value : (∫ z, X z ∂μ) = m

namespace Mean

variable {X Y : Ω → ℝ} {a b : ℝ}

theorem congr (h : Mean μ X a) (hf : ∀ z, X z = Y z) (ha : a = b) : Mean μ Y b :=
  (funext hf : X = Y) ▸ ha ▸ h

theorem add (h : Mean μ X a) (k : Mean μ Y b) : Mean μ (fun z => X z + Y z) (a + b) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable, h.value, k.value]⟩

theorem sub (h : Mean μ X a) (k : Mean μ Y b) : Mean μ (fun z => X z - Y z) (a - b) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.integrable k.integrable, h.value, k.value]⟩

theorem scale (h : Mean μ X a) (t : ℝ) : Mean μ (fun z => t * X z) (t * a) :=
  ⟨h.integrable.const_mul _, by rw [integral_const_mul, h.value]⟩

theorem const [IsProbabilityMeasure μ] (a : ℝ) : Mean μ (fun _ => a) a :=
  ⟨integrable_const _, by simp⟩

theorem sum {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ} {m : ι → ℝ}
    (h : ∀ i, Mean μ (Z i) (m i)) : Mean μ (fun z => ∑ i, Z i z) (∑ i, m i) := by
  have hi := fun i (_ : i ∈ univ) => (h i).integrable
  exact ⟨integrable_finsetSum _ hi, by
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl fun i _ => (h i).value⟩

end Mean

private def generator (a t : ℝ) := exp (a * t ^ 2 / 2)

private theorem gaussian_recurrence (a : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (generator a) 0 =
      a * ((n+1 : ℕ) * iteratedDeriv n (generator a) 0) := by
  have hd : deriv (generator a) = fun t => a * (t * generator a t) := by
    ext t
    unfold generator
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
      DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
      Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (f := fun t : ℝ => t) (g := generator a)
      (by fun_prop) (by unfold generator; fun_prop), sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]

def gaussMoment (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => a * ((n+1 : ℕ) * gaussMoment a n)

private theorem generator_moment (a : ℝ) (n : ℕ) :
    iteratedDeriv n (generator a) 0 = gaussMoment a n := by
  match n with
  | 0 => simp [generator, gaussMoment]
  | 1 =>
    rw [iteratedDeriv_one, gaussMoment]
    unfold generator
    rw [_root_.deriv_exp (by fun_prop)]
    simp [deriv_div_const, deriv_fun_mul, deriv_fun_pow]
  | n+2 => rw [gaussian_recurrence, gaussMoment, generator_moment a n]

theorem gaussian_moment {X : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw X (gaussianReal 0 v) μ) (n : ℕ) :
    Mean μ (fun z => X z ^ n) (gaussMoment v n) := by
  have hi := integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
    (μ := gaussianReal 0 v) (by simp) n
  refine ⟨h.integrable_comp hi, (h.integral_comp hi.aestronglyMeasurable).trans ?_⟩
  have he := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) n
  rw [mgf_fun_id_gaussianReal] at he
  simp only [zero_mul, zero_add, Pi.pow_apply] at he
  exact he.symm.trans (generator_moment v n)

/-- For coordinates `X,Y`, variances `a,b` and cross covariance `c`. -/
def GaussianPair (μ : Measure Ω) (X Y : Ω → ℝ) (a b c : ℝ) : Prop :=
  ∀ r s : ℝ, ∃ v : ℝ≥0, (v : ℝ) = r ^ 2 * a + 2 * r * s * c + s ^ 2 * b ∧
    HasLaw (fun z => r * X z + s * Y z) (gaussianReal 0 v) μ

namespace GaussianPair

variable {X Y : Ω → ℝ} {a b c : ℝ} (h : GaussianPair μ X Y a b c)

include h

theorem symm : GaussianPair μ Y X b a c := by
  intro r s
  obtain ⟨v,hv,hl⟩ := h s r
  exact ⟨v, by rw [hv]; ring, by simpa [add_comm] using hl⟩

theorem moment (r s : ℝ) (n : ℕ) :
    Mean μ (fun z => (r * X z + s * Y z) ^ n)
      (gaussMoment (r ^ 2 * a + 2 * r * s * c + s ^ 2 * b) n) := by
  obtain ⟨v,hv,hl⟩ := h r s
  rw [← hv]
  exact gaussian_moment hl n

theorem left (n : ℕ) : Mean μ (fun z => X z ^ n) (gaussMoment a n) := by
  simpa using h.moment 1 0 n

theorem right (n : ℕ) : Mean μ (fun z => Y z ^ n) (gaussMoment b n) := h.symm.left n

private theorem even_part (n : ℕ) (r : ℝ) :
    Mean μ (fun z => (r * X z + Y z) ^ n + (r * X z - Y z) ^ n -
      2 * r ^ n * X z ^ n - 2 * Y z ^ n)
      (gaussMoment (r ^ 2 * a + 2 * r * c + b) n +
        gaussMoment (r ^ 2 * a - 2 * r * c + b) n -
        2 * r ^ n * gaussMoment a n - 2 * gaussMoment b n) := by
  have ht := (((h.moment r 1 n).add (h.moment r (-1) n)).sub
    ((h.left n).scale (2 * r ^ n))).sub ((h.right n).scale 2)
  simpa [sub_eq_add_neg, mul_neg] using ht

theorem mixed₂₂ : Mean μ (fun z => X z ^ 2 * Y z ^ 2) (a * b + 2 * c ^ 2) := by
  refine ((h.even_part 4 1).scale (1/12)).congr (fun z => by ring) ?_
  norm_num [gaussMoment]
  ring

theorem mixed₄₂ : Mean μ (fun z => X z ^ 4 * Y z ^ 2) (3 * a ^ 2 * b + 12 * a * c ^ 2) := by
  refine (((h.even_part 6 2).sub ((h.even_part 6 1).scale 4)).scale (1/360)).congr
    (fun z => by ring) ?_
  norm_num [gaussMoment]
  ring

theorem mixed₂₄ : Mean μ (fun z => X z ^ 2 * Y z ^ 4) (3 * a * b ^ 2 + 12 * b * c ^ 2) := by
  exact h.symm.mixed₄₂.congr (fun z => mul_comm _ _) (by ring)

set_option maxHeartbeats 800000 in
theorem mixed₄₄ : Mean μ (fun z => X z ^ 4 * Y z ^ 4)
    (9 * a ^ 2 * b ^ 2 + 72 * a * b * c ^ 2 + 24 * c ^ 4) := by
  refine (((((h.even_part 8 1).scale 68).sub (h.even_part 8 2)).sub
    (h.symm.even_part 8 2)).scale (1/5040)).congr (fun z => by ring) ?_
  norm_num [gaussMoment]
  ring

variable [IsProbabilityMeasure μ]

theorem mean₂ : Mean μ (fun z => wick₂ a (X z)) 0 := by
  refine ((h.left 2).sub (Mean.const a)).congr (fun _ => rfl) ?_
  simp [gaussMoment]

theorem mean₄ : Mean μ (fun z => wick₄ a (X z)) 0 := by
  refine (((h.left 4).sub ((h.left 2).scale (6*a))).add
    (Mean.const (3 * a ^ 2))).congr (fun _ => rfl) ?_
  norm_num [gaussMoment]
  ring

theorem wick₂₂ : Mean μ (fun z => wick₂ a (X z) * wick₂ b (Y z)) (2 * c ^ 2) := by
  refine (((h.mixed₂₂.sub ((h.left 2).scale b)).sub ((h.right 2).scale a)).add
    (Mean.const (a*b))).congr (fun _ => by unfold wick₂; ring) ?_
  simp [gaussMoment]
  ring

theorem wick₄₂ : Mean μ (fun z => wick₄ a (X z) * wick₂ b (Y z)) 0 := by
  refine (((h.mixed₄₂.sub (h.mixed₂₂.scale (6*a))).add
    ((h.right 2).scale (3*a^2))).sub (h.mean₄.scale b)).congr
    (fun _ => by unfold wick₂ wick₄; ring) ?_
  norm_num [gaussMoment]
  ring

theorem wick₂₄ : Mean μ (fun z => wick₂ a (X z) * wick₄ b (Y z)) 0 :=
  h.symm.wick₄₂.congr (fun _ => mul_comm _ _) rfl

theorem wick₄₄ : Mean μ (fun z => wick₄ a (X z) * wick₄ b (Y z)) (24 * c ^ 4) := by
  refine ((((h.mixed₄₄.sub (h.mixed₂₄.scale (6*a))).add
    ((h.right 4).scale (3*a^2))).sub (h.wick₄₂.scale (6*b))).add
    (h.mean₄.scale (-3*b^2))).congr (fun _ => by unfold wick₄ wick₂; ring) ?_
  norm_num [gaussMoment]
  ring

/-- Cross covariance in the periodic law with possibly different line subtractions. -/
theorem site_covariance (L v J d L' v' J' d' : ℝ) :
    Mean μ (fun z =>
      (site L v J d (X z) - (3 * L * (a-v)^2 + quadratic L J d * (a-v))) *
      (site L' v' J' d' (Y z) - (3 * L' * (b-v')^2 + quadratic L' J' d' * (b-v'))))
      (24 * L * L' * c ^ 4 +
        2 * (quadratic L J d + 6*L*(a-v)) * (quadratic L' J' d' + 6*L'*(b-v')) * c ^ 2) := by
  let u := quadratic L J d + 6*L*(a-v)
  let t := quadratic L' J' d' + 6*L'*(b-v')
  refine ((((h.wick₄₄.scale (L*L')).add (h.wick₄₂.scale (L*t))).add
    (h.wick₂₄.scale (u*L'))).add (h.wick₂₂.scale (u*t))).congr (fun z => ?_) ?_
  · rw [site_change L v J d (a-v), site_change L' v' J' d' (b-v'),
      add_sub_cancel, add_sub_cancel]
    unfold u t
    ring
  · unfold u t
    ring

end GaussianPair

/-! ## Variance of nested cutoffs

The low cutoff covariance is used both for the low field and as the
cross covariance of the high and low fields. The quadrature weights
may include a ring coefficient, time step and angular mesh.
-/

variable {ι : Type*} [Fintype ι]

def WickSum (four : Bool) (w : ι → ℝ) (K : ι → ι → ℝ) (X : ι → Ω → ℝ) (z : Ω) :=
  ∑ i, w i * (if four then wick₄ else wick₂) (K i i) (X i z)

def contraction (four : Bool) (c : ℝ) := if four then 24 * c ^ 4 else 2 * c ^ 2

def pairSum (four : Bool) (w : ι → ℝ) (K : ι → ι → ℝ) :=
  ∑ i, ∑ j, (w i * w j) * contraction four (K i j)

variable {X Y : ι → Ω → ℝ} {K T U : ι → ι → ℝ} [IsProbabilityMeasure μ]

theorem wickSum_product (four : Bool) (w : ι → ℝ)
    (h : ∀ i j, GaussianPair μ (X i) (Y j) (K i i) (T j j) (U i j)) :
    Mean μ (fun z => WickSum four w K X z * WickSum four w T Y z) (pairSum four w U) := by
  unfold WickSum pairSum
  simp_rw [sum_mul, mul_sum]
  refine Mean.sum fun i => Mean.sum fun j => ?_
  cases four
  · exact ((h i j).wick₂₂.scale (w i * w j)).congr (fun _ => by simp; ring) rfl
  · exact ((h i j).wick₄₄.scale (w i * w j)).congr (fun _ => by simp; ring) rfl

theorem nested_wick_variance (four : Bool) (w : ι → ℝ)
    (hX : ∀ i j, GaussianPair μ (X i) (X j) (K i i) (K j j) (K i j))
    (hY : ∀ i j, GaussianPair μ (Y i) (Y j) (T i i) (T j j) (T i j))
    (hXY : ∀ i j, GaussianPair μ (X i) (Y j) (K i i) (T j j) (T i j)) :
    Mean μ (fun z => (WickSum four w K X z - WickSum four w T Y z) ^ 2)
      (pairSum four w K - pairSum four w T) := by
  exact (((wickSum_product four w hX).add (wickSum_product four w hY)).sub
    ((wickSum_product four w hXY).scale 2)).congr (fun _ => by ring) (by ring)

/-! ## Deterministic covariance estimate for the nested variance -/

def degree (four : Bool) : ℕ := if four then 3 else 1

private theorem pow₄_lipschitz (x y : ℝ) :
    |x ^ 4 - y ^ 4| ≤ 2 * |x - y| * (|x| ^ 3 + |y| ^ 3) := by
  rw [show x ^ 4 - y ^ 4 = (x-y) * (x+y) * (x^2+y^2) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
  have h : |x+y| * (x^2+y^2) ≤ 2 * (|x|^3 + |y|^3) := by
    refine (mul_le_mul_of_nonneg_right (abs_add_le x y) (by positivity : 0 ≤ x^2+y^2)).trans ?_
    rw [← sq_abs x, ← sq_abs y]
    linarith [mul_nonneg (sq_nonneg (|x|-|y|)) (add_nonneg (abs_nonneg x) (abs_nonneg y))]
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))]

theorem contraction_bound (four : Bool) (x y : ℝ) :
    |contraction four x - contraction four y| ≤
      48 * |x - y| * (|x| ^ degree four + |y| ^ degree four) := by
  cases four
  · simp only [contraction, degree, Bool.false_eq_true, ↓reduceIte, pow_one]
    rw [show 2 * x ^ 2 - 2 * y ^ 2 = 2 * (x-y) * (x+y) by ring,
      abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
    gcongr
    · norm_num
    · exact abs_add_le _ _
  · simp only [contraction, degree, ↓reduceIte]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 24)]
    linarith [pow₄_lipschitz x y]

/-- Weighted sum of powers over pairs. -/
def pairNormSq (w : ι → ℝ) (K : ι → ι → ℝ) (p : ℕ) :=
  ∑ i, ∑ j, (w i * w j) * |K i j| ^ (2*p)

private theorem pair_cauchy {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (D K : ι → ι → ℝ) (p : ℕ) :
    (∑ i, ∑ j, (w i * w j) * |D i j| * |K i j| ^ p) ≤
      √(pairNormSq w D 1) * √(pairNormSq w K p) := by
  let a (q : ι × ι) := √(w q.1 * w q.2) * |D q.1 q.2|
  let b (q : ι × ι) := √(w q.1 * w q.2) * |K q.1 q.2| ^ p
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ a b
  have ha (q : ι × ι) : a q ^ 2 = w q.1 * w q.2 * |D q.1 q.2| ^ (2*1) := by
    unfold a
    rw [mul_pow, sq_sqrt (mul_nonneg (hw _) (hw _)), mul_one]
  have hb (q : ι × ι) : b q ^ 2 = w q.1 * w q.2 * |K q.1 q.2| ^ (2*p) := by
    unfold b
    rw [mul_pow, sq_sqrt (mul_nonneg (hw _) (hw _)), ← pow_mul, Nat.mul_comm]
  have hc (q : ι × ι) : a q * b q =
      (w q.1 * w q.2) * |D q.1 q.2| * |K q.1 q.2| ^ p := by
    unfold a b
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (mul_nonneg (hw _) (hw _)), ← mul_assoc]
  simp_rw [hc, ha, hb, Fintype.sum_prod_type] at h
  exact h

theorem pairSum_bound (four : Bool) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (K T : ι → ι → ℝ) :
    pairSum four w K - pairSum four w T ≤
      48 * √(pairNormSq w (K-T) 1) *
        (√(pairNormSq w K (degree four)) + √(pairNormSq w T (degree four))) := by
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    show w i * w j * contraction four (K i j) - w i * w j * contraction four (T i j) ≤
      48 * (w i * w j * |(K-T) i j| * |K i j| ^ degree four) +
      48 * (w i * w j * |(K-T) i j| * |T i j| ^ degree four) by
        rw [← mul_sub]
        apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (contraction_bound four _ _)) (mul_nonneg (hw i) (hw j)))
        simp only [Pi.sub_apply]
        exact le_of_eq (by ring)
  simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hs
  unfold pairSum
  linarith [pair_cauchy hw (K-T) K (degree four), pair_cauchy hw (K-T) T (degree four)]

/-- With the angular L² tail `δ` and the uniform L⁶ (or L²) bound
in the displayed powers, this is the variance estimate before taking
the square root and applying Gaussian hypercontractivity. -/
theorem nested_wick_bound (four : Bool) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hX : ∀ i j, GaussianPair μ (X i) (X j) (K i i) (K j j) (K i j))
    (hY : ∀ i j, GaussianPair μ (Y i) (Y j) (T i i) (T j j) (T i j))
    (hXY : ∀ i j, GaussianPair μ (X i) (Y j) (K i i) (T j j) (T i j))
    {δ B : ℝ} (hδ : √(pairNormSq w (K-T) 1) ≤ δ)
    (hK : √(pairNormSq w K (degree four)) ≤ B)
    (hT : √(pairNormSq w T (degree four)) ≤ B) :
    (∫ z, (WickSum four w K X z - WickSum four w T Y z) ^ 2 ∂μ) ≤ 96 * δ * B := by
  rw [(nested_wick_variance four w hX hY hXY).value]
  refine (pairSum_bound four hw K T).trans ?_
  have hδ' := (sqrt_nonneg _).trans hδ
  calc
    _ ≤ 48 * δ * (B+B) := by gcongr
    _ = _ := by ring

end Ordered.Longitude
