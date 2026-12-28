-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVacuum
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

/-!
# Wick contractions at the zero field

Derivation of the three
cumulants in §15 from the Gaussian diagram formula, including the W terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Ordered.Scale

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def HasMean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ ∫ ω, f ω ∂μ = a

namespace HasMean

variable {f g : Ω → ℝ} {a b : ℝ}

lemma add (hf : HasMean μ f a) (hg : HasMean μ g b) :
    HasMean μ (fun ω => f ω + g ω) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma mul (hf : HasMean μ f a) (c : ℝ) :
    HasMean μ (fun ω => c * f ω) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

lemma sum [Fintype ι] {F : ι → Ω → ℝ} {A : ι → ℝ}
    (h : ∀ i, HasMean μ (F i) (A i)) :
    HasMean μ (fun ω => ∑ i, F i ω) (∑ i, A i) := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (F i) μ := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, by
    rw [integral_finsetSum _ hi]; exact Finset.sum_congr rfl fun i _ => (h i).2⟩

lemma congr (hf : HasMean μ f a) (h : ∀ ω, f ω = g ω) (he : a = b) : HasMean μ g b :=
  (funext h ▸ he ▸ hf : HasMean μ g b)

end HasMean

/-- False labels degree 2 and true labels degree 4. -/
def degree (d : Bool) : ℕ := if d then 4 else 2

def wick (v x : ℝ) (d : Bool) :=
  if d then x ^ 4 - 6 * v * x ^ 2 + 3 * v ^ 2 else x ^ 2 - v

def lines (r s t : ℕ) : ℕ := (r + s - t) / 2

def multiplicity (r s t : ℕ) : ℝ :=
  ((r.factorial : ℝ) * s.factorial * t.factorial) /
    ((lines r s t).factorial * (lines s t r).factorial * ((lines t r s).factorial : ℝ))

def diagram (r s t : ℕ) (x y z : ℝ) :=
  multiplicity r s t * x ^ lines r s t * y ^ lines s t r * z ^ lines t r s

/-- Textbook Gaussian input (Wick diagram formula for homogeneous Wick
products, as in Janson, *Gaussian Hilbert Spaces*). Only degrees 2 and 4 are
used. For these degrees every triple has even total and satisfies the triangle
inequalities. The sites need not be distinct. No cumulants of U or W are inputs. -/
structure WickRule (μ : Measure Ω) (K : ι → ι → ℝ) (Y : ι → Ω → ℝ) : Prop where
  one : ∀ i d, HasMean μ (fun ω => wick (K i i) (Y i ω) d) 0
  two : ∀ i j d e, HasMean μ
    (fun ω => wick (K i i) (Y i ω) d * wick (K j j) (Y j ω) e)
    (if d = e then ((degree d).factorial : ℝ) * K i j ^ degree d else 0)
  three : ∀ i j k d e f, HasMean μ
    (fun ω => wick (K i i) (Y i ω) d * wick (K j j) (Y j ω) e * wick (K k k) (Y k ω) f)
    (diagram (degree d) (degree e) (degree f) (K i j) (K j k) (K k i))

namespace Graph

variable (g : Graph ι)

def site (i : ι) (x : ℝ) :=
  g.lam i * wick (g.C i i) x true + g.b i * wick (g.C i i) x false

def centered (i : ι) (x : ℝ) :=
  g.beta i * wick (g.K i i) x false + g.lam i * wick (g.K i i) x true

theorem site_eq (i : ι) (x : ℝ) : g.site i x = g.first i + g.centered i x := by
  simp only [site, first, centered, beta, D, Q, wick, Bool.false_eq_true, ite_false, ite_true]
  ring

def wCoeff (i j : ι) := 48 * g.lam i * g.lam j * g.C i j ^ 3

def wMean (i j : ι) := -(g.wCoeff i j * g.D i)

theorem wSite_eq (i j : ι) (x : ℝ) :
    g.wCoeff i j * wick (g.C i i) x false =
      g.wMean i j + g.wCoeff i j * wick (g.K i i) x false := by
  simp only [wMean, D, Q, wick, Bool.false_eq_true, ite_false]
  ring

def twoSite (i j : ι) :=
  2 * g.beta i * g.beta j * g.K i j ^ 2 + 24 * g.lam i * g.lam j * g.K i j ^ 4

def mixed (i j k : ι) := 96 * g.beta i * g.lam j * g.lam k * g.K i j ^ 2 * g.C j k ^ 3

def unmixed (i j k : ι) :=
  4 / 3 * g.beta i * g.beta j * g.beta k * g.K i j * g.K j k * g.K k i +
  288 * g.lam i * g.lam j * g.lam k * triangle g.K i j k

def permuted (i j k : ι) :=
  12 * g.lam i * g.beta j * g.beta k * g.K i j ^ 2 * g.K i k ^ 2 +
  96 * g.beta i * g.lam j * g.lam k * g.K i j * g.K i k * g.K j k ^ 3

def threeSite (i j k : ι) :=
  6 * (g.unmixed i j k + (g.permuted i j k + g.permuted j k i + g.permuted k i j) / 3)

variable {g} {Y : ι → Ω → ℝ}

theorem centered_zero (h : WickRule μ g.K Y) (i : ι) :
    HasMean μ (fun ω => g.centered i (Y i ω)) 0 := by
  simpa [centered] using ((h.one i false).mul (g.beta i)).add ((h.one i true).mul (g.lam i))

theorem centered_two (h : WickRule μ g.K Y) (i j : ι) :
    HasMean μ (fun ω => g.centered i (Y i ω) * g.centered j (Y j ω)) (g.twoSite i j) := by
  have h1 := ((h.two i j false false).mul (g.beta i * g.beta j)).add
    ((h.two i j true false).mul (g.lam i * g.beta j))
  have h2 := ((h.two i j false true).mul (g.beta i * g.lam j)).add
    ((h.two i j true true).mul (g.lam i * g.lam j))
  refine (h1.add h2).congr (fun ω => ?_) ?_
  · unfold centered
    ring
  · norm_num [twoSite, degree, Nat.factorial]
    ring

theorem centered_mixed (h : WickRule μ g.K Y) (i j k : ι) :
    HasMean μ (fun ω => g.centered i (Y i ω) *
      (g.wCoeff j k * wick (g.K j j) (Y j ω) false)) (g.mixed i j k) := by
  refine (((h.two i j false false).mul (g.beta i * g.wCoeff j k)).add
    ((h.two i j true false).mul (g.lam i * g.wCoeff j k))).congr (fun ω => ?_) ?_
  · unfold centered
    ring
  · norm_num [mixed, degree, Nat.factorial, wCoeff]
    ring

/-- The eight labelings give the four positive coefficients after cyclic
averaging. The line counts and factorial ratios are evaluated here. -/
theorem centered_three (h : WickRule μ g.K Y) (i j k : ι) :
    HasMean μ (fun ω => g.centered i (Y i ω) * g.centered j (Y j ω) *
      g.centered k (Y k ω)) (g.threeSite i j k) := by
  have h1 := ((h.three i j k false false false).mul (g.beta i * g.beta j * g.beta k)).add
    ((h.three i j k true false false).mul (g.lam i * g.beta j * g.beta k))
  have h2 := ((h.three i j k false true false).mul (g.beta i * g.lam j * g.beta k)).add
    ((h.three i j k false false true).mul (g.beta i * g.beta j * g.lam k))
  have h3 := ((h.three i j k false true true).mul (g.beta i * g.lam j * g.lam k)).add
    ((h.three i j k true false true).mul (g.lam i * g.beta j * g.lam k))
  have h4 := ((h.three i j k true true false).mul (g.lam i * g.lam j * g.beta k)).add
    ((h.three i j k true true true).mul (g.lam i * g.lam j * g.lam k))
  refine ((h1.add h2).add (h3.add h4)).congr (fun ω => ?_) ?_
  · unfold centered
    ring
  · norm_num [threeSite, unmixed, permuted, triangle, diagram, degree, multiplicity,
      lines, Nat.factorial, g.symK i j, g.symK i k, g.symK j k]
    ring


section Cumulants

variable [Fintype ι]

theorem single_mul_single (w f h : ι → ℝ) :
    single w f * single w h = pair w (fun i j => f i * h j) := by
  unfold single pair
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem single_mul_pair (w f : ι → ℝ) (h : ι → ι → ℝ) :
    single w f * pair w h = triple w (fun i j k => f i * h j k) := by
  unfold single pair triple
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem single_cube (w f : ι → ℝ) :
    single w f ^ 3 = triple w (fun i j k => f i * f j * f k) := by
  rw [pow_succ', pow_two, single_mul_single, single_mul_pair]
  apply triple_congr
  intro i j k
  ring

variable (g) (Y)

def U (ω : Ω) := single g.w (fun i => g.site i (Y i ω))
def W (ω : Ω) := pair g.w (fun i j => g.wCoeff i j * wick (g.C i i) (Y i ω) false)

omit [MeasurableSpace Ω] in
theorem U_eq (ω : Ω) :
    g.U Y ω = g.P + single g.w (fun i => g.centered i (Y i ω)) := by
  simp only [U, P, single, site_eq, mul_add, Finset.sum_add_distrib]

omit [MeasurableSpace Ω] in
theorem W_eq (ω : Ω) :
    g.W Y ω = pair g.w g.wMean +
      pair g.w (fun i j => g.wCoeff i j * wick (g.K i i) (Y i ω) false) := by
  unfold W
  simp_rw [g.wSite_eq]
  rw [pair_add]

variable {g Y}

theorem mean_U [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) :
    HasMean μ (g.U Y) g.P := by
  have hc : HasMean μ (fun _ => g.P) g.P := ⟨integrable_const _, by simp⟩
  refine (hc.add (HasMean.sum fun i => (centered_zero h i).mul (g.w i))).congr
    (fun ω => (g.U_eq Y ω).symm) ?_
  simp

theorem mean_W [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) :
    HasMean μ (g.W Y) (pair g.w g.wMean) := by
  have hc : HasMean μ (fun _ => pair g.w g.wMean) (pair g.w g.wMean) :=
    ⟨integrable_const _, by simp⟩
  refine (hc.add (HasMean.sum fun i => HasMean.sum fun j =>
    ((h.one i false).mul (g.wCoeff i j)).mul (g.w i * g.w j))).congr
    (fun ω => (g.W_eq Y ω).symm) ?_
  simp

theorem var_U [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) :
    HasMean μ (fun ω => (g.U Y ω - ∫ x, g.U Y x ∂μ) ^ 2) (pair g.w g.twoSite) := by
  refine (HasMean.sum fun i => HasMean.sum fun j =>
    (centered_two h i j).mul (g.w i * g.w j)).congr (fun ω => ?_) rfl
  rw [(mean_U h).2, U_eq, add_sub_cancel_left, pow_two, single_mul_single]
  rfl

theorem cov_UW [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) :
    HasMean μ (fun ω => (g.U Y ω - ∫ x, g.U Y x ∂μ) * (g.W Y ω - ∫ x, g.W Y x ∂μ))
      (triple g.w g.mixed) := by
  refine (HasMean.sum fun i => HasMean.sum fun j => HasMean.sum fun k =>
    (centered_mixed h i j k).mul (g.w i * g.w j * g.w k)).congr (fun ω => ?_) rfl
  rw [(mean_U h).2, (mean_W h).2, U_eq, W_eq, add_sub_cancel_left, add_sub_cancel_left,
    single_mul_pair]
  rfl

theorem third_U [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) :
    HasMean μ (fun ω => (g.U Y ω - ∫ x, g.U Y x ∂μ) ^ 3) (triple g.w g.threeSite) := by
  refine (HasMean.sum fun i => HasMean.sum fun j => HasMean.sum fun k =>
    (centered_three h i j k).mul (g.w i * g.w j * g.w k)).congr (fun ω => ?_) rfl
  rw [(mean_U h).2, U_eq, add_sub_cancel_left, single_cube]
  rfl


theorem S_eq (g : Graph ι) :
    g.S = pair g.w g.wMean - pair g.w g.twoSite / 2 := by
  rw [S, div_eq_inv_mul, sub_eq_add_neg, ← neg_mul, ← pair_mul, ← pair_add]
  apply pair_congr
  intro i j
  unfold second wMean wCoeff twoSite
  ring

theorem T_eq (g : Graph ι) :
    g.T = -triple g.w g.mixed + triple g.w g.threeSite / 6 := by
  have he : triple g.w g.threeSite =
      6 * (triple g.w g.unmixed + triple g.w g.permuted) := by
    unfold threeSite
    rw [triple_mul, triple_add, triple_average]
  have ht : g.T = triple g.w (fun i j k =>
      -1 * g.mixed i j k + (g.unmixed i j k + g.permuted i j k)) := by
    apply triple_congr
    intro i j k
    unfold third mixed unmixed permuted
    ring
  rw [ht, triple_add, triple_add, triple_mul, he]
  ring

/-- First three coefficients of the negative log, in centered moment form. -/
def cubicCumulant (μ : Measure Ω) (U W : Ω → ℝ) :=
  (∫ ω, U ω ∂μ) + ((∫ ω, W ω ∂μ) - (∫ ω, (U ω - ∫ x, U x ∂μ) ^ 2 ∂μ) / 2) +
    (-(∫ ω, (U ω - ∫ x, U x ∂μ) * (W ω - ∫ x, W x ∂μ) ∂μ) +
      (∫ ω, (U ω - ∫ x, U x ∂μ) ^ 3 ∂μ) / 6)

theorem cubicCumulant_eq [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) :
    cubicCumulant μ (g.U Y) (g.W Y) = g.V₀ := by
  rw [cubicCumulant, (var_U h).2, (cov_UW h).2, (third_U h).2,
    (mean_U h).2, (mean_W h).2, V₀, S_eq, T_eq]

theorem vacuum_cancellation [IsProbabilityMeasure μ] (h : WickRule μ g.K Y) (F : ℝ) :
    F - 12 * g.A₂ + 288 * g.A₃ = F + cubicCumulant μ (g.U Y) (g.W Y) - g.finitePart := by
  rw [cubicCumulant_eq h, g.subtracted_identity]


end Cumulants

end Graph

/-- Exact equality modulo terms of order at least four in the bookkeeping
parameter. Requiring a continuous remainder also gives the usual Taylor
interpretation at zero. -/
def EqualToThirdOrder (f g : ℝ → ℝ) : Prop :=
  ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t, f t - g t = t ^ 4 * R t

def expCoefficient₂ (U W : ℝ) := U ^ 2 / 2 - W
def expCoefficient₃ (U W : ℝ) := U * W - U ^ 3 / 6

theorem formal_exp (U W : ℝ) :
    EqualToThirdOrder
      (fun t => let x := -t * U - t ^ 2 * W; 1 + x + x ^ 2 / 2 + x ^ 3 / 6)
      (fun t => 1 - t * U + t ^ 2 * expCoefficient₂ U W + t ^ 3 * expCoefficient₃ U W) := by
  refine ⟨fun t => W ^ 2 / 2 - U ^ 2 * W / 2 - t * U * W ^ 2 / 2 - t ^ 2 * W ^ 3 / 6,
    by fun_prop, ?_⟩
  intro t
  dsimp [expCoefficient₂, expCoefficient₃]
  ring

def logCoefficient₂ (a b : ℝ) := -b + a ^ 2 / 2
def logCoefficient₃ (a b c : ℝ) := -c + a * b - a ^ 3 / 3

theorem formal_neg_log (a b c : ℝ) :
    EqualToThirdOrder
      (fun t => let x := t * a + t ^ 2 * b + t ^ 3 * c; -x + x ^ 2 / 2 - x ^ 3 / 3)
      (fun t => -t * a + t ^ 2 * logCoefficient₂ a b + t ^ 3 * logCoefficient₃ a b c) := by
  refine ⟨fun t => let y := b + t * c
                   a * c + y ^ 2 / 2 - a ^ 2 * y - t * a * y ^ 2 - t ^ 2 * y ^ 3 / 3,
    by dsimp; fun_prop, ?_⟩
  intro t
  dsimp [logCoefficient₂, logCoefficient₃]
  ring

lemma HasMean.const [IsProbabilityMeasure μ] (a : ℝ) : HasMean μ (fun _ => a) a :=
  ⟨integrable_const _, by simp⟩

namespace Graph

variable [Fintype ι] [IsProbabilityMeasure μ] {g : Graph ι} {Y : ι → Ω → ℝ}

/-- Evaluate the raw Taylor coefficients inside the Gaussian expectation.
The series itself need not be integrable or convergent at unit coupling. -/
theorem exp_second (h : WickRule μ g.K Y) :
    HasMean μ (fun ω => expCoefficient₂ (g.U Y ω) (g.W Y ω)) (g.P ^ 2 / 2 - g.S) := by
  have hv := var_U h
  rw [(mean_U h).2] at hv
  have hs := ((hv.mul (1 / 2)).add ((mean_U h).mul g.P)).add
    ((HasMean.const (μ := μ) (-(g.P ^ 2) / 2)).add ((mean_W h).mul (-1)))
  refine hs.congr (fun ω => ?_) ?_
  · unfold expCoefficient₂
    ring
  · rw [S_eq]
    ring

theorem exp_third (h : WickRule μ g.K Y) :
    HasMean μ (fun ω => expCoefficient₃ (g.U Y ω) (g.W Y ω))
      (g.P * g.S - g.P ^ 3 / 6 - g.T) := by
  have hv := var_U h
  have hw := cov_UW h
  have ht := third_U h
  rw [(mean_U h).2] at hv ht
  rw [(mean_U h).2, (mean_W h).2] at hw
  let B := pair g.w g.wMean
  have hs := (hw.add (((mean_W h).mul g.P).add ((mean_U h).mul (B - g.P ^ 2 / 2)))).add
    (((ht.mul (-1 / 6)).add (hv.mul (-g.P / 2))).add
      (HasMean.const (μ := μ) (g.P ^ 3 / 3 - g.P * B)))
  refine hs.congr (fun ω => ?_) ?_
  · unfold expCoefficient₃ B
    ring
  · rw [S_eq, T_eq]
    unfold B
    ring

/-- The linear, quadratic and cubic coefficients of the formal negative
logarithm are exactly P, S, T including the vacuum constants. -/
theorem formal_coefficients (h : WickRule μ g.K Y) :
    let a := ∫ ω, -g.U Y ω ∂μ
    let b := ∫ ω, expCoefficient₂ (g.U Y ω) (g.W Y ω) ∂μ
    let c := ∫ ω, expCoefficient₃ (g.U Y ω) (g.W Y ω) ∂μ
    (-a = g.P) ∧ logCoefficient₂ a b = g.S ∧ logCoefficient₃ a b c = g.T := by
  dsimp only
  rw [integral_neg, (mean_U h).2, (exp_second h).2, (exp_third h).2]
  unfold logCoefficient₂ logCoefficient₃
  constructor
  · ring
  constructor <;> ring

end Graph

end Ordered.Scale
