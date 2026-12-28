-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Std.Tactic.BVDecide.Normalize.BitVec
public import Std.Tactic.BVDecide.Normalize.Prop
public import QuarticField.Finite
public import Ordered.Proofs.Marks

@[expose] public section
noncomputable section
namespace Ordered.Parity

open MeasureTheory LatticeGibbs.Quartic
open scoped Classical

/-! Section 3, "Localizing both marks".

`mixed_monomial` gives integrability and nonnegative expectation for all
site powers of `U` and `V` under the product of two zero-field Gibbs measures.
`mixed_marks` specializes this to the inputs used in `localization`.
We allow arbitrary quadratic coefficients, positive quartic coefficients,
and any entrywise nonnegative interaction matrix.

The sign changes preserve Lebesgue measure. We include the density inside
the finite sign sum and use the two-term expansion of each edge exponential.
There is no exchange of an infinite series with an integral. -/

section Signs

variable {I : Type}

/-- A Boolean sign bit records whether to negate a coordinate. -/
def spin (b : Bool) : ℝ := if b then -1 else 1

def shift (t : I → Bool) : Equiv.Perm (I → Bool) where
  toFun s i := (s i).xor (t i)
  invFun s i := (s i).xor (t i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

lemma spin_shift (s t : I → Bool) (i : I) :
    spin (shift t s i) = spin (s i) * spin (t i) := by
  change spin ((s i).xor (t i)) = _
  cases s i <;> cases t i <;> simp [spin]

/-- Functions built from sign monomials with nonnegative coefficients. -/
inductive SignPositive : ((I → Bool) → ℝ) → Prop where
  | const {c : ℝ} (hc : 0 ≤ c) : SignPositive (fun _ => c)
  | coord (i : I) : SignPositive (fun s => spin (s i))
  | add {f g} (hf : SignPositive f) (hg : SignPositive g) :
      SignPositive (fun s => f s + g s)
  | mul {f g} (hf : SignPositive f) (hg : SignPositive g) :
      SignPositive (fun s => f s * g s)

lemma SignPositive.prod {α : Type*} (u : Finset α) {f : α → (I → Bool) → ℝ}
    (hf : ∀ a ∈ u, SignPositive (f a)) :
    SignPositive (fun s => ∏ a ∈ u, f a s) := by
  induction u using Finset.induction_on with
  | empty => simpa using SignPositive.const (I := I) (show (0 : ℝ) ≤ 1 by norm_num)
  | @insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact .mul (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

/-- Each edge exponential has just two terms on the sign cube. -/
lemma SignPositive.edge (i j : I) {c : ℝ} (hc : 0 ≤ c) :
    SignPositive (fun s => Real.exp (c * (spin (s i) * spin (s j)))) := by
  have he : (fun s : I → Bool => Real.exp (c * (spin (s i) * spin (s j)))) =
      fun s => Real.cosh c + Real.sinh c * (spin (s i) * spin (s j)) := by
    funext s
    cases s i <;> cases s j <;>
      simp [spin, Real.cosh_add_sinh, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  rw [he]
  exact .add (.const (Real.cosh_pos _).le)
    (.mul (.const (Real.sinh_nonneg_iff.mpr hc)) (.mul (.coord i) (.coord j)))

variable [Fintype I] [DecidableEq I]

/-- A negative character value pairs the entire cube with its negative. -/
lemma character_sum_nonneg (χ : (I → Bool) → ℝ)
    (hχ : ∀ s t, χ (shift t s) = χ s * χ t) : 0 ≤ ∑ s, χ s := by
  by_cases h : ∀ s, 0 ≤ χ s
  · exact Finset.sum_nonneg fun s _ => h s
  push Not at h
  obtain ⟨t, ht⟩ := h
  have he := Equiv.sum_comp (shift t) χ
  simp_rw [hχ, ← Finset.sum_mul] at he
  by_contra! hn
  exact (not_lt_of_ge (he ▸ (mul_pos_of_neg_of_neg hn ht).le)) hn

/-- Test against every sign character. Multiplication preserves these tests
by applying the induction hypotheses successively. -/
def PassesSigns (g : (I → Bool) → ℝ) : Prop :=
  ∀ χ : (I → Bool) → ℝ, (∀ s t, χ (shift t s) = χ s * χ t) →
    0 ≤ ∑ s, χ s * g s

lemma SignPositive.test {f : (I → Bool) → ℝ} (hf : SignPositive f)
    {g : (I → Bool) → ℝ} (hg : PassesSigns g) :
    PassesSigns (fun s => f s * g s) := by
  induction hf generalizing g with
  | @const c hc =>
    intro χ hχ
    simp_rw [mul_left_comm (χ _) c, ← Finset.mul_sum]
    exact mul_nonneg hc (hg χ hχ)
  | coord i =>
    intro χ hχ
    simp_rw [← mul_assoc]
    apply hg (fun s => χ s * spin (s i))
    intro s t
    rw [hχ, spin_shift]
    ring
  | add _ _ ih ik =>
    intro χ hχ
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    exact add_nonneg (ih hg χ hχ) (ik hg χ hχ)
  | mul _ _ ih ik =>
    simp_rw [mul_assoc]
    exact ih (ik hg)

theorem SignPositive.sum_nonneg {f : (I → Bool) → ℝ} (hf : SignPositive f) :
    0 ≤ ∑ s, f s := by
  have h : PassesSigns (I := I) (fun _ => 1) := by
    intro χ hχ
    simpa using character_sum_nonneg χ hχ
  simpa using hf.test h (fun _ => 1) (by simp)

end Signs

/-- Configurations of two independent copies. -/
abbrev Config (Λ : Type) := (Λ → ℝ) × (Λ → ℝ)

variable {Λ : Type}

/-- The sum coordinate has bit false and the difference coordinate bit true. -/
def rot (a : Λ × Bool) (z : Config Λ) : ℝ :=
  (z.1 a.1 + spin a.2 * z.2 a.1) / Real.sqrt 2

def U (i : Λ) (z : Config Λ) : ℝ := rot (i, false) z

def V (i : Λ) (z : Config Λ) : ℝ := rot (i, true) z

lemma U_eq (i : Λ) (z : Config Λ) :
    U i z = (z.1 i + z.2 i) / Real.sqrt 2 := by simp [U, rot, spin]

lemma V_eq (i : Λ) (z : Config Λ) :
    V i z = (z.1 i - z.2 i) / Real.sqrt 2 := by simp [V, rot, spin, sub_eq_add_neg]

/-- If the two signs differ we interchange the copies at this site.
The common multiplier is always the sign for the sum coordinate. -/
def swapSigns (s : Λ × Bool → Bool) : Config Λ →ₗ[ℝ] Config Λ where
  toFun z :=
    (fun i => spin (s (i, false)) *
        (if s (i, false) = s (i, true) then z.1 i else z.2 i),
     fun i => spin (s (i, false)) *
        (if s (i, false) = s (i, true) then z.2 i else z.1 i))
  map_add' x y := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split <;> ring
  map_smul' c x := by
    ext i <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul] <;> split <;> ring

lemma swapSigns_involutive (s : Λ × Bool → Bool) : Function.Involutive (swapSigns s) := by
  intro z
  ext i <;> cases h : s (i, false) <;> cases k : s (i, true) <;>
    simp [swapSigns, h, k, spin]

lemma rot_swapSigns (s : Λ × Bool → Bool) (a : Λ × Bool) (z : Config Λ) :
    rot a (swapSigns s z) = spin (s a) * rot a z := by
  obtain ⟨i, b⟩ := a
  cases b <;> cases h : s (i, false) <;> cases k : s (i, true) <;>
    simp [rot, swapSigns, spin, h, k] <;> ring

variable [Fintype Λ]

/-- A linear involution has determinant of absolute value one. -/
theorem swapSigns_preserving (s : Λ × Bool → Bool) :
    MeasurePreserving (swapSigns s) volume volume := by
  let L := swapSigns s
  have hi : L * L = 1 := LinearMap.ext (swapSigns_involutive s)
  have hd : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← map_mul, hi, map_one]
  have ha : |LinearMap.det L| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, pow_two, hd, Real.sqrt_one]
  have hn : LinearMap.det L ≠ 0 := abs_pos.mp (by rw [ha]; norm_num)
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map L volume = volume
  have : Measure.IsAddHaarMeasure (volume : Measure (Config Λ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Λ → ℝ)) (volume : Measure (Λ → ℝ))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, ha,
    inv_one, ENNReal.ofReal_one, one_smul]

variable (J : Λ → Λ → ℝ) (r lam : Λ → ℝ)

/-- The sum of the two on-site parts of the zero-field log weights. -/
def onsite (z : Config Λ) : ℝ :=
  ∑ i, ((-(r i / 2) * z.1 i ^ 2 - lam i * z.1 i ^ 4) +
        (-(r i / 2) * z.2 i ^ 2 - lam i * z.2 i ^ 4))

lemma onsite_swapSigns (s : Λ × Bool → Bool) (z : Config Λ) :
    onsite r lam (swapSigns s z) = onsite r lam z := by
  unfold onsite
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s (i, false) <;> cases k : s (i, true) <;>
    simp [swapSigns, h, k, spin] <;> ring

omit [Fintype Λ] in
lemma edge_identity (z : Config Λ) (i j : Λ) :
    (1 / 2 : ℝ) * (J i j * z.1 i * z.1 j + J i j * z.2 i * z.2 j) =
      J i j / 2 * (U i z * U j z) + J i j / 2 * (V i z * V j z) := by
  simp only [U_eq, V_eq, div_mul_div_comm,
    Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

lemma logWeight_pair (z : Config Λ) :
    logWeight J 0 r lam z.1 + logWeight J 0 r lam z.2 =
      onsite r lam z + ∑ i, ∑ j,
        (J i j / 2 * (U i z * U j z) + J i j / 2 * (V i z * V j z)) := by
  unfold logWeight onsite
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  · simp only [Pi.zero_apply, zero_mul, zero_sub, neg_mul]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, edge_identity]

/-- The product density with respect to Lebesgue measure on the pair. -/
def pairDensity (z : Config Λ) : ℝ :=
  density J 0 r lam z.1 * density J 0 r lam z.2

lemma pairDensity_factor (z : Config Λ) :
    pairDensity J r lam z =
      ((partitionFn J 0 r lam)⁻¹ ^ 2 * Real.exp (onsite r lam z)) *
      ∏ i, ∏ j, (Real.exp (J i j / 2 * (U i z * U j z)) *
                 Real.exp (J i j / 2 * (V i z * V j z))) := by
  unfold pairDensity density weight
  rw [mul_mul_mul_comm, ← Real.exp_add, logWeight_pair, Real.exp_add, sq, mul_assoc]
  simp_rw [Real.exp_sum, Real.exp_add]
  ring

/-- Reindex the sign cube so that its origin corresponds to the
absolute values of all the rotated coordinates. -/
def orientation (z : Config Λ) (a : Λ × Bool) : Bool := decide (rot a z < 0)

def orbit (z : Config Λ) (s : Λ × Bool → Bool) : Config Λ :=
  swapSigns (shift (orientation z) s) z

omit [Fintype Λ] in
lemma rot_orbit (z : Config Λ) (a : Λ × Bool) (s : Λ × Bool → Bool) :
    rot a (orbit z s) = |rot a z| * spin (s a) := by
  rw [orbit, rot_swapSigns, spin_shift]
  by_cases h : rot a z < 0
  · rw [abs_of_neg h]
    cases hs : s a <;> simp [spin, orientation, h]
  · rw [abs_of_nonneg (not_lt.mp h)]
    simp [spin, orientation, h, mul_comm]

omit [Fintype Λ] in
lemma orbit_edge (z : Config Λ) (a b : Λ × Bool) {c : ℝ} (hc : 0 ≤ c) :
    SignPositive (fun s => Real.exp (c * (rot a (orbit z s) * rot b (orbit z s)))) := by
  simp_rw [rot_orbit]
  convert SignPositive.edge a b
    (mul_nonneg hc (mul_nonneg (abs_nonneg (rot a z)) (abs_nonneg (rot b z)))) using 1
  funext s
  congr 1
  ring

theorem pairDensity_signPositive (hJ : ∀ i j, 0 ≤ J i j) (z : Config Λ) :
    SignPositive (fun s => pairDensity J r lam (orbit z s)) := by
  have ho (s : Λ × Bool → Bool) : onsite r lam (orbit z s) = onsite r lam z :=
    onsite_swapSigns r lam _ z
  simp_rw [pairDensity_factor, ho]
  refine .mul (.const (by positivity)) ?_
  apply SignPositive.prod
  intro i _
  apply SignPositive.prod
  intro j _
  have hc := div_nonneg (hJ i j) (show (0 : ℝ) ≤ 2 by norm_num)
  exact .mul (orbit_edge z (i, false) (j, false) hc) (orbit_edge z (i, true) (j, true) hc)

variable {α : Type*}

theorem mixed_sum_nonneg (hJ : ∀ i j, 0 ≤ J i j)
    (u : Finset α) (f : α → Λ × Bool) (z : Config Λ) :
    0 ≤ ∑ s : Λ × Bool → Bool, pairDensity J r lam (swapSigns s z) *
      ∏ k ∈ u, rot (f k) (swapSigns s z) := by
  have hm : SignPositive (fun s => ∏ k ∈ u, rot (f k) (orbit z s)) := by
    simp_rw [rot_orbit]
    exact SignPositive.prod u (f := fun k s => |rot (f k) z| * spin (s (f k)))
      (fun k _ => .mul (.const (abs_nonneg _)) (.coord _))
  rw [← Equiv.sum_comp (shift (orientation z))]
  exact ((pairDensity_signPositive J r lam hJ z).mul hm).sum_nonneg

/-- The product of the two normalized zero-field Gibbs laws. -/
def twoCopies : Measure (Config Λ) :=
  (gibbsMeasure J 0 r lam).prod (gibbsMeasure J 0 r lam)

theorem twoCopies_eq (hlam : ∀ i, 0 < lam i) :
    twoCopies J r lam = volume.withDensity (fun z => ENNReal.ofReal (pairDensity J r lam z)) := by
  rw [twoCopies, gibbsMeasure, prod_withDensity (measurable_density J 0 r lam)
    (measurable_density J 0 r lam), Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (density_pos J 0 r lam hlam z.1).le).symm

/-- Keep an arbitrary polynomial factor for each copy. Removing one
rotated coordinate then gives a sum of two instances of the induction
hypothesis. This uses absolute integrability under each quartic law. -/
lemma integrable_mixed_aux (hlam : ∀ i, 0 < lam i)
    (u : Finset α) (f : α → Λ × Bool) (p q : MvPolynomial Λ ℝ) :
    Integrable (fun z : Config Λ => MvPolynomial.eval z.1 p * MvPolynomial.eval z.2 q *
      ∏ k ∈ u, rot (f k) z) (twoCopies J r lam) := by
  have := isProbabilityMeasure_gibbsMeasure J 0 r lam hlam
  induction u using Finset.induction_on generalizing p q with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact (integrable_eval J 0 r lam hlam p).mul_prod (integrable_eval J 0 r lam hlam q)
  | @insert a u ha ih =>
    have hx := ih (p * MvPolynomial.X (f a).1) q
    have hy := ih p (q * MvPolynomial.X (f a).1)
    simp only [map_mul, MvPolynomial.eval_X] at hx hy
    convert (hx.add (hy.const_mul (spin (f a).2))).div_const (Real.sqrt 2) using 1
    funext z
    simp only [Pi.add_apply, Finset.prod_insert ha, rot]
    ring

theorem integrable_mixed (hlam : ∀ i, 0 < lam i) (u : Finset α) (f : α → Λ × Bool) :
    Integrable (fun z => ∏ k ∈ u, rot (f k) z) (twoCopies J r lam) := by
  simpa only [map_one, one_mul] using integrable_mixed_aux J r lam hlam u f 1 1

/-- Integrate the pointwise sign sum. Each term has the same integral,
since the signed swaps preserve volume. -/
theorem integral_nonneg_of_sign_sum {F : Config Λ → ℝ} (hF : Integrable F)
    (h : ∀ z, 0 ≤ ∑ s : Λ × Bool → Bool, F (swapSigns s z)) :
    0 ≤ ∫ z, F z := by
  have hi (s : Λ × Bool → Bool) : Integrable (fun z => F (swapSigns s z)) :=
    (swapSigns_preserving s).integrable_comp_of_integrable hF
  have he (s : Λ × Bool → Bool) : (∫ z, F (swapSigns s z)) = ∫ z, F z := by
    have hp := swapSigns_preserving s
    have hm : AEStronglyMeasurable F (Measure.map (swapSigns s) volume) := by
      rw [hp.map_eq]
      exact hF.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  have hsum : 0 ≤ ∫ z, ∑ s : Λ × Bool → Bool, F (swapSigns s z) :=
    integral_nonneg h
  rw [integral_finsetSum _ (fun s _ => hi s)] at hsum
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by positivity)

/-- Transfer the sign criterion to the normalized product law. -/
theorem twoCopies_integral_nonneg (hlam : ∀ i, 0 < lam i)
    {F : Config Λ → ℝ} (hF : Integrable F (twoCopies J r lam))
    (h : ∀ z, 0 ≤ ∑ s : Λ × Bool → Bool, pairDensity J r lam (swapSigns s z) *
      F (swapSigns s z)) :
    0 ≤ ∫ z, F z ∂twoCopies J r lam := by
  have hm : Measurable (fun z => ENNReal.ofReal (pairDensity J r lam z)) :=
    (((continuous_density J 0 r lam).comp continuous_fst).mul
      ((continuous_density J 0 r lam).comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z : Config Λ) :
      (ENNReal.ofReal (pairDensity J r lam z)).toReal = pairDensity J r lam z :=
    ENNReal.toReal_ofReal (mul_nonneg (density_pos J 0 r lam hlam z.1).le
      (density_pos J 0 r lam hlam z.2).le)
  rw [twoCopies_eq J r lam hlam, integrable_withDensity_iff_integrable_smul' hm (by simp)] at hF
  rw [twoCopies_eq J r lam hlam, integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr, smul_eq_mul] at hF ⊢
  exact integral_nonneg_of_sign_sum hF h

/-- Every mixed moment in the two rotated coordinates of independent
zero-field quartic fields is nonnegative. Repeated indices are allowed. -/
theorem mixed_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hlam : ∀ i, 0 < lam i)
    (u : Finset α) (f : α → Λ × Bool) :
    0 ≤ ∫ z, (∏ k ∈ u, rot (f k) z) ∂twoCopies J r lam :=
  twoCopies_integral_nonneg J r lam hlam (integrable_mixed J r lam hlam u f)
    (mixed_sum_nonneg J r lam hJ u f)

section Monomials

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Separate lists of sum and difference coordinates, of arbitrary lengths. -/
theorem mixed_UV (hJ : ∀ i j, 0 ≤ J i j) (hlam : ∀ i, 0 < lam i)
    (x : ι → Λ) (y : κ → Λ) :
    Integrable (fun z => (∏ i, U (x i) z) * ∏ j, V (y j) z) (twoCopies J r lam) ∧
    0 ≤ ∫ z, ((∏ i, U (x i) z) * ∏ j, V (y j) z) ∂twoCopies J r lam := by
  let f : ι ⊕ κ → Λ × Bool := Sum.elim (fun i => (x i, false)) (fun j => (y j, true))
  have he (z : Config Λ) : (∏ k, rot (f k) z) = (∏ i, U (x i) z) * ∏ j, V (y j) z :=
    Fintype.prod_sum_type (fun k => rot (f k) z)
  simpa only [he] using And.intro (integrable_mixed J r lam hlam Finset.univ f)
    (mixed_nonneg J r lam hJ hlam Finset.univ f)

/-- Site-by-site powers, stated directly for the product of Gibbs measures. -/
theorem mixed_monomial (hJ : ∀ i j, 0 ≤ J i j) (hlam : ∀ i, 0 < lam i)
    (n m : Λ → ℕ) :
    Integrable (fun z => ∏ i, U i z ^ n i * V i z ^ m i)
      ((gibbsMeasure J 0 r lam).prod (gibbsMeasure J 0 r lam)) ∧
    0 ≤ ∫ z, (∏ i, U i z ^ n i * V i z ^ m i)
      ∂(gibbsMeasure J 0 r lam).prod (gibbsMeasure J 0 r lam) := by
  have h := mixed_UV J r lam hJ hlam
    (fun a : Σ i, Fin (n i) => a.1) (fun a : Σ i, Fin (m i) => a.1)
  simpa only [twoCopies, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_mul_distrib] using h

/-- The two mixed-moment inputs to `Ordered.Marks.localization` for the mark
indexed by a pair of sites. -/
theorem mixed_marks (hJ : ∀ i j, 0 ≤ J i j) (hlam : ∀ i, 0 < lam i)
    (f : ι → Λ × Λ) :
    Integrable (fun z => ∏ k, U (f k).1 z * V (f k).2 z) (twoCopies J r lam) ∧
    0 ≤ ∫ z, (∏ k, U (f k).1 z * V (f k).2 z) ∂twoCopies J r lam := by
  simpa only [Finset.prod_mul_distrib] using
    mixed_UV J r lam hJ hlam (fun k => (f k).1) (fun k => (f k).2)

/-- Entrywise comparison for the actual zero-field two-copy law. In
particular this applies to the even powers used for localizing both marks. -/
theorem localization (hJ : ∀ i j, 0 ≤ J i j) (hlam : ∀ i, 0 < lam i)
    (p : ℕ) (a b : Λ × Λ → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    (∫ z, (∑ i, a i * (U i.1 z * V i.2 z)) ^ p ∂twoCopies J r lam) ≤
    ∫ z, (∑ i, b i * (U i.1 z * V i.2 z)) ^ p ∂twoCopies J r lam := by
  have hm := mixed_marks (ι := Fin p) J r lam hJ hlam
  exact Marks.localization (ι := Λ × Λ) (Ω := Config Λ) (twoCopies J r lam) p
    (fun i z => U i.1 z * V i.2 z) a b ha hab (fun f => (hm f).1) (fun f => (hm f).2)

end Monomials

end Ordered.Parity
end
