-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinLebowitz
public import Ordered.Proofs.ProfileBuiltRoughDouble

/-! All moments of nonnegative linear forms of a zero-field ferromagnetic
quartic law, from the second moment alone. For two copies A, B of the form the
Lebowitz inequality on four copies gives E(A²-B²)^{2k} ≤ (2·4^k E A^{2k})².
Centering A² then bounds the moment of order 4k by that of order 2k. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
namespace Ordered.Profile.Built.RoughPath
open Ordered.Parity Ordered.Bulk.Four Ordered.TruePair.Field

/-- The constant for the moment of order 2^(n+1). -/
def momentConst : ℕ → ℝ
  | 0 => 1
  | n+1 => 4^(2^n) * (1 + (2*4^(2^n) * momentConst n)^2)

theorem momentConst_pos (n : ℕ) : 0 < momentConst n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => unfold momentConst; positivity

section Signs
variable {S : Type}

theorem sign_powers {p q : (S → Bool) → ℝ} (hp : SignPositive p) (hq : SignPositive q) (n : ℕ) :
    SignPositive (fun s => (p s+q s)^n - (p s-q s)^n) ∧
      SignPositive (fun s => (p s+q s)^n + (p s-q s)^n) := by
  induction n with
  | zero =>
    constructor
    · simpa using SignPositive.const (I := S) (le_refl (0:ℝ))
    · simpa using SignPositive.const (I := S) (by norm_num : (0:ℝ) ≤ 1+1)
  | succ n ih =>
    have h₁ := (hp.mul ih.1).add (hq.mul ih.2)
    have h₂ := (hp.mul ih.2).add (hq.mul ih.1)
    constructor
    · convert h₁ using 2; ring
    · convert h₂ using 2; ring

end Signs

variable {I : Type} [Fintype I]

def form (a x : I → ℝ) := ∑ i, a i * x i

/-- The reflected coordinates of the linear form on four copies. -/
def coordinate (a : I → ℝ) (z : Quad I) (k : Fin 4) := ∑ i, a i * y z i k

theorem coordinate_eq (a : I → ℝ) (z : Quad I) :
    coordinate a z 0 = (form a z.1.1 - form a z.1.2 - form a z.2.1 - form a z.2.2)/2 ∧
    coordinate a z 1 = (form a z.1.2 - form a z.1.1 - form a z.2.1 - form a z.2.2)/2 ∧
    coordinate a z 2 = (form a z.2.1 - form a z.1.1 - form a z.1.2 - form a z.2.2)/2 ∧
    coordinate a z 3 = (form a z.2.2 - form a z.1.1 - form a z.1.2 - form a z.2.1)/2 := by
  simp only [coordinate,form,← Finset.sum_sub_distrib,Finset.sum_div]
  refine ⟨?_,?_,?_,?_⟩ <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    simp [y,reflect,Ordered.Bulk.Four.row] <;> ring

def fourCopies (a : I → ℝ) (n : ℕ) (z : Quad I) :=
  ((form a z.2.1+form a z.2.2)^(2*n) - (form a z.1.1-form a z.1.2)^(2*n)) *
    ((form a z.1.1+form a z.1.2)^(2*n) - (form a z.2.1-form a z.2.2)^(2*n))

theorem fourCopies_sign {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) (z : Quad I) :
    SignPositive (fun s => fourCopies a n (sample z s)) := by
  have hc (k) : SignPositive (fun s : Signs I => coordinate a (sample z s) k) := by
    unfold coordinate
    refine Ordered.TruePair.signs_sum _ fun i => .mul (.const (ha i)) ?_
    simp_rw [y_sample]
    exact .mul (.const (abs_nonneg _)) (.coord _)
  have h := (sign_powers (hc 0) (hc 1) (2*n)).1.mul (sign_powers (hc 2) (hc 3) (2*n)).1
  have e (u v : ℝ) (huv : u = -v) : u^(2*n) = v^(2*n) := by
    rw [huv,Even.neg_pow (even_two_mul n)]
  convert h using 2 with s
  obtain ⟨h0,h1,h2,h3⟩ := coordinate_eq a (sample z s)
  rw [h0,h1,h2,h3,fourCopies]
  congr 1
  · congr 1
    · exact e _ _ (by ring)
    · congr 1; ring
  · congr 1
    · exact e _ _ (by ring)
    · congr 1; ring

variable (J : I → I → ℝ) (r l : I → ℝ)

theorem form_integrable (hl : ∀ i, 0 < l i) (a : I → ℝ) (n : ℕ) :
    Integrable (fun x => form a x^n) (gibbsMeasure J 0 r l) := by
  have h := integrable_eval J 0 r l hl ((∑ i, MvPolynomial.C (a i) * MvPolynomial.X i)^n)
  simpa [form] using h

@[fun_prop] theorem form_measurable (a : I → ℝ) : Measurable (form a) := by
  unfold form
  fun_prop

theorem copies (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (n : ℕ) : (∫ z, (form a z.1^2-form a z.2^2)^(2*n)
        ∂(gibbsMeasure J 0 r l).prod (gibbsMeasure J 0 r l)) ≤
      (2*4^n * ∫ x, form a x^(2*n) ∂gibbsMeasure J 0 r l)^2 := by
  let ν := gibbsMeasure J 0 r l
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hf := form_measurable a
  have hi := form_integrable J r l hl a
  have hs : Integrable (fun z : Config I => 4^n * (form a z.1^(2*n)+form a z.2^(2*n))) (ν.prod ν) :=
    (((hi _).comp_fst ν).add ((hi _).comp_snd ν)).const_mul _
  have hp : Integrable (fun z : Config I => (form a z.1+form a z.2)^(2*n)) (ν.prod ν) :=
    hs.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg ((even_two_mul n).pow_nonneg _)]
      exact (even_split _ _ n).1)
  have hq : Integrable (fun z : Config I => (form a z.1-form a z.2)^(2*n)) (ν.prod ν) :=
    hs.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg ((even_two_mul n).pow_nonneg _)]
      exact (even_split _ _ n).2)
  have hd : Integrable (fun z : Config I => (form a z.1^2-form a z.2^2)^(2*n)) (ν.prod ν) := by
    have h₁ : Integrable (fun z : Config I =>
        4^n * ((form a z.1^2)^(2*n)+(form a z.2^2)^(2*n))) (ν.prod ν) := by
      simp_rw [← pow_mul]
      exact (((hi _).comp_fst ν).add ((hi _).comp_snd ν)).const_mul _
    exact h₁.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg ((even_two_mul n).pow_nonneg _)]
      exact (even_split _ _ n).2)
  let A := ∫ x, form a x^(2*n) ∂ν
  let P := ∫ z, (form a z.1+form a z.2)^(2*n) ∂ν.prod ν
  let Q := ∫ z, (form a z.1-form a z.2)^(2*n) ∂ν.prod ν
  let D := ∫ z, (form a z.1^2-form a z.2^2)^(2*n) ∂ν.prod ν
  have hS : (∫ z : Config I, 4^n * (form a z.1^(2*n)+form a z.2^(2*n)) ∂ν.prod ν) = 2*4^n*A := by
    rw [integral_const_mul,integral_add ((hi _).comp_fst ν) ((hi _).comp_snd ν),
      integral_fun_fst (fun x => form a x^(2*n)),integral_fun_snd (fun x => form a x^(2*n)),
      probReal_univ,one_smul]
    ring
  have hP : P ≤ 2*4^n*A := (integral_mono hp hs fun z => (even_split _ _ n).1).trans_eq hS
  have hQ : Q ≤ 2*4^n*A := (integral_mono hq hs fun z => (even_split _ _ n).2).trans_eq hS
  have hP' : 0 ≤ P := integral_nonneg fun z => (even_two_mul n).pow_nonneg _
  have hQ' : 0 ≤ Q := integral_nonneg fun z => (even_two_mul n).pow_nonneg _
  have e (z : Config I) : (form a z.1+form a z.2)^(2*n) * (form a z.1-form a z.2)^(2*n) =
      (form a z.1^2-form a z.2^2)^(2*n) := by rw [← mul_pow]; congr 1; ring
  have hF : fourCopies a n = fun z : Quad I =>
      ((form a z.1.1+form a z.1.2)^(2*n) * (form a z.2.1+form a z.2.2)^(2*n) -
        (form a z.1.1^2-form a z.1.2^2)^(2*n)) -
      ((form a z.2.1^2-form a z.2.2^2)^(2*n) -
        (form a z.1.1-form a z.1.2)^(2*n) * (form a z.2.1-form a z.2.2)^(2*n)) := by
    funext z
    rw [← e z.1,← e z.2,fourCopies]
    ring
  have i₁ := hp.mul_prod hp
  have i₂ := hd.comp_fst (ν.prod ν)
  have i₃ := hd.comp_snd (ν.prod ν)
  have i₄ := hq.mul_prod hq
  have hw := PhysicalSpin.Lebowitz.weighted J r l hj hl (H := 0) (h := 0) (fun _ => le_rfl)
    (fun _ => le_rfl) (F := fourCopies a n) (fourCopies_sign ha n)
  simp only [neg_zero] at hw
  change Integrable _ ((ν.prod ν).prod (ν.prod ν)) →
    0 ≤ ∫ z, fourCopies a n z ∂(ν.prod ν).prod (ν.prod ν) at hw
  rw [hF] at hw
  have v₁ : Value ((ν.prod ν).prod (ν.prod ν)) _ (P*P) :=
    ⟨i₁,integral_prod_mul (fun z : Config I => (form a z.1+form a z.2)^(2*n))
      (fun z : Config I => (form a z.1+form a z.2)^(2*n))⟩
  have v₂ : Value ((ν.prod ν).prod (ν.prod ν)) _ D := ⟨i₂,by
    rw [integral_fun_fst (fun z : Config I => (form a z.1^2-form a z.2^2)^(2*n)),
      probReal_univ,one_smul]⟩
  have v₃ : Value ((ν.prod ν).prod (ν.prod ν)) _ D := ⟨i₃,by
    rw [integral_fun_snd (fun z : Config I => (form a z.1^2-form a z.2^2)^(2*n)),
      probReal_univ,one_smul]⟩
  have v₄ : Value ((ν.prod ν).prod (ν.prod ν)) _ (Q*Q) :=
    ⟨i₄,integral_prod_mul (fun z : Config I => (form a z.1-form a z.2)^(2*n))
      (fun z : Config I => (form a z.1-form a z.2)^(2*n))⟩
  have v := (v₁.sub v₂).sub (v₃.sub v₄)
  have hv := (hw v.1).trans_eq v.2
  change D ≤ (2*4^n*A)^2
  have h₁ := mul_le_mul hP hP hP' (hP'.trans hP)
  have h₂ := mul_le_mul hQ hQ hQ' (hQ'.trans hQ)
  rw [sq]
  linarith

/-- Gaussian type bound for all dyadic moments. -/
theorem form_moment (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (n : ℕ) : (∫ x, form a x^(2*2^n) ∂gibbsMeasure J 0 r l) ≤
      momentConst n * (∫ x, form a x^2 ∂gibbsMeasure J 0 r l)^(2^n) := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  induction n with
  | zero => simp [momentConst]
  | succ n ih =>
    have h := double_moment (gibbsMeasure J 0 r l) (form_measurable a)
      (form_integrable J r l hl a) (2^n) (copies J r l hj hl ha (2^n))
    rw [show 2*2^(n+1) = 4*2^n by ring]
    refine h.trans ?_
    have h0 : 0 ≤ ∫ x, form a x^(2*2^n) ∂gibbsMeasure J 0 r l :=
      integral_nonneg fun x => (even_two_mul _).pow_nonneg _
    have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity : (0:ℝ) ≤ 2*4^(2^n)) h0)
      (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ 2*4^(2^n))) 2
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)).trans_eq ?_
    rw [momentConst]
    ring

end Ordered.Profile.Built.RoughPath
end
