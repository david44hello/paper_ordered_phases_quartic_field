-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairEven
public import Ordered.Proofs.TruePairResolvent

/-! Signed tests under the same Gibbs law, and row moments from a
nonnegative kernel majorant with dissipative free energy. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Parity

namespace Moments

variable {I : Type}

lemma plus_minus {a b : (I → Bool) → ℝ}
    (h₁ : SignPositive (fun s => a s + b s)) (h₂ : SignPositive (fun s => a s - b s)) (n : ℕ) :
    SignPositive (fun s => a s ^ n + b s ^ n) ∧
    SignPositive (fun s => a s ^ n - b s ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero,sub_self]
    exact ⟨.const (by norm_num),.const le_rfl⟩
  | succ n ih =>
    constructor
    · convert SignPositive.mul (.const (by norm_num : (0:ℝ) ≤ 1/2))
        (.add (ih.1.mul h₁) (ih.2.mul h₂)) using 1
      funext s
      ring
    · convert SignPositive.mul (.const (by norm_num : (0:ℝ) ≤ 1/2))
        (.add (ih.1.mul h₂) (ih.2.mul h₁)) using 1
      funext s
      ring

variable [Fintype I] {g : Model I} {A f : I → ℝ}

theorem sign_comparison (g : Model I) (ha : ∀ i, |f i| ≤ A i) (n : ℕ) :
    (∫ x, smear g.w f x ^ n ∂g.law) ≤ ∫ x, smear g.w A x ^ n ∂g.law := by
  let u := fun x => smear g.w A x ^ n - smear g.w f x ^ n
  have hu := (power_integrable g A n).sub (power_integrable g f n)
  have hs (z : Config I) : SignPositive (fun s => u (orbit z s).1) := by
    have hp {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) :
        SignPositive (fun s => smear g.w b (orbit z s).1) :=
      signs_sum _ fun i => .mul (.const (mul_nonneg (g.volume i).le (hb i))) (first_pos z i)
    refine (plus_minus (a := fun s => smear g.w A (orbit z s).1)
      (b := fun s => smear g.w f (orbit z s).1) ?_ ?_ n).2
    · have h : ∀ i, 0 ≤ A i + f i := fun i => by linarith [(abs_le.mp (ha i)).1]
      simpa only [smear,mul_add,add_mul,Finset.sum_add_distrib] using hp h
    · have h : ∀ i, 0 ≤ A i - f i := fun i => sub_nonneg.mpr (abs_le.mp (ha i)).2
      simpa only [smear,mul_sub,sub_mul,Finset.sum_sub_distrib] using hp h
  have he := positive_tilt g.bonds g.quartic (r := g.r) (t := g.r) (h := 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (F := fun z => u z.1) (hu.comp_fst g.law) hs
  change 0 ≤ ∫ z, u z.1 ∂g.law.prod g.law at he
  rw [integral_fun_fst u,probReal_univ,one_smul] at he
  unfold u at he
  rw [integral_sub (power_integrable _ _ _) (power_integrable _ _ _)] at he
  exact sub_nonneg.mp he

theorem even_bound (ha : ∀ i, |f i| ≤ A i) {S : ℝ} (hs : form g.w g.G A ≤ S) (k : ℕ) :
    (∫ x, smear g.w f x ^ (2*(k+1)) ∂g.law) ≤ constant k * S^(k+1) := by
  refine (sign_comparison g ha _).trans ?_
  simp_rw [pow_mul]
  exact majorant (fun i => (abs_nonneg _).trans (ha i)) hs k

theorem free_form (ha : ∀ i, 0 ≤ A i) {D : ℝ} (h : g.Close D) :
    form g.w g.G A ≤ form g.w g.C A + D * (row g.w A)^2 := by
  rw [row,sq,Finset.sum_mul_sum,form,form,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hi := g.volume i
  have hj := g.volume j
  have := ha i
  have := ha j
  linear_combination g.w i * A i * (g.w j * A j) * (abs_le.mp (h i j)).2

lemma diff_form (g : Model I) (a b : I → ℝ) :
    form g.w g.G (fun i => a i + b i) ≤
      2*(form g.w g.G a + form g.w g.G b) := by
  have h : 0 ≤ form g.w g.G (fun i => a i - b i) := by
    rw [← g.second]
    exact integral_nonneg fun _ => sq_nonneg _
  have he : form g.w g.G (fun i => a i + b i) + form g.w g.G (fun i => a i - b i) =
      2 * (form g.w g.G a + form g.w g.G b) := by
    simp only [form,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith only [h,he]

end Moments

/-- Transfer an estimate on the free graph to the interacting graph,
uniformly over any family of signed row tests. -/
structure Rows {I : Type} [Fintype I] (g : Model I) (T A : I → I → ℝ) (S : ℝ) : Prop where
  major : ∀ i j, |T i j| ≤ A i j
  bound : ∀ i, form g.w g.G (A i) ≤ S

namespace Rows
variable {I : Type} [Fintype I] {g : Model I} {T A : I → I → ℝ} {S D L R : ℝ}

theorem of_free (h : g.Close D) (hd : 0 ≤ D)
    (ha : ∀ i j, |T i j| ≤ A i j) (hr : ∀ i, row g.w (A i) ≤ R)
    (he : ∀ i, form g.w g.C (A i) ≤ L) : Rows g T A (L+D*R^2) := by
  refine ⟨ha,fun i => ?_⟩
  have hp (j) := (abs_nonneg _).trans (ha i j)
  exact (Moments.free_form hp h).trans (add_le_add (he i)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg
      (fun j _ => mul_nonneg (g.volume j).le (hp j))) (hr i) 2) hd))

theorem test (h : Rows g T A S) (i : I) (k : ℕ) :
    (∫ x, smear g.w (T i) x ^ (2*(k+1)) ∂g.law) ≤ Moments.constant k * S^(k+1) :=
  Moments.even_bound (h.major i) (h.bound i) k

theorem diff (h : Rows g T A S) (i j : I) (k : ℕ) :
    (∫ x, smear g.w (fun u => T i u - T j u) x ^ (2*(k+1)) ∂g.law) ≤
      Moments.constant k * (4*S)^(k+1) := by
  apply Moments.even_bound (A := fun u => A i u + A j u)
  · exact fun u => (abs_sub _ _).trans (add_le_add (h.major i u) (h.major j u))
  · exact (Moments.diff_form g _ _).trans (by linarith [h.bound i,h.bound j])

end Rows
end Ordered.TruePair
end
