-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairRecurrence

/-! Moment domination for a nonnegative linear test. For signed tests,
separate the positive and negative coefficients and use the majorant
on each part. The only second moments used are the actual graph pairs. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

namespace Moments
open Four

variable {I : Type} [Fintype I] {g : Model I}

lemma mixed_expansion (k : ℕ) (x : Row) :
    mixedSum k x =
    (((x 0 ^ 2)^k * x 1 ^ 2 + x 0 ^ 2 * (x 1 ^ 2)^k) +
      ((x 2 ^ 2)^k * x 3 ^ 2 + x 2 ^ 2 * (x 3 ^ 2)^k)) +
    (((x 0 ^ 2)^k + (x 1 ^ 2)^k) * (x 2 ^ 2 + x 3 ^ 2) +
      (x 0 ^ 2 + x 1 ^ 2) * ((x 2 ^ 2)^k + (x 3 ^ 2)^k)) := by
  rw [mixedSum, Fin.sum_univ_four]
  unfold mass
  ring

lemma expectation {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {k : ℕ} {a b : ℝ}
    (hx : Value μ (fun x => (X x)^2) a) (hy : Value μ (fun x => ((X x)^2)^k) b) :
    Value ((μ.prod μ).prod (μ.prod μ))
      (fun z => mixedSum k ![X z.1.1,X z.1.2,X z.2.1,X z.2.2]) (12*a*b) := by
  have h := (hy.tensor hx).add (hx.tensor hy)
  have u := hy.left.add hy.right
  have v := hx.left.add hx.right
  have he := (h.left.add h.right).add ((u.tensor v).add (v.tensor u))
  simp_rw [mixed_expansion]
  exact ⟨he.1,he.2.trans (by ring)⟩

def moment (g : Model I) (f : I → ℝ) (k : ℕ) :=
  ∫ x, (smear g.w f x ^ 2)^k ∂g.law

theorem recurrence {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    moment g f (k+2) ≤ 96 * 4^(k+1) * moment g f 1 * moment g f (k+1) := by
  let X := smear g.w f
  have hv (n : ℕ) : Value g.law (fun x => (X x ^ 2)^n) (moment g f n) := by
    refine ⟨?_,rfl⟩
    simp_rw [← pow_mul]
    exact power_integrable _ _ _
  have hx : Value g.law (fun x => X x ^ 2) (moment g f 1) := by simpa using hv 1
  have he := ((expectation (X := X) hx (hv (k+1))).scale (8 * 4^(k+1))).sub (hv (k+2)).left.left
  let b := fun i => g.w i * f i
  have hb (i) : 0 ≤ b i := mul_nonneg (g.volume i).le (hf i)
  have hvec (z : Quad I) : vector b z = ![X z.1.1,X z.1.2,X z.2.1,X z.2.2] := by
    simp [b,vector,X,smear]
  have hpos := lower g.J g.r g.l g.bonds g.quartic hb k he.1 (fun z => by
    have h := mark_le (vector b z) k
    rw [hvec z] at h
    rw [hvec z]
    exact h)
  have hh := hpos.trans_eq he.2
  linarith only [hh]

def constant : ℕ → ℝ
  | 0 => 1
  | k+1 => 96 * 4 ^ (k+1) * constant k

lemma constant_pos (k : ℕ) : 0 < constant k := by
  induction k with
  | zero => simp [constant]
  | succ k ih => rw [constant]; positivity

theorem majorant {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {S : ℝ} (hs : form g.w g.G f ≤ S) (k : ℕ) :
    moment g f (k+1) ≤ constant k * S^(k+1) := by
  have hv : moment g f 1 ≤ S := by simpa only [moment,pow_one,g.second] using hs
  have h0 : 0 ≤ moment g f 1 := integral_nonneg fun _ => by positivity
  have hS := h0.trans hv
  induction k with
  | zero => simpa [constant] using hv
  | succ k ih =>
    refine (recurrence hf k).trans ?_
    rw [constant]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) ih
      (integral_nonneg fun _ => by positivity) (by positivity)).trans_eq (by ring)

theorem monotone_form {f A : I → ℝ} (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, f i ≤ A i) :
    form g.w g.G f ≤ form g.w g.G A := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (ha i) (g.volume i).le)
    (mul_le_mul_of_nonneg_left (ha j) (g.volume j).le) (mul_nonneg (g.volume j).le (hf j))
    (mul_nonneg (g.volume i).le ((hf i).trans (ha i)))) (g.nonneg i j)

end Moments
end Ordered.TruePair
end
