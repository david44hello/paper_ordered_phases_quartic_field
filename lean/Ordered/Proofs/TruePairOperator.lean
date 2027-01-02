-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairSignal

/-! Weighted L² operator norm, in addition to the quadratic estimate
used by regression. The factor on the squared norm is B². -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Ordered.TruePair.Block
namespace Model

variable {I : Type} [Fintype I] {D V : ℝ} {g : Model I}

lemma row_jensen {c : I → ℝ} {B : ℝ} (hc : ∀ i, 0 ≤ c i) (hb : 0 < B)
    (hs : ∑ i, c i ≤ B) (f : I → ℝ) :
    (∑ i, c i * f i)^2 ≤ B * ∑ i, c i * f i^2 := by
  let x := ∑ i, c i * f i
  have he : (∑ i, c i * (B*f i - x)^2) =
      B^2 * (∑ i, c i * f i ^ 2) - 2 * B * x * (∑ i, c i * f i) + x^2 * ∑ i, c i := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hp : 0 ≤ ∑ i, c i * (B*f i - x)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc _) (sq_nonneg _)
  rw [he] at hp
  change 0 ≤ B^2 * (∑ i, c i * f i ^ 2) - 2*B*x*x + x^2 * ∑ i, c i at hp
  change x^2 ≤ _
  apply le_of_mul_le_mul_left _ hb
  linarith only [hp,mul_le_mul_of_nonneg_left hs (sq_nonneg x)]

theorem Close.operator (h : g.Close D) (hd : 0 ≤ D) (hv : ∑ i, g.w i ≤ V) (f : I → ℝ) :
    square g.w (Block.act g g.G f) ≤ (1 + D*V)^2 * square g.w f := by
  let B := 1 + D*V
  have hV := (Finset.sum_nonneg fun k _ => (g.volume k).le).trans hv
  have hb : 0 < B := by unfold B; positivity
  have hr (i : I) : (Block.act g g.G f i)^2 ≤ B * (∑ k, g.w k * g.G i k * f k^2) :=
    row_jensen (fun k => mul_nonneg (g.volume k).le (g.nonneg i k)) hb (h.rows hd hv i) f
  calc
    _ ≤ ∑ i, g.w i * (B * ∑ k, g.w k * g.G i k * f k^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (g.volume i).le
    _ = ∑ k, B * (g.w k * f k^2) * row g.w (g.G k) := by
      simp only [row,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      rw [g.symmetry k i]
      ring
    _ ≤ _ := by
      rw [square,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := g.volume i
      exact (mul_le_mul_of_nonneg_left (h.rows hd hv i)
        (by positivity : 0 ≤ B * (g.w i * f i^2))).trans_eq (by unfold B; ring)

end Model
end Ordered.TruePair
end
