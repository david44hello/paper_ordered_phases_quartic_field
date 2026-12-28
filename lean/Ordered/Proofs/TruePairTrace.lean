-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairCost

/-! Passage from free kernel bounds to genuine heat increments. Pair the
bounded remainder against the averaged kernel before taking absolute
values. This retains cancellation at small heat times. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

namespace Block

variable {I : Type} [Fintype I] {g : Model I} {H T : I → I → ℝ} {D : ℝ}

def gram (w : I → ℝ) (H T : I → I → ℝ) (k l : I) :=
  avg w H (fun i j => (T i k - T j k) * (T i l - T j l))

def trace (w : I → ℝ) (H T K : I → I → ℝ) :=
  avg w H (fun i j => form w K (fun k => T i k - T j k))

lemma commute_four (f : I → I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have h (i) : (∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ j, ∑ l, f i j k l := Finset.sum_comm
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e (i) : (∑ j, ∑ l, f i j k l) = ∑ l, ∑ j, f i j k l := Finset.sum_comm
  simp_rw [e]
  exact Finset.sum_comm

lemma trace_eq (w : I → ℝ) (H T K : I → I → ℝ) :
    trace w H T K = avg w (gram w H T) K := by
  simp only [trace,avg,form,gram,Finset.sum_mul,Finset.mul_sum]
  rw [commute_four]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem spread_eq (g : Model I) (T H : I → I → ℝ) :
    spread g T H 2 = trace g.w H T g.G := by
  simp only [spread,avg,jump,g.second,trace]

def absTrace (w : I → ℝ) (H T : I → I → ℝ) :=
  ∑ k, ∑ l, w k * w l * |gram w H T k l|

theorem transfer (h : g.Close D) (T H : I → I → ℝ) :
    spread g T H 2 ≤ trace g.w H T g.C + D * absTrace g.w H T := by
  rw [spread_eq,trace_eq,trace_eq,avg,avg,absTrace,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have hp := mul_nonneg (g.volume k).le (g.volume l).le
  have he := (le_abs_self (gram g.w H T k l * (g.G k l - g.C k l))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h k l) (abs_nonneg _)))
  linarith only [mul_le_mul_of_nonneg_left he hp]

/-- Free estimates on a signed row operator. The two trace estimates
involve no Gibbs covariance or field moments. -/
structure Free (p : Heat g) (a L R S U : ℝ) (T : I → I → ℝ) where
  A : I → I → ℝ
  major : ∀ i j, |T i j| ≤ A i j
  rows : ∀ i, row g.w (A i) ≤ R
  energy : ∀ i, form g.w g.C (A i) ≤ L * Real.sqrt a
  free : ∀ u ∈ Ioc 0 a⁻¹, trace g.w (p.H u) T g.C ≤ S * Real.sqrt a * (a*u)
  rem : ∀ u ∈ Ioc 0 a⁻¹, absTrace g.w (p.H u) T ≤ U*(a*u)

variable {a L R S U V : ℝ} {p : Heat g}

theorem Free.rowsBound (e : Free p a L R S U T) (h : g.Close D) (ha : 1 ≤ a) (hd : 0 ≤ D) :
    Rows g T e.A ((L + D*R^2) * Real.sqrt a) := by
  have hh := Rows.of_free h hd e.major e.rows e.energy
  refine ⟨hh.major,fun i => (hh.bound i).trans ?_⟩
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr ha))

theorem Free.second (e : Free p a L R S U T) (h : g.Close D) (ha : 1 ≤ a)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (u : ℝ) (ht : u ∈ Ioc 0 a⁻¹) :
    spread g T (p.H u) 2 ≤ (S + D*U) * Real.sqrt a * (a*u) := by
  refine (transfer h T _).trans ((add_le_add (e.free u ht)
    (mul_le_mul_of_nonneg_left (e.rem u ht) hd)).trans ?_)
  have ha' : 0 ≤ a := by linarith
  have hu' := ht.1
  have hh := le_mul_of_one_le_right (by positivity : 0 ≤ D * U * (a*u)) (Real.one_le_sqrt.mpr ha)
  linarith only [hh]

theorem Free.fixed (e : Free p a L R S U T) (h : g.Close D) (ha : 1 ≤ a)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (hl : 0 ≤ L) (hv : ∑ i, g.w i ≤ V) :
    (∫ x, p.cost a (act g T x) ∂g.law) ≤ costConst (L+D*R^2) (S+D*U) V * a^32 :=
  p.fixed ha (by positivity) (e.rowsBound h ha hd) hv (e.second h ha hd hu)

end Block
end Ordered.TruePair
end
