-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairKernel

/-! Weighted heat displacement of a resolvent row from the finite heat
equation. Testing against the sign of the endpoint difference preserves
the small factor u after taking absolute row norms. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
variable {I : Type} [Fintype I] {g : Model I} {s u : ℝ} {p : Heat g}

structure HeatEquation (p : Heat g) : Prop where
  initial : ∀ i j, g.w j * p.H 0 i j = Pair.delta i j
  evolve : ∀ i j, ∀ t ≥ 0, HasDerivAt (fun v => g.w j * p.H v i j)
    (∑ k, g.J j k * (p.H t i k - p.H t i j)) t

namespace Path
variable (b : Path g)

lemma cpos (hs : 1 ≤ s) (i j : I) : 0 ≤ b.C s i j :=
  (b.solves s hs).nonneg g.bonds (fun k => mul_pos (by linarith) (g.volume k)) i j

lemma c_row (hs : 1 ≤ s) (i : I) : (1+s) * row g.w (b.C s i) = 1 := by
  let m : Model I := { g with
    C := b.C s
    w := fun j => (1+s)*g.w j
    volume := fun j => mul_pos (by linarith) (g.volume j)
    free := b.solves s hs
    symmetric := b.sym s hs }
  have he := m.rows i
  change (∑ j, (1+s)*g.w j * b.C s i j) = 1 at he
  simpa only [row,Finset.mul_sum,mul_assoc] using he

lemma c_small (hs : 1 ≤ s) (i : I) : s * row g.w (b.C s i) ≤ 1 := by
  rw [← b.c_row hs i]
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (g.volume k).le (b.cpos hs i k))

lemma evolve (h : HeatEquation p) (hs : 1 ≤ s) (i j : I) (hu : 0 ≤ u) :
    HasDerivAt (fun v => comp g.w (p.H v) (b.C s) i j)
      ((1+s) * comp g.w (p.H u) (b.C s) i j - p.H u i j) u := by
  have he (k) := (h.evolve i k u hu).mul_const (b.C s k j)
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => he k)
  have hsym : (∑ k, (∑ l, g.J k l * (p.H u i l - p.H u i k)) * b.C s k j) =
      ∑ k, p.H u i k * ((∑ l, g.J k l * b.C s l j) - (∑ l, g.J k l) * b.C s k j) := by
    simp only [mul_sub,Finset.sum_sub_distrib,sub_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [g.sym l k]; ring
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hx : (∑ k, p.H u i k * Pair.delta k j) = p.H u i j := by simp [Pair.delta,mul_ite]
  have ha : (∑ k, (∑ l, g.J k l * (p.H u i l - p.H u i k)) * b.C s k j) =
      (1+s) * comp g.w (p.H u) (b.C s) i j - p.H u i j := by
    rw [hsym,← hx,comp,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← b.solves s hs k j]
    ring
  rw [ha] at hd
  exact hd

lemma displacement (h : HeatEquation p) (hs : 1 ≤ s) (hu : 0 < u) (i : I) :
    absRow g.w (diff g.w (p.H u) (b.C s) i) ≤ 2*u := by
  let Y (t : ℝ) (j : I) := comp g.w (p.H t) (b.C s) i j
  let z (j : I) := if 0 ≤ b.C s i j - Y u j then (1:ℝ) else -1
  let F (t : ℝ) := ∑ j, (g.w j * z j) * (b.C s i j - Y t j)
  let F' (t : ℝ) := ∑ j, (g.w j * z j) * (p.H t i j - (1+s)*Y t j)
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (F' t) t := by
    unfold F F'
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have he := ((b.evolve h hs i j ht).const_sub (b.C s i j)).const_mul (g.w j * z j)
    rw [neg_sub] at he
    exact he
  have he : F 0 = 0 := by
    have hy (j : I) : Y 0 j = b.C s i j := by simp [Y,comp,h.initial,Pair.delta,ite_mul]
    simp [F,hy]
  have hf : absRow g.w (diff g.w (p.H u) (b.C s) i) = F u := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change g.w j * |b.C s i j - Y u j| = _
    unfold z
    split
    · rename_i ht; rw [abs_of_nonneg ht]; ring
    · rename_i ht; rw [abs_of_neg (not_le.mp ht)]; ring
  have hb (t : ℝ) (ht : 0 ≤ t) : F' t ≤ 2 := by
    have hp (j) : 0 ≤ Y t j := Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (g.volume k).le (p.nonneg _ ht i k)) (b.cpos hs k j)
    have hm : (∑ j, g.w j * ((1+s)*Y t j)) = 1 := by
      simp only [Y,comp,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ (p.stochastic t ht i)
      refine Finset.sum_congr rfl fun k _ => ?_
      have he' := b.c_row hs k
      calc
        _ = g.w k * p.H t i k * ((1+s) * row g.w (b.C s k)) := by
          simp only [row,Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [he',mul_one]
    have hc : (∑ j, g.w j * p.H t i j) = 1 := p.stochastic _ ht _
    rw [show (2:ℝ) = (∑ j, g.w j * p.H t i j) + ∑ j, g.w j * ((1+s)*Y t j)
      by rw [hc,hm]; norm_num, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (g.volume j).le
    have hh := p.nonneg _ ht i j
    have hh' := mul_nonneg (by linarith : 0 ≤ 1+s) (hp j)
    unfold z
    split <;> linarith
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope F F' hu
    (fun t h => (hD t h.1).continuousAt.continuousWithinAt)
    (fun t h => hD t h.1.le)
  rw [he,sub_zero,sub_zero] at ht'
  rw [hf]
  exact (div_le_iff₀ hu).mp (ht' ▸ hb t ht.1.le)

end Path
end Block
end Ordered.TruePair
end
