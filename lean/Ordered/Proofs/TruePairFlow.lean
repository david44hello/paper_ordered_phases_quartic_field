-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairMass
public import Ordered.Proofs.TruePairSmear
public import Ordered.Proofs.TruePairSlope

/-! A direct zero-field alternative to the Gaussian-observation step.
Use the positive-field endpoint only to bound susceptibility. Then
the Lebowitz inequality and Schur bound propagate the squared row norm
along the whole mass interval by a differential inequality. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

namespace Model
open Interpolate

variable {I : Type} [Fintype I] (g : Model I) (r : I → ℝ)

def shifted (t : ℝ) : Model I := {g with r := coeff r g.w t}

lemma shifted_zero (i j : I) : (g.shifted r 0).G i j = g.refPair r i j := by
  have he : coeff r g.w 0 = r := by funext k; simp [coeff]
  change Pair.G g.J (coeff r g.w 0) g.l i j = _
  rw [he]; rfl

def F (i : I) (t : ℝ) := square g.w ((g.shifted r t).G i)
def F' (i : I) (t : ℝ) := ∑ j, g.w j * (2 * (g.shifted r t).G i j * rate g.J r g.l g.w t i j)

lemma pair_deriv (i j : I) (t : ℝ) :
    HasDerivAt (fun u => (g.shifted r u).G i j) (rate g.J r g.l g.w t i j) t :=
  derivative g.J r g.l g.w g.quartic i j t

lemma F_deriv (i : I) (t : ℝ) : HasDerivAt (g.F r i) (g.F' r i t) t := by
  unfold F F' square
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa using! ((g.pair_deriv r i j t).pow 2).const_mul (g.w j)

variable {g r} {A R B h M V : ℝ}

theorem growth (i : I) (t : ℝ)
    (hr : ∀ j, row g.w ((g.shifted r t).G j) ≤ R) :
    g.F' r i t ≤ 2*R * g.F r i t := by
  let k := g.shifted r t
  have hs : form g.w k.G (k.G i) ≤ R * g.F r i t := k.schur hr (k.G i)
  rw [mul_assoc 2 R]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  rw [F',form,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := rate_le g.J r g.l g.w g.bonds g.quartic (fun j => (g.volume j).le) i j t
  have hp := g.volume j
  have hq := k.nonneg i j
  change g.w j * (2 * k.G i j * _) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*k.G i j)) hp.le) (le_of_eq ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change g.w j * (2 * k.G i j * (g.w u * k.G i u * k.G j u)) = _
  ring

lemma squared_rows (hR : 0 ≤ R)
    (hr : ∀ t ∈ Icc 0 A, ∀ j, row g.w ((g.shifted r t).G j) ≤ R)
    (hB : 0 ≤ B) (hb : ∀ i, square g.w (g.refPair r i) ≤ B)
    (i : I) {t : ℝ} (ht : t ∈ Icc 0 A) :
    g.F r i t ≤ B * Real.exp (2*R*A) := by
  let f := fun t => g.F r i t * Real.exp (-(2*R)*t)
  have hd (s : ℝ) : HasDerivAt f
      ((g.F' r i s - 2*R*g.F r i s) * Real.exp (-(2*R)*s)) s := by
    convert! (g.F_deriv r i s).mul ((hasDerivAt_const_mul (x := s) (-(2*R))).exp) using 1
    ring
  have hmono : AntitoneOn f (Icc 0 A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (growth i x (hr x (interior_subset hx)))) (Real.exp_pos _).le
  have hm := hmono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hzero : f 0 ≤ B := by
    simp only [f,F,mul_zero,Real.exp_zero,mul_one,show (g.shifted r 0).G i = g.refPair r i
      from funext (g.shifted_zero r i)]
    exact hb i
  have he := hm.trans hzero
  rw [show f t = g.F r i t / Real.exp (2*R*t) by simp [f,neg_mul,Real.exp_neg,div_eq_mul_inv]] at he
  exact ((div_le_iff₀ (Real.exp_pos _)).mp he).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hB)

theorem compare_flow (ha : 0 ≤ A) (hR : 0 ≤ R)
    (hr : ∀ t ∈ Icc 0 A, ∀ j, row g.w ((g.shifted r t).G j) ≤ R)
    (hB : 0 ≤ B) (hb : ∀ i, square g.w (g.refPair r i) ≤ B)
    (i j : I) :
    (g.shifted r A).G i j - g.refPair r i j ≤ A * (B * Real.exp (2*R*A)) := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he,shifted_zero,sub_self,zero_mul]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t => (g.shifted r t).G i j)
    (fun t => rate g.J r g.l g.w t i j) ha
    (fun x _ => (g.pair_deriv r i j x).continuousAt.continuousWithinAt)
    (fun x _ => g.pair_deriv r i j x)
  rw [g.shifted_zero,sub_zero] at he
  have hsq (i) := squared_rows hR hr hB hb i (Ioo_subset_Icc_self ht)
  have hx : rate g.J r g.l g.w t i j ≤ B * Real.exp (2*R*A) := by
    refine (rate_le g.J r g.l g.w g.bonds g.quartic (fun i => (g.volume i).le) i j t).trans ?_
    refine le_trans ?_ (comp_le (w := g.w) (fun k => (g.volume k).le)
      (g.shifted r t).symmetry hsq i j)
    exact Finset.sum_le_sum fun k _ => by rw [(g.shifted r t).symmetry k j]; exact le_rfl
  rw [mul_comm A]
  exact (div_le_iff₀ ha).mp (he.symm.le.trans hx)

theorem via_field (ha : 0 ≤ A) (hh : 0 < h) (hM : 0 ≤ M)
    (hv : ∑ i, g.w i ≤ V) (hm : ∀ i, |g.mean r A h i| ≤ M)
    (hs : ∀ i, g.r i ≤ r i ∧ r i ≤ g.r i + A*g.w i)
    (hB : 0 ≤ B) (hb : ∀ i, square g.w (g.refPair r i) ≤ B)
    (i j : I) :
    0 ≤ g.G i j - g.refPair r i j ∧
    g.G i j - g.refPair r i j ≤ A * (B * Real.exp (2*(M/h + V*M^2)*A)) := by
  have hV := (Finset.sum_nonneg (fun k _ => (g.volume k).le)).trans hv
  have hR : 0 ≤ M/h + V*M^2 := by positivity
  have hr (t : ℝ) (ht : t ∈ Icc 0 A) (k : I) :
      row g.w ((g.shifted r t).G k) ≤ M/h + V*M^2 := by
    have hv' : row g.w (g.cov r A h k) ≤ M/h :=
      (Field.susceptibility g.J (coeff r g.w A) g.l g.w g.bonds g.quartic
        (fun k => (g.volume k).le) hh k).trans
        (div_le_div_of_nonneg_right (abs_le.mp (hm k)).2 hh.le)
    have hx (l : I) : (g.shifted r t).G k l ≤ g.cov r A h k l + M^2 := by
      have he : (g.shifted r t).G k l ≤ ∫ x, x k * x l ∂g.lowLaw r A h :=
        monotone_pair g.bonds g.quartic
          (fun u => sub_le_sub_left (mul_le_mul_of_nonneg_right ht.2 (g.volume u).le) (r u))
          (fun u => mul_nonneg (g.volume u).le hh.le) k l
      have hp : g.mean r A h k * g.mean r A h l ≤ M^2 := by
        rw [sq]
        exact (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul (hm k) (hm l) (abs_nonneg _) hM))
      unfold cov
      linarith only [he,hp]
    refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hx l) (g.volume l).le).trans ?_
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    exact add_le_add hv' (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  have hupper : g.G i j ≤ (g.shifted r A).G i j :=
    monotone_pair g.bonds g.quartic (fun k => sub_le_iff_le_add.mpr (hs k).2)
      (h := 0) (fun _ => le_rfl) i j
  have hlower : g.refPair r i j ≤ g.G i j :=
    monotone_pair g.bonds g.quartic (fun k => (hs k).1) (h := 0) (fun _ => le_rfl) i j
  exact ⟨sub_nonneg.mpr hlower,
    (sub_le_sub hupper le_rfl).trans (compare_flow ha hR hr hB hb i j)⟩

end Model
end Ordered.TruePair
end
