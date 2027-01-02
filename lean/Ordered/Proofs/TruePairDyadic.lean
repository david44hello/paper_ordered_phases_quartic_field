-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairBrown

/-! Derive the free row estimates from the actual dyadic blocks.
At radius r the prefix has supremum d/r and the remaining square row
is O(r). Pairing with C_s and using its stochastic row at r ≈ 1/√s
proves both estimates in (sc:rows). -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block

variable {I : Type} [Fintype I] {d s : ℝ} {g : Model I}

section Split
open Scale (prefixSum powerSlice)
variable {ref : Scale.Graph I} (h : ref.HeatBlocks d)
def cut (n : ℕ) (i j : I) := prefixSum (fun m => h.C₁ m i j) n

lemma telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, powerSlice 2 f k) = (prefixSum f n)^2 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [Finset.sum_range_succ,ih,powerSlice]; ring

lemma tail (n : ℕ) (i : I) :
    square ref.w (fun j => ref.C i j - cut h n i j) ≤ 2*Scale.Graph.sliceBound d * Scale.radius n := by
  let f (k : ℕ) := ∑ j, ref.w j * h.square.C₂ (k+n) i j
  have hs (j : I) : HasSum (fun k => h.square.C₂ (k+n) i j)
      (ref.C i j ^ 2 - cut h n i j ^ 2) := by
    have he := (hasSum_nat_add_iff' n).mpr (h.square.sumC i j)
    change HasSum _ (ref.C i j ^ 2 -
        ∑ k ∈ Finset.range n, powerSlice 2 (fun l => h.C₁ l i j) k) at he
    rw [telescope] at he
    exact he
  have hh : HasSum f (∑ j, ref.w j * (ref.C i j ^ 2 - cut h n i j ^ 2)) :=
    hasSum_sum fun j _ => (hs j).mul_left _
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (Scale.Graph.sliceBound d * Scale.radius n)
  have hu (k) : f k ≤ Scale.Graph.sliceBound d * Scale.radius n * (1/2)^k := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (h.square.leC (k+n) i j) (h.sizes.weight j)).trans
        ((h.square.row (k+n) i).trans_eq ?_)
    unfold Scale.radius
    rw [pow_add]; ring
  refine (Finset.sum_le_sum fun j _ => ?_).trans ((hasSum_le hu hh hg).trans_eq (by ring))
  refine mul_le_mul_of_nonneg_left ?_ (h.sizes.weight j)
  have hp : 0 ≤ cut h n i j := Scale.prefix_nonneg (fun k => h.nonneg k i j) _
  have hq : cut h n i j ≤ ref.C i j :=
    (h.sumC i j).summable.sum_le_tsum (Finset.range n) (fun _ _ => h.nonneg _ _ _)
      |>.trans_eq (h.sumC i j).tsum_eq
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hq)]

lemma radius_choice (hs : 1 ≤ s) :
    ∃ n, 1 / (2 * Real.sqrt s) ≤ Scale.radius n ∧ Scale.radius n ≤ 1 / Real.sqrt s := by
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (Real.one_le_sqrt.mpr hs) (by norm_num : (1:ℝ) < 2)
  refine ⟨j+1,?_⟩
  simp only [Scale.radius,one_div,inv_pow]
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  refine ⟨(inv_le_inv₀ (by positivity) (by positivity)).mpr ?_,
    (inv_le_inv₀ (by positivity) hs').mpr h₂.le⟩
  rw [pow_succ]; linarith

end Split

def freeConst (d : ℝ) := 4*d + 2*Scale.Graph.sliceBound d

theorem regular (b : Path g) {ref : Scale.Graph I} (h : ref.HeatBlocks d)
    (hw : ref.w = g.w) (hc : ref.C = g.C) : b.Regular (freeConst d) := by
  have hd := h.sizes.nonneg
  have hd' : 0 ≤ Scale.Graph.sliceBound d := by unfold Scale.Graph.sliceBound; positivity
  have step (s : ℝ) (hs : 1 ≤ s) (i j : I) :
      2 * comp g.w (b.C s) g.C i j ≤
        freeConst d / Real.sqrt s + square g.w (b.C s i) := by
    obtain ⟨n,hn,hN⟩ := radius_choice hs
    have hr := Scale.radius_pos n
    have hs0 : 0 < s := by linarith
    have hs' := Real.sqrt_pos.mpr hs0
    let r := Scale.radius n
    have hpre (k : I) : cut h n j k ≤ d / r :=
      Scale.prefix_bound hd (fun m => h.sup m j k) n
    have htail := tail h n j
    rw [hw,hc] at htail
    have hu : (d/r) * row g.w (b.C s i) ≤ 2*d / Real.sqrt s := by
      have hh : d/r ≤ d / (1 / (2*Real.sqrt s)) :=
        div_le_div_of_nonneg_left hd (by positivity) hn
      have hl : row g.w (b.C s i) ≤ 1/s :=
        (le_div_iff₀ hs0).mpr (by rw [mul_comm]; exact b.c_small hs i)
      refine (mul_le_mul hh hl (Finset.sum_nonneg fun k _ =>
        mul_nonneg (g.volume k).le (b.cpos hs i k)) (by positivity)).trans_eq ?_
      field_simp
      nlinarith [Real.sq_sqrt hs0.le]
    calc
      _ ≤ 2 * (d/r * row g.w (b.C s i)) +
          square g.w (fun k => g.C j k - cut h n j k) + square g.w (b.C s i) := by
        simp only [comp,row,square,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [g.symmetric k j]
        have := g.volume k
        have := b.cpos hs i k
        linear_combination g.w k * sq_nonneg (g.C j k - cut h n j k - b.C s i k)
          + 2*g.w k*b.C s i k*(hpre k)
      _ ≤ _ := by
        apply add_le_add_left
        have ht := htail.trans (mul_le_mul_of_nonneg_left hN (by positivity))
        unfold freeConst
        simp only [div_eq_mul_inv] at hu ht ⊢
        linarith only [hu,ht]
  have hsq (s : ℝ) (hs : 1 ≤ s) (i : I) :
      square g.w (b.C s i) ≤ freeConst d / Real.sqrt s := by
    have he : square g.w (b.C s i) ≤ comp g.w (b.C s) g.C i i := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [g.symmetric k i,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (b.c_le hs i k)
        (mul_nonneg (g.volume k).le (b.cpos hs i k))
    linarith only [he,step s hs i i]
  refine ⟨by unfold freeConst; positivity,?_,hsq⟩
  intro s hs i j
  have hs0 : 0 < s := by linarith
  have hu : comp g.w (b.C s) g.C i j ≤ freeConst d / Real.sqrt s := by
    linarith only [step s hs i j,hsq s hs i]
  rw [← b.mixed_id hs]
  refine (mul_le_mul_of_nonneg_left hu hs0.le).trans_eq ?_
  rw [← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr hs0).ne',mul_assoc,Real.mul_self_sqrt hs0.le,
    mul_comm]

end Block
end Ordered.TruePair
end
