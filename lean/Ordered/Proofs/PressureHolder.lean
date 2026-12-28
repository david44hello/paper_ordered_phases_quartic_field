-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureMesh

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## §23. Schatten Hölder from multiplicative singular-value inequalities

This file isolates the operator input as the inequalities for products of
the leading singular numbers (equivalently the usual exterior-power
bound). It derives the needed trace inequalities, including for zero
singular numbers, by weak log-majorization and weighted scalar AM-GM.
-/

open Finset

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hl
  have hm := mul_le_mul_of_nonneg_right hl hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hm
  linarith

/-- Weak log-majorization implies weak majorization. Only the sequence
on the left needs to be decreasing. A zero cuts off its positive prefix. -/
theorem sum_le_of_prod_le {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hdec : Antitone x)
    (hp : ∀ n, ∏ i ∈ range n, x i ≤ ∏ i ∈ range n, y i) (m : ℕ) :
    ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i := by
  let d := fun i => x i - y i
  let l := fun i => Real.log (x i) - Real.log (y i)
  suffices ∀ n, (∑ i ∈ range n, d i) ≤ 0 ∧
      (0 < x n → (∑ i ∈ range n, d i) ≤ x n * ∑ i ∈ range n, l i) by
    have h := (this m).1
    simpa only [d, sum_sub_distrib, sub_nonpos] using h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hnext := hdec (Nat.le_succ n)
    rcases (hx n).eq_or_lt with hz | hpos
    · have hd : d n ≤ 0 := by simp [d, ← hz, hy]
      rw [sum_range_succ]
      exact ⟨add_nonpos ih.1 hd, fun h => False.elim ((hz ▸ hnext : x (n + 1) ≤ 0).not_gt h)⟩
    have hxp : ∀ i ∈ range (n + 1), 0 < x i := fun i hi =>
      hpos.trans_le (hdec (Nat.le_of_lt_succ (mem_range.mp hi)))
    have hpx := prod_pos hxp
    have hpy := hpx.trans_le (hp (n + 1))
    have hyn := prod_ne_zero_iff.mp hpy.ne'
    have hlog := Real.log_le_log hpx (hp (n + 1))
    rw [Real.log_prod (fun i hi => (hxp i hi).ne'), Real.log_prod hyn] at hlog
    have hl : ∑ i ∈ range (n + 1), l i ≤ 0 := by
      simpa only [l, sum_sub_distrib, sub_nonpos] using hlog
    have ht : d n ≤ x n * l n :=
      log_tangent hpos (lt_of_le_of_ne (hy _) (hyn n (mem_range.mpr (Nat.lt_succ_self n))).symm)
    have hsum : (∑ i ∈ range (n + 1), d i) ≤ x n * ∑ i ∈ range (n + 1), l i := by
      rw [sum_range_succ, sum_range_succ, mul_add]
      exact add_le_add (ih.2 hpos) ht
    exact ⟨hsum.trans (mul_nonpos_of_nonneg_of_nonpos hpos.le hl),
      fun _ => hsum.trans (mul_le_mul_of_nonpos_right hnext hl)⟩

private theorem rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (hf i (mem_insert_self _ _))
      (prod_nonneg hs), ih hs]

/-- Finite scalar Hölder with arbitrary positive real weights summing
to one. The column masses may be upper bounds. -/
theorem weighted_product_sum {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (f : ι → ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 < z i) (hf : ∀ i ∈ s, ∀ k, 0 ≤ f i k)
    (m : ℕ) (hs : ∀ i ∈ s, ∑ k ∈ range m, f i k ≤ z i) :
    ∑ k ∈ range m, ∏ i ∈ s, f i k ^ w i ≤ ∏ i ∈ s, z i ^ w i := by
  let Z := ∏ i ∈ s, z i ^ w i
  have hZ : 0 < Z := prod_pos fun i hi => Real.rpow_pos_of_pos (hz i hi) _
  have hpoint (k : ℕ) :
      (∏ i ∈ s, f i k ^ w i) / Z ≤ ∑ i ∈ s, w i * (f i k / z i) := by
    apply le_trans _ (Real.geom_mean_le_arith_mean_weighted s w (fun i => f i k / z i)
      hw hw1 (fun i hi => div_nonneg (hf i hi k) (hz i hi).le))
    unfold Z
    rw [← prod_div_distrib]
    exact le_of_eq (prod_congr rfl (fun i hi => (Real.div_rpow (hf i hi k) (hz i hi).le _).symm))
  have htotal : (∑ k ∈ range m, ∏ i ∈ s, f i k ^ w i) / Z ≤ 1 := by
    rw [sum_div]
    refine (sum_le_sum fun k _ => hpoint k).trans ?_
    rw [sum_comm, ← hw1]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, ← sum_div]
    exact mul_le_of_le_one_right (hw i hi) ((div_le_one (hz i hi)).mpr (hs i hi))
  exact (div_le_one hZ).mp htotal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem singular_antitone (K : H →L[ℂ] H) : Antitone (singular K) := by
  intro i j hij
  unfold singular
  refine le_csInf ⟨‖K - 0‖, 0, by simp, rfl⟩ ?_
  rintro _ ⟨F, hF, rfl⟩
  exact singular_le_dist K F j (hF.trans (by exact_mod_cast hij))

/-- The multiplicative singular-value input for the tuple of segments.
No power, logarithm, sum or pressure appears in this hypothesis. -/
def LeadingProducts (U : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H) (m : ℕ) : Prop :=
  ∀ n, (∏ k ∈ range n, singular U k) ≤
    ∏ j ∈ range m, ∏ k ∈ range n, singular (A j) k

theorem LeadingProducts.finite_holder {U : H →L[ℂ] H} {A : ℕ → H →L[ℂ] H} {m : ℕ}
    (h : LeadingProducts U A m) {p : ℝ} (hp : 0 < p) (w z : ℕ → ℝ)
    (hw : ∀ j < m, 0 < w j) (hw1 : ∑ j ∈ range m, w j = 1)
    (hz : ∀ j < m, 0 < z j)
    (ht : ∀ j < m, HasSum (fun k => singular (A j) k ^ (p / w j)) (z j))
    (s : Finset ℕ) : (∑ k ∈ s, singular U k ^ p) ≤ ∏ j ∈ range m, z j ^ w j := by
  let x := fun k => singular U k ^ p
  let f := fun j k => singular (A j) k ^ (p / w j)
  let y := fun k => ∏ j ∈ range m, f j k ^ w j
  have hx : ∀ k, 0 ≤ x k := fun _ => Real.rpow_nonneg (singular_nonneg _ _) _
  have hf : ∀ j k, 0 ≤ f j k := fun _ _ => Real.rpow_nonneg (singular_nonneg _ _) _
  have hy : ∀ k, 0 ≤ y k := fun k => prod_nonneg fun j _ => Real.rpow_nonneg (hf j k) _
  have hd : Antitone x := fun i j hij =>
    Real.rpow_le_rpow (singular_nonneg _ _) (singular_antitone U hij) hp.le
  have hprod : ∀ n, ∏ k ∈ range n, x k ≤ ∏ k ∈ range n, y k := by
    intro n
    have h0 := h n
    rw [Finset.prod_comm] at h0
    have h1 := Real.rpow_le_rpow (prod_nonneg fun k _ => singular_nonneg _ _) h0 hp.le
    rw [rpow_prod _ _ _ (fun k _ => singular_nonneg _ _),
      rpow_prod _ _ _ (fun k _ => prod_nonneg fun j _ => singular_nonneg _ _)] at h1
    apply h1.trans_eq
    refine prod_congr rfl fun k _ => ?_
    rw [rpow_prod _ _ _ (fun j _ => singular_nonneg _ _)]
    unfold y f
    refine prod_congr rfl fun j hj => ?_
    rw [← Real.rpow_mul (singular_nonneg _ _), div_mul_cancel₀ _ (hw j (mem_range.mp hj)).ne']
  obtain ⟨n, hn⟩ := exists_nat_subset_range s
  have hsum : ∀ j ∈ range m, ∑ k ∈ range n, f j k ≤ z j :=
    fun j hj => sum_le_hasSum _ (fun k _ => hf j k) (ht j (mem_range.mp hj))
  calc
    _ ≤ ∑ k ∈ range n, x k := sum_le_sum_of_subset_of_nonneg hn (fun k _ _ => hx k)
    _ ≤ ∑ k ∈ range n, y k := sum_le_of_prod_le hx hy hd hprod n
    _ ≤ _ := weighted_product_sum _ w z f (fun j hj => (hw j (mem_range.mp hj)).le)
      hw1 (fun j hj => hz j (mem_range.mp hj)) (fun j _ => hf j) n hsum

/-- Reduce all varying-profile Schatten bounds to positive-length
constant segments at period L, the leading product inequalities for
their ordered products, and operator norm convergence. -/
def StepTraces.of_leading {D : Traces} {R a b : ℝ} {K : H →L[ℂ] H}
    (hR : 0 < R) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ halfTime R)
    (P : ℕ → Mesh a b) (hP : Mesh.Refines P) (hwidth : ∀ k j, j < (P k).m → 0 < (P k).width j)
    (U : ℕ → H →L[ℂ] H) (hu : Tendsto U atTop (𝓝 K))
    (A : ℕ → ℕ → H →L[ℂ] H) (hlead : ∀ k, LeadingProducts (U k) (A k) (P k).m)
    (hconst : ∀ k j, j < (P k).m →
      HasSum (fun i => singular (A k j) i ^ (halfTime R / (P k).width j))
        (D.short (rise R ((P k).t j)))) : StepTraces D R a b K where
  partitions := P
  refines := hP
  transfers := U
  convergence := hu
  finite := by
    intro k s
    have hd := sub_pos.mpr hab
    apply (hlead k).finite_holder (div_pos (halfTime_pos hR) hd)
      (fun j => (P k).width j / (b - a)) (fun j => D.short (rise R ((P k).t j)))
    · exact fun j hj => div_pos (hwidth k j hj) hd
    · rw [← Finset.sum_div, (P k).widths_sum, div_self hd.ne']
    · intro j hj
      exact D.short_pos _ (rise_mem hR (Set.Icc_subset_Icc ha hb ((P k).mem hj.le)))
    · intro j hj
      rw [div_div_div_cancel_right₀ hd.ne']
      exact hconst k j hj

end Ordered.Pressure
