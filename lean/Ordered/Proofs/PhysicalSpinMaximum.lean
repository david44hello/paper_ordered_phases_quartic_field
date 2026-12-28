-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairMean
public import Ordered.Proofs.BulkIBP

/-! A comparison principle for finite Gibbs moments as functions of
the bare quadratic coefficients. The forward coordinate speed is 8 lᵢ.
A decaying exponential turns the zero-order part into a strictly
diagonally dominant matrix, even at negative bare masses. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
open Ordered.TruePair
namespace Mass

variable {I : Type} [Fintype I]
open Filter

structure System (I : Type) where
  J : I → I → ℝ
  l : I → ℝ
  nonneg : ∀ i j, 0 ≤ J i j
  sym : ∀ i j, J i j = J j i
  pos : ∀ i, 0 < l i

namespace System
variable (g : System I)

def step (q : I → ℝ) (i : I) (t : ℝ) (j : I) := q j + t * (8*g.l j * Bulk.Pair.delta i j)

omit [Fintype I] in
@[simp] theorem step_zero (q : I → ℝ) (i : I) : g.step q i 0 = q := by
  funext j; simp [step]

def pivot (i : I) := (∑ j, g.J i j) + 1
def barrier (q : I → ℝ) :=
  Real.exp (-(∑ i, (q i - pivot g i)^2 / (16*g.l i)))

lemma barrier_pos (q) : 0 < barrier g q := Real.exp_pos _

lemma barrier_cont : Continuous (barrier g) := by unfold barrier; fun_prop

lemma barrier_deriv (q : I → ℝ) (i : I) :
    HasDerivAt (fun t => barrier g (g.step q i t))
      (barrier g q * (pivot g i - q i)) 0 := by
  have he (j : I) : HasDerivAt
      (fun t => (g.step q i t j - pivot g j)^2 / (16*g.l j))
      (Bulk.Pair.delta i j * (q j - pivot g j)) 0 := by
    have ht : HasDerivAt (fun t => g.step q i t j) (8*g.l j * Bulk.Pair.delta i j) 0 := by
      simpa only [one_mul] using!
        ((hasDerivAt_id' (0:ℝ)).mul_const (8*g.l j * Bulk.Pair.delta i j)).const_add (q j)
    convert! (((ht.sub_const (pivot g j)).pow 2).div_const (16*g.l j)) using 1
    rw [step_zero]
    norm_num
    field_simp [(g.pos j).ne']
    ring
  have hh := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => he j).neg.exp
  simpa only [Pi.neg_apply,step_zero,barrier,Bulk.Pair.delta,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,neg_sub] using! hh

/-- A negative minimum can be sought inside a compact box. -/
lemma box (r : I → ℝ) {B y : ℝ} (hb : 0 < B) (hy : y < 0) :
    ∃ u : I → ℝ, r ≤ u ∧ ∀ q : I → ℝ, ∀ i, u i ≤ q i → -B * barrier g q > y := by
  let D := 1 + |Real.log (-y/B)|
  have hd : 0 < D := by unfold D; positivity
  refine ⟨fun i => max (r i) (pivot g i + Real.sqrt (16*g.l i*D)),
    fun i => le_max_left _ _,?_⟩
  intro q i hi
  have hp := g.pos i
  have ht : Real.sqrt (16*g.l i*D) ≤ q i - pivot g i := by
    linarith [(le_max_right _ _).trans hi]
  have hq : D ≤ (q i - pivot g i)^2 / (16*g.l i) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.sq_sqrt (by positivity : 0 ≤ 16*g.l i*D),
      pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2]
  have hm := hq.trans (Finset.single_le_sum
    (f := fun j => (q j - pivot g j)^2 / (16*g.l j))
    (fun j _ => div_nonneg (sq_nonneg _) (by have := g.pos j; positivity)) (Finset.mem_univ i))
  have he : barrier g q < -y/B := by
    rw [barrier,← Real.lt_log_iff_exp_lt (div_pos (neg_pos.mpr hy) hb)]
    unfold D at hm
    linarith [(abs_le.mp (le_refl |Real.log (-y/B)|)).1]
  linarith [(lt_div_iff₀ hb).mp he]

def flux (d : (I → ℝ) → I → ℝ) (q : I → ℝ) (i : I) (X : I → ℝ) :=
  (q i + 4*g.l i*d q i)*X i - ∑ j, g.J i j * X j

def Equation (d F S : (I → ℝ) → I → ℝ) : Prop :=
  ∀ q i, HasDerivAt (fun t => F (g.step q i t) i) (flux g d q i (F q) - S q i) (0:ℝ)

theorem comparison {d F S : (I → ℝ) → I → ℝ} {r : I → ℝ}
    (hd : ∀ q i, 0 ≤ d q i) (he : Equation g d F S) (hs : ∀ q ≥ r, ∀ i, 0 ≤ S q i)
    (hc : ∀ i, ContinuousOn (fun q => F q i) (Ici r))
    (hb : ∃ B, 0 < B ∧ ∀ q ≥ r, ∀ i, -B ≤ F q i) (i : I) :
    0 ≤ F r i := by
  by_contra! hi
  let z := fun q j => barrier g q * F q j
  have hn : z r i < 0 := mul_neg_of_pos_of_neg (barrier_pos g _) hi
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨u,hu,hbox⟩ := box g r hB hn
  have hmin (j : I) : ∃ x ∈ Icc r u, ∀ y ∈ Icc r u, z x j ≤ z y j := by
    obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu)
      ((barrier_cont g).continuousOn.mul ((hc j).mono Icc_subset_Ici_self))
    exact ⟨x,hx,fun y hy => h hy⟩
  choose x hx hleast using hmin
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_min_image (fun j => z (x j) j) ⟨i,Finset.mem_univ i⟩
  let q := x k
  have hq : q ∈ Icc r u := hx k
  have hm (j) : z q k ≤ z q j := (hk j (Finset.mem_univ _)).trans (hleast j q hq)
  have ht : z q k ≤ z r i := (hk i (Finset.mem_univ _)).trans (hleast i r (left_mem_Icc.mpr hu))
  have hneg : F q k < 0 := neg_of_mul_neg_right (ht.trans_lt hn) (barrier_pos g q).le
  have hlt : q k < u k := by
    by_contra! h
    have hl := mul_le_mul_of_nonneg_left (hb q hq.1 k) (barrier_pos g q).le
    unfold z at ht
    linarith only [ht,hl,hbox q k h]
  have hp := g.pos k
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), g.step q k t ∈ Icc r u := by
    have hsmall : 0 < (u k - q k) / (8*g.l k) := by
      exact div_pos (sub_pos.mpr hlt) (by positivity)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsmall)] with t ht hs'
    have hs'' := (lt_div_iff₀ (by positivity : 0 < 8*g.l k)).mp hs'
    constructor
    · intro j
      by_cases h : k = j
      · subst j; simp only [step,Bulk.Pair.delta,ite_true,mul_one]
        exact (hq.1 k).trans (le_add_of_nonneg_right (mul_nonneg ht.out.le (by positivity)))
      simpa [step,Bulk.Pair.delta,h] using hq.1 j
    · intro j
      by_cases h : k = j
      · subst j; simp only [step,Bulk.Pair.delta,ite_true,mul_one]; linarith
      simpa [step,Bulk.Pair.delta,h] using hq.2 j
  have hz := (barrier_deriv g q k).mul (he q k)
  have hz' := hz.tendsto_slope_zero_right
  have hder := ge_of_tendsto hz' (by
    filter_upwards [hnear,self_mem_nhdsWithin] with t ht' ht0
    simp only [Pi.mul_apply,zero_add,step_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht0.out.le) (sub_nonneg.mpr (hleast k _ ht')))
  simp only [step_zero,flux,pivot] at hder
  have hl : (∑ j, g.J k j) * F q k ≤ ∑ j, g.J k j * F q j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left (hm j) (barrier_pos g q)) (g.nonneg k j)
  have hf := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hp.le (hd q k)) hneg.le
  have hbad := hs q hq.1 k
  have hbp := barrier_pos g q
  linarith only [hder,mul_le_mul_of_nonneg_left hl hbp.le,
    mul_nonpos_of_nonneg_of_nonpos hbp.le hf,mul_nonneg hbp.le hbad,
    mul_neg_of_pos_of_neg hbp hneg]

end System
end Mass
end Ordered.PhysicalSpin
end
