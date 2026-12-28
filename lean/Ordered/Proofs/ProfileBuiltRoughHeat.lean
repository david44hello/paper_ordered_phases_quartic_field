-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.PairBootstrap

/-! Kernel estimates for the interacting path. The products of two
resolvents, their row masses and their heat increments. All constants are
multiples of the heat constant. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built.RoughPath
open Thermal

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {T : ℝ → I → I → ℝ} {A : ℝ}

theorem resolvent (h : MarkovHeatSemigroup w L T A) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : I) :
    freeResolvent T a i j - freeResolvent T b i j =
      (b-a) * kComp w (freeResolvent T a) (freeResolvent T b) i j := by
  have hl := freeResolvent_left_inv h ha (fun y => freeResolvent T b y j) i
  have hr (y) : matAct L (fun u => freeResolvent T b u j) y =
      (if y = j then (w y)⁻¹ else 0) - b * freeResolvent T b y j := by
    linarith [freeResolvent_eq h hb y j]
  simp only [hr] at hl
  have he : (∑ y, w y * freeResolvent T a i y *
      ((if y = j then (w y)⁻¹ else 0) - b*freeResolvent T b y j + a * freeResolvent T b y j)) =
      freeResolvent T a i j - (b-a) * kComp w (freeResolvent T a) (freeResolvent T b) i j := by
    have hs (y) : w y * freeResolvent T a i y *
        ((if y = j then (w y)⁻¹ else 0) - b*freeResolvent T b y j + a * freeResolvent T b y j) =
        (if y = j then freeResolvent T a i y else 0) -
          (b-a) * (w y * freeResolvent T a i y * freeResolvent T b y j) := by
      split_ifs
      · field_simp [(h.hω y).ne']
        ring
      · ring
    simp only [hs,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,kComp,
      Finset.mul_sum]
  linarith [he.symm.trans hl]

theorem comp_nonneg (h : MarkovHeatSemigroup w L T A) (a b : ℝ) (i j : I) :
    0 ≤ kComp w (freeResolvent T a) (freeResolvent T b) i j :=
  Finset.sum_nonneg fun l _ => mul_nonneg
    (mul_nonneg (h.hω l).le (freeResolvent_nonneg h _ _)) (freeResolvent_nonneg h _ _)

theorem comp_le (h : MarkovHeatSemigroup w L T A) {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (i j : I) :
    kComp w (freeResolvent T a) (freeResolvent T b) i j ≤ 7*A*(√a)⁻¹ := by
  have hw (x) := (h.hω x).le
  have h₁ := freeResolvent_row_L2 h ha i
  have h₂ := (freeResolvent_row_L2 h (ha.trans hb) j).trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le ha)) (Real.sqrt_le_sqrt hb))
    (by linarith [h.hA₀] : 0 ≤ 7*A))
  have he : kComp w (freeResolvent T a) (freeResolvent T b) i j =
      wInner w (freeResolvent T a i) (freeResolvent T b j) :=
    Finset.sum_congr rfl fun l _ => by rw [freeResolvent_symm h b l j]
  have hp : 0 ≤ 7*A*(√a)⁻¹ := mul_nonneg (by linarith [h.hA₀]) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [he]
  refine ((le_abs_self _).trans (abs_wInner_le hw _ _)).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hp)

theorem gap (h : MarkovHeatSemigroup w L T A) {t : ℝ} (ht : 1 ≤ t) (i j : I) :
    freeResolvent T 1 i j - freeResolvent T t i j ≤ 21*A*√t := by
  have hA := h.hA₀
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (one_lt_two (α := ℝ))
  replace hn := hn.le
  induction n generalizing t with
  | zero =>
    have he : t = 1 := le_antisymm (by simpa using hn) ht
    rw [he,sub_self]
    positivity
  | succ n ih =>
    have hs : 1 ≤ √t := Real.one_le_sqrt.mpr ht
    by_cases h₂ : t ≤ 2
    · rw [resolvent h one_pos (zero_lt_one.trans_le ht)]
      have hc := comp_le h le_rfl ht i j
      rw [Real.sqrt_one,inv_one,mul_one] at hc
      have := comp_nonneg h 1 t i j
      nlinarith [mul_le_mul_of_nonneg_left hs hA.le]
    · have ha : 1 ≤ t/2 := by linarith
      have hr := ih ha (by rw [pow_succ] at hn; linarith)
      have he := resolvent h (zero_lt_one.trans_le ha) (zero_lt_one.trans_le ht) i j
      have hc := comp_le h ha (by linarith : t/2 ≤ t) i j
      have hq : 0 < √(t/2) := Real.sqrt_pos.mpr (by linarith)
      have hq' : √(t/2) * √(t/2) = t/2 := Real.mul_self_sqrt (by linarith)
      have hc' : (t-t/2) * kComp w (freeResolvent T (t/2)) (freeResolvent T t) i j ≤
          7*A*√(t/2) := by
        refine (mul_le_mul_of_nonneg_left hc (by linarith)).trans_eq ?_
        rw [show t-t/2 = √(t/2)*√(t/2) by rw [hq']; ring]
        field_simp
      have h4 : √t = √2 * √(t/2) := by
        rw [← Real.sqrt_mul (by norm_num)]
        congr 1
        ring
      have h5 : (4/3:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have h6 := mul_le_mul_of_nonneg_right h5 hq.le
      rw [← h4] at h6
      nlinarith [mul_le_mul_of_nonneg_left h6 hA.le]

theorem first_comp (h : MarkovHeatSemigroup w L T A) {t : ℝ} (ht : 1 ≤ t) (i j : I) :
    kComp w (freeResolvent T 1) (freeResolvent T t) i j ≤ 42*A*(√t)⁻¹ := by
  have hA := h.hA₀
  have hp : 0 < √t := Real.sqrt_pos.mpr (zero_lt_one.trans_le ht)
  have hq : √t*√t = t := Real.mul_self_sqrt (by linarith)
  have hk := comp_nonneg h 1 t i j
  rw [← div_eq_mul_inv,le_div_iff₀ hp]
  by_cases h₂ : t ≤ 2
  · have hc := comp_le h le_rfl ht i j
    rw [Real.sqrt_one,inv_one,mul_one] at hc
    have : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    nlinarith
  · have hg := gap h ht i j
    rw [resolvent h one_pos (zero_lt_one.trans_le ht)] at hg
    have h3 : t/2 * kComp w (freeResolvent T 1) (freeResolvent T t) i j ≤ 21*A*√t :=
      (mul_le_mul_of_nonneg_right (by linarith) hk).trans hg
    refine le_of_mul_le_mul_right ?_ hp
    nlinarith

theorem row_le (h : MarkovHeatSemigroup w L T A) {t B : ℝ} (ht : 0 < t) {f : I → ℝ}
    (hf : ∀ j, f j ≤ B) (i : I) : (∑ j, w j * freeResolvent T t i j * f j) ≤ B/t := by
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j)
    (mul_nonneg (h.hω j).le (freeResolvent_nonneg h _ _))).trans_eq ?_
  rw [← Finset.sum_mul,freeResolvent_row_sum h ht]
  ring

theorem row_abs (h : MarkovHeatSemigroup w L T A) {t B : ℝ} (ht : 0 < t) {f : I → ℝ}
    (hf : ∀ j, |f j| ≤ B) (i : I) : |∑ j, w j * freeResolvent T t i j * f j| ≤ B/t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (row_le h ht hf i)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (h.hω j).le (freeResolvent_nonneg h _ _))]

/-- The free variance of the smoothed field. -/
theorem smoothed (h : MarkovHeatSemigroup w L T A) {t : ℝ} (ht : 1 ≤ t) (i j : I) :
    kComp w (freeResolvent T t) (kComp w (freeResolvent T 1) (freeResolvent T t)) i j ≤
      42*A*(√t)⁻¹/t :=
  row_le h (zero_lt_one.trans_le ht) (fun l => first_comp h ht l j) i

/-- The covariance of the free path. -/
theorem free_covariance (h : MarkovHeatSemigroup w L T A) {t : ℝ} (ht : 1 ≤ t) (i j : I) :
    (t-1)^2 * kComp w (freeResolvent T t) (kComp w (freeResolvent T 1) (freeResolvent T t)) i j +
      (t-1) * kComp w (freeResolvent T t) (freeResolvent T t) i j =
        freeResolvent T 1 i j - freeResolvent T t i j := by
  have ht' := zero_lt_one.trans_le ht
  have he : (t-1) * kComp w (freeResolvent T t)
      (kComp w (freeResolvent T 1) (freeResolvent T t)) i j =
      kComp w (freeResolvent T t) (freeResolvent T 1) i j -
        kComp w (freeResolvent T t) (freeResolvent T t) i j := by
    rw [kComp,kComp,kComp,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_sub,resolvent h one_pos ht' l j]
    unfold kComp
    ring
  have hr := resolvent h ht' one_pos i j
  linear_combination (t-1)*he + hr

end Ordered.Profile.Built.RoughPath
end
