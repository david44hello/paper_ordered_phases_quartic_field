-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairOperators
public import Ordered.Proofs.TruePairControl
public import Ordered.Proofs.TruePairSmooth

/-! Free noise traces without eigenvalue counting. Split C_a at scale
1/u. The high-resolvent part has small product with C. On the remainder
use the sup norm times the absolute row displacement. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block.Path
variable {I : Type} [Fintype I] {g : Model I} {p : Heat g} {b : Path g}
  {s a M V u : ℝ}

lemma c_le (b : Path g) (hs : 1 ≤ s) (i j : I) : b.C s i j ≤ g.C i j :=
  sub_nonneg.mp (by
    rw [← b.mixed_id hs]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (g.volume k).le (b.cpos hs i k)) (g.free_nonneg k j)))

lemma small_time (ha : 1 ≤ a) (hu : u ∈ Ioc 0 a⁻¹) :
    Real.sqrt a ≤ Real.sqrt u⁻¹ ∧ Real.sqrt u⁻¹ * u = Real.sqrt u := by
  have hu0 := hu.1
  have ha0 : 0 < a := by linarith
  have hh : a ≤ u⁻¹ := (le_inv_comm₀ ha0 hu0).mpr hu.2
  rw [Real.sqrt_inv]
  refine ⟨by rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hh, ?_⟩
  rw [← div_eq_inv_mul,div_eq_iff (Real.sqrt_pos.mpr hu0).ne',Real.mul_self_sqrt hu0.le]

theorem Regular.brown_row (h : b.Regular M) (e : HeatEquation p)
    (ha : 1 ≤ a) (hu : u ∈ Ioc 0 a⁻¹) (i : I) :
    (∑ k, g.w k * (b.C a i k * diff g.w (p.H u) (b.C a) i k)) ≤ 5*M*Real.sqrt u := by
  have hu0 := hu.1
  obtain ⟨hh,he⟩ := small_time ha hu
  have hr : 1 ≤ u⁻¹ := ha.trans ((le_inv_comm₀ (by linarith) hu0).mpr hu.2)
  have hm := h.nonneg
  let f := diff g.w (p.H u) (b.C a) i
  have hpt (k : I) :
      b.C a i k * f k ≤ b.C u⁻¹ i k * g.C k i + (2*M*Real.sqrt u⁻¹) * |f k| := by
    have hf : f k ≤ g.C k i := by
      rw [g.symmetric k i]
      exact (sub_le_self _ (Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (g.volume j).le (p.nonneg _ hu0.le i j))
          (b.cpos ha j k))).trans (b.c_le ha i k)
    have hs : |b.C a i k - b.C u⁻¹ i k| ≤ 2*M*Real.sqrt u⁻¹ := by
      apply abs_le.mpr
      constructor <;> linarith only [b.c_le ha i k,b.c_le hr i k,h.change _ ha i k,
        h.change _ hr i k,mul_le_mul_of_nonneg_left hh hm,mul_nonneg hm (Real.sqrt_nonneg u⁻¹)]
    have hv := mul_le_mul_of_nonneg_left hf (b.cpos hr i k)
    have ht := (le_abs_self ((b.C a i k - b.C u⁻¹ i k) * f k)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
    linarith only [hv,ht]
  have hk : comp g.w (b.C u⁻¹) g.C i i ≤ M*Real.sqrt u := by
    have hh' := (b.mixed_id hr i i).le.trans (h.change _ hr i i)
    rw [inv_mul_le_iff₀ hu0] at hh'
    exact hh'.trans_eq (by rw [← he]; ring)
  refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (g.volume k).le).trans ?_
  simp only [mul_add,mul_left_comm (g.w _) (2*M*Real.sqrt u⁻¹),
    Finset.sum_add_distrib,← Finset.mul_sum]
  have hl : (∑ k, g.w k * (b.C u⁻¹ i k * g.C k i)) ≤ M*Real.sqrt u := by
    simpa only [comp,mul_assoc] using hk
  have hd : absRow g.w f ≤ 2*u := b.displacement e ha hu0 i
  exact (add_le_add hl (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 2*M*Real.sqrt u⁻¹))).trans_eq (by
      linear_combination 4 * M * he)

theorem Regular.deriv_sup (h : b.Regular M) (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 1)
    (i j : I) : |b.dC a t i j| ≤ M * Real.sqrt a := by
  have hs := ha.trans (time_mem ha ht).1
  have ha0 : 0 < a := by linarith
  change |-a * b.sqC (time a t) i j| ≤ _
  rw [abs_mul,abs_neg,abs_of_pos ha0,abs_of_nonneg (b.sq_pos hs i j)]
  refine (mul_le_mul_of_nonneg_left (comp_le (fun k => (g.volume k).le)
    (b.sym _ hs) (h.square _ hs) i j) ha0.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < time a t))]
  have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (time_mem ha ht).1)
    (mul_nonneg h.nonneg (Real.sqrt_nonneg a))
  exact le_trans (by rw [mul_assoc,Real.mul_self_sqrt ha0.le,mul_comm]) he

theorem d_rows (b : Path g) (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 1)
    (i : I) : a * absRow g.w (b.dC a t i) ≤ 1 := by
  have hs := ha.trans (time_mem ha ht).1
  have ha0 : 0 < a := by linarith
  have he : absRow g.w (b.dC a t i) = a * row g.w (b.sqC (time a t) i) := by
    rw [absRow,row,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change g.w j * |-a * b.sqC (time a t) i j| = _
    rw [abs_mul,abs_neg,abs_of_pos ha0,abs_of_nonneg (b.sq_pos hs i j)]
    ring
  rw [he]
  have hh := (time_mem ha ht).1
  have hp : 0 ≤ row g.w (b.sqC (time a t) i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (g.volume j).le (b.sq_pos hs i j)
  have hq := b.sq_row hs i
  have hu := b.c_small hs i
  exact (mul_le_mul hh (mul_le_mul_of_nonneg_right hh hp) (mul_nonneg ha0.le hp)
    (ha0.le.trans hh)).trans ((mul_le_mul_of_nonneg_left hq (ha0.le.trans hh)).trans hu)

theorem d_disp (b : Path g) (e : HeatEquation p) (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hu : 0 < u) (i : I) : absRow g.w (diff g.w (p.H u) (b.dC a t) i) ≤ 2*u := by
  have hs := ha.trans (time_mem ha ht).1
  have ha0 : 0 < a := by linarith
  have he (k : I) : diff g.w (p.H u) (b.dC a t) i k =
      -a * diff g.w (p.H u) (b.sqC (time a t)) i k := by
    change diff g.w (p.H u) (fun i j => -a * b.sqC (time a t) i j) i k = _
    rw [diff,diff,mul_sub]
    congr 1
    rw [comp,comp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hh : absRow g.w (diff g.w (p.H u) (b.dC a t) i) =
      a * absRow g.w (diff g.w (p.H u) (b.sqC (time a t)) i) := by
    simp only [absRow,he,abs_mul,abs_neg,abs_of_pos ha0,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh]
  exact (mul_le_mul_of_nonneg_right (time_mem ha ht).1
    (Finset.sum_nonneg fun j _ => mul_nonneg (g.volume j).le (abs_nonneg _))).trans
    (b.sq_disp e hs hu i)

theorem Regular.noise (h : b.Regular M) (e : HeatEquation p)
    (hv : ∑ i, g.w i ≤ V) (ha : 1 ≤ a) : b.Noise p a (2*M) (20*V*M) := by
  have hm := h.nonneg
  have ha0 : 0 < a := by linarith
  have aux {T : Kernel I} (h₁ : ∀ i, a * TruePair.square g.w (T i) ≤ M * Real.sqrt a)
      (h₂ : ∀ u ∈ Ioc 0 a⁻¹, ∀ i, (∑ k, g.w k * (T i k * diff g.w (p.H u) T i k)) ≤
        5*M*Real.sqrt u) : NoiseRows p a (2*M) (20*V*M) T := by
    constructor
    · intro i
      unfold variance
      linarith only [h₁ i]
    · intro u hu
      refine (variance_trace_le ha0.le (p.sym _ hu.1.le) (p.stochastic _ hu.1.le)
        hv (by positivity) (h₂ u hu)).trans_eq ?_
      linear_combination -20 * V * M * Real.sqrt u * Real.sq_sqrt ha0.le
  constructor
  · apply aux _ (fun u hu => h.brown_row e ha hu)
    intro i
    refine (mul_le_mul_of_nonneg_left (h.square _ ha i) ha0.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr ha0),mul_assoc,
      Real.mul_self_sqrt ha0.le,mul_comm]
  intro t ht
  refine aux ?_ ?_
  · intro i
    have he : TruePair.square g.w (b.dC a t i) ≤ absRow g.w (b.dC a t i) * (M * Real.sqrt a) := by
      rw [absRow,Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.deriv_sup ha ht i j)
        (mul_nonneg (g.volume j).le (abs_nonneg _))
    refine (mul_le_mul_of_nonneg_left he ha0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (b.d_rows ha ht i)
  · intro u hu i
    have hh := small_time ha hu
    have he : (∑ k, g.w k * (b.dC a t i k * diff g.w (p.H u) (b.dC a t) i k)) ≤
        M * Real.sqrt a * absRow g.w (diff g.w (p.H u) (b.dC a t) i) := by
      rw [absRow,Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_left_comm (M * Real.sqrt a)]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (h.deriv_sup ha ht i k)
          (abs_nonneg _)))) (g.volume k).le
    refine he.trans ((mul_le_mul_of_nonneg_left (b.d_disp e ha ht hu.1 i) (by positivity)).trans ?_)
    have hu0 := hu.1
    have hle := mul_le_mul_of_nonneg_right hh.1 hu0.le
    rw [hh.2] at hle
    linarith only [mul_le_mul_of_nonneg_left hle hm,mul_nonneg hm (Real.sqrt_nonneg u)]


end Block.Path
end Ordered.TruePair
end
