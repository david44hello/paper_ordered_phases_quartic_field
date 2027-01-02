-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairTrace
public import Ordered.Proofs.TruePairGaussian
public import Ordered.Proofs.TruePairResolvent

/-! Deterministic estimates for the trace against heat. For symmetric
stochastic H the averaged difference kernel factors as 2 Tᵀ(I-H)T.
The two factors are estimated using different row bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block

variable {I : Type} [Fintype I] {g : Model I} {w : I → ℝ} {H T B : I → I → ℝ}
  {V L R U : ℝ}

def diff (w : I → ℝ) (H T : I → I → ℝ) (i k : I) := T i k - comp w H T i k
def absRow (w f : I → ℝ) := ∑ i, w i * |f i|

lemma mul_avg (hr : ∀ i, row w (H i) = 1) (f : I → ℝ) :
    avg w H (fun i _ => f i) = row w f := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  simp only [mul_assoc,← Finset.mul_sum]
  have h := hr i
  unfold row at h
  rw [h,one_mul]

lemma flip_avg (hs : ∀ i j, H i j = H j i) (w : I → ℝ) (f : I → I → ℝ) :
    avg w H (fun i j => f j i) = avg w H f := by
  unfold avg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i,mul_comm (w j)]

lemma factor_gram (hs : ∀ i j, H i j = H j i) (hr : ∀ i, row w (H i) = 1)
    (T : I → I → ℝ) (k l : I) :
    gram w H T k l = 2 * ∑ i, w i * T i k * diff w H T i l := by
  let f := fun i j => T i k * T i l - T i k * T j l
  have he : gram w H T k l = avg w H f + avg w H (fun i j => f j i) := by
    simp only [gram,avg,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold f; ring
  rw [he,flip_avg hs w f,← two_mul]
  congr 1
  have hm : avg w H f = row w (fun i => T i k * T i l) -
      avg w H (fun i j => T i k * T j l) := by
    rw [← mul_avg hr]
    simp only [avg,f,mul_sub,Finset.sum_sub_distrib]
  rw [hm,row,avg,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diff,mul_sub,comp,Finset.mul_sum,← mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma commute_three (f : I → I → I → ℝ) :
    (∑ k, ∑ l, ∑ i, f k l i) = ∑ i, ∑ l, ∑ k, f k l i := by
  have he (k) : (∑ l, ∑ i, f k l i) = ∑ i, ∑ l, f k l i := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma absTrace_le (hs : ∀ i j, H i j = H j i) (hr : ∀ i, row g.w (H i) = 1)
    (hv : ∑ i, g.w i ≤ V) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (ht : ∀ i, absRow g.w (T i) ≤ R)
    (hu : ∀ i, absRow g.w (diff g.w H T i) ≤ U) :
    absTrace g.w H T ≤ V*(2*R*U) := by
  calc
    _ ≤ ∑ k, ∑ l, ∑ i, g.w i * (2 * (g.w k * |T i k|) * (g.w l * |diff g.w H T i l|)) := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      rw [factor_gram hs hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs ..) (by norm_num : (0:ℝ) ≤ 2))
        (mul_nonneg (g.volume k).le (g.volume l).le)).trans_eq ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul,abs_mul,abs_of_pos (g.volume i)]
      ring
    _ = ∑ i, g.w i * (2 * absRow g.w (T i) * absRow g.w (diff g.w H T i)) := by
      rw [commute_three]
      simp only [absRow,Finset.mul_sum,Finset.sum_mul]
    _ ≤ _ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*R*U))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left (ht i) (by norm_num)) (hu i)
          (Finset.sum_nonneg fun j _ => mul_nonneg (g.volume j).le (abs_nonneg _)) (by positivity))
        (g.volume i).le

lemma trace_le (hs : ∀ i j, H i j = H j i) (hr : ∀ i, row g.w (H i) = 1)
    (hv : ∑ i, g.w i ≤ V) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (ht : ∀ i j, |comp g.w T g.C i j| ≤ L)
    (hu : ∀ i, absRow g.w (diff g.w H T i) ≤ U) :
    trace g.w H T g.C ≤ V*(2*L*U) := by
  calc
    _ = ∑ i, g.w i * (2 * ∑ l, g.w l * (comp g.w T g.C i l * diff g.w H T i l)) := by
      rw [trace_eq]
      simp only [avg,factor_gram hs hr,Finset.mul_sum,Finset.sum_mul,comp]
      rw [commute_three]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    _ ≤ _ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*L*U))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (g.volume i).le
      rw [mul_assoc 2 L]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left (hu i) hL))
        (by norm_num)
      rw [absRow,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm L]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (ht i j) (abs_nonneg _)))) (g.volume j).le

lemma variance_trace (hs : ∀ i j, H i j = H j i) (hr : ∀ i, row g.w (H i) = 1)
    (a : ℝ) (T : I → I → ℝ) :
    avg g.w H (fun i j => variance a g.w (fun k => T i k - T j k)) =
      4 * a * ∑ i, g.w i * ∑ k, g.w k * (T i k * diff g.w H T i k) := by
  have he : avg g.w H (fun i j => variance a g.w (fun k => T i k - T j k)) =
      2 * a * ∑ k, g.w k * gram g.w H T k k := by
    simp only [variance,avg,square,gram,Finset.mul_sum]
    rw [commute_three]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [he]
  simp only [factor_gram hs hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma variance_trace_le {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i j, H i j = H j i) (hr : ∀ i, row g.w (H i) = 1)
    (hv : ∑ i, g.w i ≤ V) (hL : 0 ≤ L)
    (ht : ∀ i, (∑ k, g.w k * (T i k * diff g.w H T i k)) ≤ L) :
    avg g.w H (fun i j => variance a g.w (fun k => T i k - T j k)) ≤
      4*a*(V*L) := by
  rw [variance_trace hs hr]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right hv hL)) (by positivity)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (g.volume i).le


end Block
end Ordered.TruePair
end
