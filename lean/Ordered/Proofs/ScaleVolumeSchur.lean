-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVolumeOrder
public import Mathlib.RingTheory.Etale.Weakly

/-! The graph kernel is a contraction after dividing by a common upper bound on its row masses. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace Volume
variable {w x y z : I → ℝ} {p r A : ℝ}

theorem jensen (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ A)
    (hr : ∑ i, w i ≤ A) (x : I → ℝ) :
    |∑ i, w i * x i|^p ≤ A^(p-1) * ∑ i, w i * |x i|^p := by
  have hp0 := zero_lt_one.trans_le hp
  let B := ∑ i, w i
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => hw i
  rcases hb.eq_or_lt with hz|hz
  · have he (i : I) : w i = 0 := le_antisymm ((Finset.single_le_sum
      (s := Finset.univ) (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans hz.ge) (hw i)
    simp [he,zero_rpow hp0.ne']
  let f (i : I) := B⁻¹ * w i
  have he : ∑ i, f i = 1 := by unfold f; rw [← Finset.mul_sum,inv_mul_cancel₀ hz.ne']
  have hj := (convexOn_rpow hp).map_sum_le
    (fun i _ => mul_nonneg (inv_nonneg.mpr hz.le) (hw i)) he
    (p := fun i => |x i|) (fun i _ => abs_nonneg _)
  have hl : |∑ i, w i * x i| ≤ ∑ i, w i * |x i| := by
    refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
    simp only [abs_mul,abs_of_nonneg (hw _)]
  simp only [smul_eq_mul,mul_assoc,← Finset.mul_sum] at hj
  let T := ∑ i, w i * |x i|^p
  have ht : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  calc
    _ ≤ (B * (B⁻¹ * ∑ i, w i * |x i|))^p := by
      rw [mul_inv_cancel_left₀ hz.ne']
      exact rpow_le_rpow (abs_nonneg _) hl hp0.le
    _ ≤ B^p * (B⁻¹ * T) := by
      rw [mul_rpow hz.le (mul_nonneg (inv_nonneg.mpr hz.le)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)))]
      exact mul_le_mul_of_nonneg_left hj (by positivity)
    _ = B^(p-1)*T := by rw [← mul_assoc,rpow_sub hz,rpow_one,div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hz.le hr (sub_nonneg.mpr hp)) ht

theorem schur (hw : ∀ i, 0 < w i) (hp : 1 ≤ p)
    {K : I → I → ℝ} (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (ha : 0 ≤ A) (hr : ∀ i, ∑ j, w j * K i j ≤ A) (x : I → ℝ) :
    lp w p (fun i => ∑ j, w j * (K i j * x j)) ≤ A * lp w p x := by
  have hp0 := zero_lt_one.trans_le hp
  have hx := nonneg hw p x
  apply (rpow_le_rpow_iff (nonneg hw _ _) (mul_nonneg ha hx) hp0).mp
  rw [power hw hp0,mul_rpow ha hx,power hw hp0]
  have hh (i : I) : |∑ j, w j * (K i j * x j)|^p ≤
      A^(p-1) * ∑ j, w j * K i j * |x j|^p := by
    simp only [← mul_assoc]
    exact jensen hp (fun j => mul_nonneg (hw j).le (hk i j)) ha (hr i) x
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hw i).le).trans ?_
  simp only [mul_left_comm (w _) (A^(p-1)),← Finset.mul_sum]
  rw [show A^p = A^(p-1)*A by
    simpa using (rpow_add_of_nonneg ha (sub_nonneg.mpr hp) zero_le_one),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr j)
    (mul_nonneg (hw j).le (by positivity : 0 ≤ |x j|^p)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hs i j]
  exact le_of_eq (by ring)

end Volume

end Ordered.ScaleEvolution
end
