-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSmoothing

/-! The local cubic bound follows by splitting at a threshold which dominates the volume norm and the fourth root of the scale. -/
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
namespace Polynomial
variable {w x y : I → ℝ} {A L : ℝ}

theorem cubic (hw : ∀ i, 0 < w i) (hd : 0 ≤ d) (hv : ∑ i, w i ≤ d)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hx : ∑ i, w i * x i ^ 128 ≤ L^128)
    (hy : ∀ i, |y i| ≤ A * (max L |x i|)^3) :
    Volume.lp w (128/3) y ≤ (d+1) * A * L^3 := by
  let p := (128:ℝ)/3
  have hp : 1 ≤ p := by unfold p; norm_num
  have hp0 := zero_lt_one.trans_le hp
  have he (a : ℝ) (ha : 0 ≤ a) : (a^3)^p = a^128 := by
    rw [← rpow_natCast_mul ha,show ((3:ℕ):ℝ) * p = ((128:ℕ):ℝ) by unfold p; norm_num,rpow_natCast]
  have hb (i) : |y i|^p ≤ A^p*(L^128 + x i^128) := by
    refine (rpow_le_rpow (abs_nonneg _) (hy i) hp0.le).trans ?_
    rw [mul_rpow hA (by positivity),he _ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total L |x i| with h|h
    · rw [max_eq_right h,(show Even 128 by decide).pow_abs]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  change Volume.lp w p y ≤ _
  apply (rpow_le_rpow_iff (Volume.nonneg hw _ _) (by positivity) hp0).mp
  rw [Volume.power hw hp0, mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) hA,he L hL]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hb i) (hw i).le).trans ?_
  simp_rw [mul_left_comm (w _) (A^p), mul_add (w _),← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.sum_mul]
  have hu : (∑ i, w i)*L^128 + (∑ i, w i*x i^128) ≤ (d+1)^p * L^128 := by
    refine (add_le_add (mul_le_mul_of_nonneg_right hv (by positivity)) hx).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (self_le_rpow_of_one_le (by linarith) hp) (by positivity)
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A^p)).trans_eq (by ac_rfl)

def amplitude (d c b : ℝ) := 4*d * (1+3*c) + 2*b

lemma local_bound {a₀ D₀ b₀ a b : ℝ} (h : 1 ≤ L)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hl : |a₀| ≤ d) (hD : |D₀| ≤ c*L^2) (hr : |b₀| ≤ b) (ha : |a| ≤ L) :
    |4*a₀*(a^3-3*D₀*a) + 2*b₀*a| ≤ amplitude d c b * L^3 := by
  have hL := zero_lt_one.trans_le h
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4:ℝ),abs_mul (2*b₀),abs_mul (2:ℝ),
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |a^3-3*D₀*a| ≤ L^3 + 3*(c*L^2)*L := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) ha _)
      (mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) ha (abs_nonneg _) (by positivity))
  have hf : |a| ≤ L^3 := ha.trans (le_self_pow₀ h (by decide))
  exact (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) he (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hf (abs_nonneg _) (by positivity))).trans_eq
      (by unfold amplitude;ring)

end Polynomial

end Ordered.ScaleEvolution
end
