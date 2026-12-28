-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleScalarAverage

/-! The centered source enjoys an integrable majorant even when the grid changes. Apply the derivative bound only after the Gaussian average. -/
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
open scoped InnerProductSpace
namespace Site
variable (B : Concrete I d q) {t : ℝ}

def slopeCost (d q : ℝ) :=
  (d+1)^2 * costAverage d (IncGaussian.K d) * (1+q^(-(1:ℝ)/4))^7

lemma tail_nonneg (ht : 1 ≤ t) : 0 ≤ TailLog.f t :=
  mul_nonneg (rpow_nonneg (zero_le_one.trans ht) _) (log_nonneg (by linarith))

lemma slope_nonneg (hd : 0 ≤ d) (hq : 1 ≤ q) : 0 ≤ slopeCost d q := by
  have hK := IncGaussian.K_nonneg d
  have hC : 0 ≤ costAverage d (IncGaussian.K d) :=
    mul_nonneg (forceCost_nn hd) (MomentShift.C_nonneg hK)
  unfold slopeCost
  positivity

lemma degree_bound (hq : 1 ≤ q) (hm : 0 ≤ m) :
    fieldSize q m ^ 7 * m ≤ (1+q^(-(1:ℝ)/4))^7 * (1+m^128) := by
  let u := max 1 m
  have hu : 1 ≤ u := le_max_left _ _
  have hm' : m ≤ u := le_max_right _ _
  have hj : fieldSize q m ≤ (1+q^(-(1:ℝ)/4))*u := by
    rw [fieldSize,add_mul,one_mul]
    exact add_le_add hu (mul_le_mul_of_nonneg_left hm' (rpow_nonneg (zero_le_one.trans hq) _))
  have hz : 0 ≤ fieldSize q m := by unfold fieldSize; positivity
  refine (mul_le_mul (pow_le_pow_left₀ hz hj 7) hm' hm
    (pow_nonneg (hz.trans hj) 7)).trans ?_
  rw [mul_pow,mul_assoc,← pow_succ]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hu (by decide : 7+1 ≤ 128)).trans ?_)
    (by positivity)
  rcases le_total 1 m with h|h
  · simp only [u,max_eq_right h,le_add_iff_nonneg_left,zero_le_one]
  · rw [show u = 1 from max_eq_left h,one_pow]
    exact le_add_of_nonneg_right (by positivity)

theorem response_bound (he : HeatEquation B.heat) (ht : q < t) (x : I → ℝ) :
    ‖response B t 0 - response B t x‖ ≤
      slopeCost d q * TailLog.f t * (1 + B.heat.size q x ^ 128) := by
  have hq := zero_lt_one.trans_le B.hq
  have hn : 0 ≤ B.heat.size q x := by rw [← B.heat.norm_J hq]; exact norm_nonneg _
  let f := fun a : ℝ => response B t (a • x)
  let f' := fun a : ℝ => D x (response B t) (a • x)
  have hd (a : ℝ) : HasDerivAt f (f' a) a := by
    have hp : HasDerivAt (fun b : ℝ => b • x) x a := by
      simpa using! ((hasDerivAt_id' a).smul_const x)
    exact (response_diff B t _).hasFDerivAt.comp_hasDerivAt a hp
  obtain ⟨a,ha,heq⟩ := exists_hasDerivAt_eq_slope f f' (zero_lt_one : (0:ℝ)<1)
    (fun a _ => (hd a).continuousAt.continuousWithinAt) (fun a _ => hd a)
  simp only [f,f',one_smul,zero_smul,sub_zero,div_one] at heq
  rw [norm_sub_rev,Real.norm_eq_abs,← heq,response_dir]
  have hK := IncGaussian.K_nonneg d
  have hC : 0 ≤ costAverage d (IncGaussian.K d) :=
    mul_nonneg (forceCost_nn B.a.heat.sizes.nonneg) (MomentShift.C_nonneg hK)
  have hF := tail_nonneg (B.hq.trans ht.le)
  have hm : fieldSize q (B.heat.size q (a • x)) ≤ fieldSize q (B.heat.size q x) := by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hq.le _))
    rw [← B.heat.norm_J hq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1,B.heat.norm_J hq]
    exact mul_le_of_le_one_left hn ha.2.le
  have hv := average_bound B he hK (fun _ _ hs h => IncGaussian.bound B he hs h) B.hq ht (a • x)
  have hw := hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (MomentShift.field_one B hq _)) hm 7) hC) hF)
  refine (Volume.pair_bound B.a.volume B.a.heat.sizes.volume (by norm_num : (2:ℝ) ≤ 128/7)
    hw (ResolventTail.norm128 B.heat B.hq x)).trans ?_
  have hb := mul_le_mul_of_nonneg_left (degree_bound B.hq hn)
    (mul_nonneg (mul_nonneg (sq_nonneg (d+1)) hC) hF)
  unfold slopeCost
  exact le_trans (le_of_eq (by ring)) (hb.trans_eq (by ring))

end Site

end Ordered.ScaleEvolution
end
