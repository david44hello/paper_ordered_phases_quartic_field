-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! The logarithmic power tail in the estimate of the third polynomial. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Ordered.ScaleEvolution

open Real
namespace TailLog

def a : ℝ := -(1:ℝ)/4 + 9/(2*128)

def f (t : ℝ) := t^(a-1) * log (2*t)

def K : ℝ := -(1/a) + 1/a^2 * (log 2)⁻¹

theorem K_nonneg : 0 ≤ K := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  unfold K
  exact add_nonneg (by norm_num [a]) (by positivity)

def primitive (t : ℝ) := t^a * log (2*t) / a - t^a / a^2

theorem primitive_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt primitive (f t) t := by
  have ha : a ≠ 0 := by norm_num [a]
  have hp := Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')
  have hd : HasDerivAt (fun x : ℝ => 2*x) 2 t := hasDerivAt_const_mul _
  have hl := hd.log (show 2*t ≠ 0 by positivity)
  unfold primitive
  refine (((hp.mul hl).div_const a).sub (hp.div_const (a^2))).congr_deriv ?_
  rw [f,rpow_sub ht,rpow_one]
  field_simp [ha,ht.ne']
  ring

theorem power_log_limit :
    Tendsto (fun t : ℝ => t^a * log (2*t)) atTop (𝓝 0) := by
  have hp := tendsto_rpow_neg_atTop (y := -(a+1/8)) (by norm_num [a])
  rw [neg_neg] at hp
  have hu := hp.const_mul ((2:ℝ)^((1:ℝ)/8) / (1/8))
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht' := zero_lt_one.trans_le ht
  have hl : 0 ≤ log (2*t) := log_nonneg (by linarith)
  have hb := log_le_rpow_div (x := 2*t) (ε := 1/8) (by positivity) (by norm_num)
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht'.le a) hl)]
  refine (mul_le_mul_of_nonneg_left hb (rpow_nonneg ht'.le a)).trans_eq ?_
  rw [mul_rpow (by norm_num) ht'.le,rpow_add ht']
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  have hp := tendsto_rpow_neg_atTop (y := -a) (by norm_num [a])
  rw [neg_neg] at hp
  unfold primitive
  simpa only [zero_div,sub_zero] using
    (power_log_limit.div_const a).sub (hp.div_const (a^2))

theorem bound {s : ℝ} (hs : 1 ≤ s) :
    IntegrableOn f (Set.Ioi s) ∧
      (∫ t in Set.Ioi s, f t) ≤ K * s^a * Real.log (2*s) := by
  have hp := zero_lt_one.trans_le hs
  have hd (t : ℝ) (ht : t ∈ Ici s) : HasDerivAt primitive (f t) t :=
    primitive_deriv (hp.trans_le (mem_Ici.mp ht))
  have hn (t : ℝ) (ht : t ∈ Ioi s) : 0 ≤ f t := by
    have ht' := hs.trans (mem_Ioi.mp ht).le
    unfold f
    exact mul_nonneg (rpow_nonneg (zero_le_one.trans ht') _) (log_nonneg (by linarith))
  have hi : IntegrableOn f (Ioi s) :=
    integrableOn_Ioi_deriv_of_nonneg' hd hn primitive_limit
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi primitive_limit,zero_sub,primitive,neg_sub]
  calc
    _ ≤ s^a / a^2 * ((log 2)⁻¹ * log (2*s)) - s^a * log (2*s) / a :=
      sub_le_sub (le_mul_of_one_le_right (by positivity) (Site.log_bound hs)) le_rfl
    _ = _ := by unfold K; ring

end TailLog

end Ordered.ScaleEvolution
end
