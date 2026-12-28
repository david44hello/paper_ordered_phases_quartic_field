-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalCubic

/-! Section 21. The bound on the omitted images is integrable at
the origin and independent of all three side lengths. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.Thermal.Rectangular
open Varying Ordered.LineWalk Ordered.FiniteParts

variable {N M L : ℕ} [NeZero N] [NeZero M] [NeZero L] {ε u : ℝ}

def bound := 3 * Fold.allowance 6 512

namespace Shape
variable (P : Shape N M L ε)
include P

theorem heat_error (hu : 0 < u) (x : Cell N M L) :
    kernel ε u 0 x - small ε u (lift x 0).1 (lift x 0).2.1 (lift x 0).2.2 ∈
      Icc 0 (3 * (16*u*(6*(1+(√u)⁻¹)) * (512*(1+u⁻¹)))) := by
  have h := algebra
    (LineWalk.nonneg P.step hu.le x.1.valMinAbs)
    (LineWalk.nonneg P.step hu.le x.2.1.valMinAbs)
    (LineWalk.nonneg P.step hu.le x.2.2.valMinAbs)
    (rem_bound P.n P.step P.hp hu x.1)
    (rem_bound P.m P.step P.hq hu x.2.1)
    (rem_bound P.l P.step P.hr hu x.2.2)
    (two_axes P.m P.l P.step P.hq P.hr hu x.2.1 x.2.2)
    (two_axes P.n P.l P.step P.hp P.hr hu x.1 x.2.2)
    (two_axes P.n P.m P.step P.hp P.hq hu x.1 x.2.1)
  simpa only [lift,axis,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] using! h

theorem central (x : Cell N M L) :
    |periodic ε x - green ε (lift x 0)| ≤ bound := by
  let f := fun u => integrand ε u (lift x 0)
  have hi : IntegrableOn f (Ioi (0:ℝ)) := by
    refine (P.integrable x).mono' (measurable_int P.step _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := hu
    have h0 : 0 ≤ f u := mul_nonneg (exp_pos _).le
      (mul_nonneg (LineWalk.nonneg P.step h.le _)
        (mul_nonneg (LineWalk.nonneg P.step h.le _) (LineWalk.nonneg P.step h.le _)))
    rw [Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (P.heat_error h x).1) (exp_pos _).le
  have hj := integral_Ioi_two_mul_add_one_exp.1
  have hk := integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.1.const_mul (exp 1)
  have hnn : green ε (lift x 0) ≤ periodic ε x :=
    le_hasSum (P.sum_green x) 0 (fun _ _ => green_nn P.step _)
  rw [abs_of_nonneg (sub_nonneg.mpr hnn)]
  change (∫ u in Ioi (0:ℝ), exp (-1*u) * kernel ε u 0 x) - (∫ u in Ioi (0:ℝ), f u) ≤ _
  rw [← integral_sub (P.integrable x) hi]
  refine le_trans (integral_mono_ae ((P.integrable x).sub hi)
    (((hj.add hk).const_mul (8*6*512)).const_mul 3) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : 0 < u := hu
    simp only [Pi.add_apply,f,integrand,← mul_sub]
    refine (mul_le_mul_of_nonneg_left (P.heat_error h x).2 (exp_pos _).le).trans ?_
    rw [mul_left_comm _ (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (Fold.scalar h (by norm_num : (0:ℝ) < 6)
      (by norm_num : (0:ℝ) < 512)) (by norm_num)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_const_mul,integral_add hj hk,integral_const_mul,
      integral_Ioi_two_mul_add_one_exp.2,integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.2]
    exact le_rfl

end Shape
end Ordered.Thermal.Rectangular
end
