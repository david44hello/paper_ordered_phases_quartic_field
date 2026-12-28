-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHeatPowers

/-! Integrate the convergence in heat time using the square-root gain in the expected 128th moment. The singular majorant has exponent minus three quarters. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

def rate (q : ℝ) (n : ℕ) (z : Sample G × ℝ) :=
  z.2 ^ (-(5:ℝ)/4) * weightedJump G n q z.2 z.1

def limitRate (P : ℝ → X × X → ℝ) (Z : Sample G × X → ℝ) (z : Sample G × ℝ) :=
  z.2 ^ (-(5:ℝ)/4) * jumpLimit G P Z z.2 z.1

lemma rate_meas (q : ℝ) (n : ℕ) : Measurable (rate G q n) := by
  have hm : Measurable (fun z : Sample G × ℝ => noise G n 0 q z.1) :=
    (noise_meas G n 0 q).comp measurable_fst
  refine (measurable_snd.pow_const _).mul ?_
  unfold weightedJump TruePair.Block.avg
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  exact (measurable_const.mul (((G n).mesh.heat.continuous_p i j).measurable.comp
    measurable_snd)).mul ((((measurable_pi_apply i).comp hm).sub
      ((measurable_pi_apply j).comp hm)).pow_const 128)

lemma limitRate_meas {P : ℝ → X × X → ℝ} {Z : Sample G × X → ℝ}
    (hp : HeatLimit G P) (hz : Measurable Z) : Measurable (limitRate G P Z) := by
  have hm : Measurable (fun p : (Sample G × ℝ) × X × X =>
      P p.1.2 p.2 * (Z (p.1.1,p.2.1)-Z (p.1.1,p.2.2))^128) := by
    exact (hp.meas.comp (show Measurable (fun p : (Sample G × ℝ) × X × X =>
      (p.2,p.1.2)) from by fun_prop)).mul
        (((hz.comp (by fun_prop)).sub (hz.comp (by fun_prop))).pow_const _)
  exact (measurable_snd.pow_const _).mul hm.stronglyMeasurable.integral_prod_right'.measurable

lemma rate_bound (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 q⁻¹) :
    (∫ z, ‖rate G q n (z,t)‖ ∂F.prob.toMeasure) ≤ jumpCap a d q * t^(-(3:ℝ)/4) := by
  have hr := rpow_nonneg ht.1.le (-(5:ℝ)/4)
  have hn (z : Sample G) : 0 ≤ rate G q n (z,t) := by
    refine mul_nonneg hr (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact mul_nonneg (mul_nonneg
      (mul_nonneg ((G n).mesh.valid.pos i).le ((G n).mesh.valid.pos j).le)
      ((G n).mesh.heat.nonneg t ht.1.le _ _)) (by positivity)
  simp_rw [Real.norm_of_nonneg (hn _)]
  simp only [rate]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (trace_bound G F hq n ht) hr).trans_eq ?_
  rw [mul_left_comm,sqrt_eq_rpow,← rpow_add ht.1]
  norm_num

theorem integrated {P : ℝ → X × X → ℝ} {Z : Sample G × X → ℝ}
    (hp : HeatLimit G P) (hq : 1 ≤ q) (hm : Measurable Z)
    (hz : Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n 0 q) Z) :
    Strong (F.prob.toMeasure.prod (volume.restrict (Ioc 0 q⁻¹))) 1 (rate G q) (limitRate G P Z) := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := q⁻¹)
    (by norm_num : (-1:ℝ) < -3/4)).1.const_mul (jumpCap a d q)
  refine Heat.integrated_L1 _ _ (rate_meas G q) (limitRate_meas G hp hm) hi ?_
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => rate_bound G F hq n ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let c := t^(-(5:ℝ)/4)
  exact (jump_limit G F hp hq hz ht.1).weight (Converges.const F.prob.toMeasure c)
    (M := |c|) (fun _ => ae_of_all _ fun _ => le_rfl)

end Grid

end Ordered.ScaleEvolution
end
