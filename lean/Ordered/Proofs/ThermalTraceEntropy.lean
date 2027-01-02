-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceMarginal
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Absolute integrability of the endpoint entropy. The square
roots of the densities are bounded by integrable quartic factors, so
no pointwise lower bound on the strip normalizers is required. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

open Real

private theorem xlog_int {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {c : ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hg : Integrable g μ) (h₁ : ∀ x, √(f x) ≤ g x) (h₂ : ∀ x, g x ≤ c) :
    Integrable (fun x => f x * log (f x)) μ := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hi : Integrable (fun x => √(f x)) μ :=
    hg.mono' hf.sqrt.aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (h₁ x))
  refine (hi.mul_const (2*b)).mono'
    (Real.continuous_mul_log.measurable.comp hf).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have ht : ‖√(f x) * log (√(f x))‖ ≤ b :=
    hb _ ⟨Real.sqrt_nonneg _,(h₁ x).trans (h₂ x)⟩
  have he : f x * log (f x) = (√(f x)*2) * (√(f x) * log (√(f x))) := by
    rw [Real.log_sqrt (hn x)]
    linear_combination -(log (f x)) * Real.sq_sqrt (hn x)
  change ‖f x * log (f x)‖ ≤ √(f x) * (2*b)
  rw [he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ √(f x)*2),← mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

namespace Action
variable {I : Type} [Fintype I] (D : Action I) (m : ℕ)

theorem p_log : Integrable (fun q => D.p m q * log (D.p m q)) volume := by
  obtain ⟨c,hc,hb⟩ := D.ψ_bounded
  let k := D.scale m / √(D.trace m)
  have hk : 0 ≤ k := div_nonneg (D.scale_nn _) (Real.sqrt_nonneg _)
  refine xlog_int (g := fun q : Pair I => k * (D.ψ q.1 * D.ψ q.2)) (c := k * (c*c))
    (D.p_meas m) (fun q => (D.p_pos m q).le) ((D.ψ_int.mul_prod D.ψ_int).const_mul k)
    (fun q => ?_) (fun q => ?_)
  · rw [p,square,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (D.B_pos _ _ _).le]
    apply le_trans (div_le_div_of_nonneg_right (D.B_le _ _ _) (Real.sqrt_nonneg _))
    unfold k
    exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hb _) (hb _) (D.ψ_pos _).le hc.le) hk

theorem marginal_log :
    Integrable (fun x => D.marginal m x * log (D.marginal m x)) volume := by
  obtain ⟨c,hc,hb⟩ := D.ψ_bounded
  let k := D.scale m ^ 2 * (∫ y, D.ψ y ^ 2) / D.trace m
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)) (D.trace_pos _).le
  refine xlog_int (g := fun x => √k * D.ψ x) (c := √k * c)
    (D.marginal_meas m) (fun x => (D.marginal_pos _ _).le) (D.ψ_int.const_mul _)
    (fun x => ?_) (fun x => mul_le_mul_of_nonneg_left (hb x) (Real.sqrt_nonneg _))
  have he : D.marginal m x ≤ k * D.ψ x ^ 2 := by
    rw [marginal]
    let b := (D.scale m * D.ψ x)^2 / D.trace m
    refine (integral_mono (D.p_row m x) (D.ψ_sq.const_mul b) (fun y => ?_)).trans_eq ?_
    · change D.B m x y ^ 2 / D.trace m ≤ b * D.ψ y ^ 2
      rw [show b * D.ψ y ^ 2 = (D.scale m * D.ψ x * D.ψ y)^2 / D.trace m by
        unfold b; ring]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (D.B_pos _ _ _).le
        (D.B_le _ _ _) _) (D.trace_pos _).le
    · rw [integral_const_mul]
      unfold b k
      ring
  exact (Real.sqrt_le_sqrt he).trans_eq (by
    rw [Real.sqrt_mul hk,Real.sqrt_sq (D.ψ_pos _).le])

theorem first_log :
    Integrable (fun q : Pair I => D.p m q * log (D.marginal m q.1)) volume := by
  have hm : Measurable (fun q : Pair I => D.p m q * log (D.marginal m q.1)) :=
    (D.p_meas m).mul (((D.marginal_meas m).comp measurable_fst).log)
  change Integrable _ (volume.prod volume)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (D.p_row m x).mul_const (log (D.marginal m x)),?_⟩
  refine (D.marginal_log m).norm.congr (ae_of_all _ fun x => ?_)
  change ‖D.marginal m x * log (D.marginal m x)‖ =
    ∫ y, ‖D.p m (x,y) * log (D.marginal m x)‖
  simp only [norm_mul,Real.norm_of_nonneg (D.p_pos _ _).le,
    Real.norm_of_nonneg (D.marginal_pos _ _).le,integral_mul_const]
  rfl

theorem second_log :
    Integrable (fun q : Pair I => D.p m q * log (D.marginal m q.2)) volume := by
  refine (D.first_log m).swap.congr (ae_of_all _ fun q => ?_)
  exact congrArg (· * log (D.marginal m q.2)) (D.p_symm m q.2 q.1)

def logRatio (q : Pair I) :=
  log (D.p m q / (D.marginal m q.1 * D.marginal m q.2))

def info := ∫ q, D.p m q * D.logRatio m q

theorem info_int : Integrable (fun q => D.p m q * D.logRatio m q) volume := by
  refine ((D.p_log m).sub ((D.first_log m).add (D.second_log m))).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply,Pi.add_apply,logRatio,Real.log_div (D.p_pos m q).ne'
    (mul_pos (D.marginal_pos _ _) (D.marginal_pos _ _)).ne',
    Real.log_mul (D.marginal_pos _ _).ne' (D.marginal_pos _ _).ne',mul_sub,mul_add]

end Action
end Ordered.ThermalTrace
end
