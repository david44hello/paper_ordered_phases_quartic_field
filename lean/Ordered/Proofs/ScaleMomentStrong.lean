-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFieldInMeasure
public import Ordered.Proofs.ScaleGaussianPower
public import Mathlib.Algebra.Order.Star.Real

/-! A uniform bound on the second integral of a sequence upgrades convergence in measure to integral convergence, also for powers. -/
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
namespace Moments
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : ℕ → X → ℝ} {g : X → ℝ}

theorem strong_one (hf : Converges μ f g) {K : ℝ}
    (hi : ∀ n, Integrable (fun x => f n x ^ 2) μ)
    (hb : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ K) : Strong μ 1 f g := by
  let C := ENNReal.ofReal (K ^ ((2:ℝ)⁻¹))
  have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hn (n : ℕ) : eLpNorm (f n) 2 μ ≤ C := by
    have hm := (memLp_two_iff_integrable_sq (hf.meas n).aestronglyMeasurable).mpr (hi n)
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,rpow_two,sq_abs]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun x => sq_nonneg _) (hb n) (by norm_num))
  have hu (n : ℕ) (s : Set X) :
      eLpNorm (f n) 1 (μ.restrict s) ≤ C * (μ s)^((1:ℝ)/2) := by
    have hv := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (hf.meas n).aestronglyMeasurable.restrict (μ := μ.restrict s)
    rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
      show (1:ℝ)/1-1/2 = 1/2 by norm_num] at hv
    exact hv.trans (mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hn n)) le_rfl)
  have hu' : UniformIntegrable f 1 μ := by
    refine ⟨?_,?_⟩
    · have ht := ENNReal.Tendsto.const_mul (a := C)
        ((ENNReal.continuous_rpow_const (y := (1:ℝ)/2)).tendsto 0) (Or.inr hC)
      rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2),mul_zero] at ht
      refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε =>
        iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_)
      exact (hu n s).trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs (by norm_num)))
    · have hv (n) : eLpNorm (f n) 1 μ ≤ C * (μ univ)^((1:ℝ)/2) := by simpa using hu n univ
      exact (iSup_le hv).trans_lt (ENNReal.mul_lt_top hC.lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
  have hg := hu'.memLp_of_tendstoInMeasure hf.lim one_ne_zero
  exact ⟨hf.meas,fun n => hu'.memLp one_ne_zero n,hg,tendsto_Lp_finite_of_tendstoInMeasure le_rfl
    (by norm_num) (fun n => (hf.meas n).aestronglyMeasurable) hg hu'.unifIntegrable hf.lim⟩

theorem power (hf : Converges μ f g) (r : ℕ) :
    Converges μ (fun n x => f n x ^ r) (fun x => g x ^ r) :=
  hf.combine hf (fun a _ => a^r) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun _ => by unfold Function.uncurry; fun_prop)

theorem on_product {ν : Measure Ω} [IsFiniteMeasure ν] {u : ℕ → Ω × X → ℝ} {v : Ω × X → ℝ}
    (h : Converges (ν.prod μ) u v) (r : ℕ) {K : ℝ}
    (hb : ∀ n x, Integrable (fun z => u n (z,x)^(2*r)) ν ∧
      (∫ z, u n (z,x)^(2*r) ∂ν) ≤ K) :
    Strong (ν.prod μ) 1 (fun n y => u n y^r) (fun y => v y^r) := by
  have he (n : ℕ) (y : Ω × X) : (u n y ^ r)^2 = u n y^(2*r) := by rw [← pow_mul,mul_comm r]
  have hi (n : ℕ) : Integrable (fun y => u n y^(2*r)) (ν.prod μ) := by
    have hm : AEStronglyMeasurable (fun y => u n y^(2*r)) (ν.prod μ) := ((h.meas n).pow_const (2*r)).aestronglyMeasurable
    refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun x => (hb n x).1,?_⟩
    refine (integrable_const K).mono' (((h.meas n).pow_const (2*r)).stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hp (z : Ω) : 0 ≤ u n (z,x)^(2*r) := by rw [pow_mul]; positivity
    simp only [Real.norm_of_nonneg (hp _),Real.norm_of_nonneg (integral_nonneg hp)]
    exact (hb n x).2
  refine strong_one (power h r) (K := ∫ _ : X, K ∂μ) ?_ ?_
  · intro n
    simp only [he]
    exact hi n
  · intro n
    simp only [he]
    rw [integral_prod_symm _ (hi n)]
    exact integral_mono (hi n).integral_prod_right (integrable_const _) (fun x => (hb n x).2)

end Moments

end Ordered.ScaleEvolution
end
