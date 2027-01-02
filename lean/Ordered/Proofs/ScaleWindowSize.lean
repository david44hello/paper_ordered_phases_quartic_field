-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindow
public import Aesop.Main

/-! Pointwise and weighted row estimates for the dyadic heat slices. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution

namespace Windows

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {p : ℝ → I → I → ℝ} {A : ℝ}

namespace Size

lemma lower {n : ℕ} {t : ℝ} (ht : t ∈ window n) : Scale.radius n ^ 2 < t := by
  by_cases hn : n = 0
  · subst n
    simpa [window,Scale.radius] using ht
  · rw [window,ite_eq_right hn] at ht
    exact ht.1

lemma exp_integrable (n : ℕ) :
    IntegrableOn (fun t => Real.exp (-t)) (window n) := by
  simpa only [neg_one_mul] using
    (Thermal.integrableOn_exp_neg_mul_Ioi (v := 1) zero_lt_one 0).mono_set (subset n)

lemma mass (n : ℕ) :
    (∫ t in window n, Real.exp (-t)) ≤ 4 * Scale.radius n ^ 2 := by
  by_cases hn : n = 0
  · subst n
    have he : (∫ t in Ioi (1:ℝ), Real.exp (-t)) = Real.exp (-1) := by
      simpa only [neg_one_mul,div_one] using
        Thermal.integral_exp_neg_mul_Ioi (v := 1) zero_lt_one 1
    simp only [window,ite_true,he]
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    exact h1.trans (by norm_num [Scale.radius])
  · have hi : IntegrableOn (fun _ => (1:ℝ)) (window n) := by
      rw [window,ite_eq_right hn]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hs := sq_nonneg (Scale.radius n)
    have hl : Scale.radius n ^ 2 ≤ 4 * Scale.radius n ^ 2 := by linarith
    calc
      _ ≤ ∫ _ in window n, (1:ℝ) := by
        refine setIntegral_mono_on (exp_integrable n) hi (measurable n) fun t ht => ?_
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ioi.mp (subset n ht)).le)
      _ = 3 * Scale.radius n ^ 2 := by
        rw [window,ite_eq_right hn,setIntegral_const,smul_eq_mul,mul_one,
          Real.volume_real_Ioc_of_le hl]
        ring
      _ ≤ _ := by linarith

lemma heat (h : Thermal.MarkovHeatSemigroup w L p A) {n : ℕ} {t : ℝ}
    (ht : t ∈ window n) (i j : I) :
    p t i j ≤ 2 * A / Scale.radius n ^ 3 := by
  have ht0 := mem_Ioi.mp (subset n ht)
  have hr := Scale.radius_pos n
  have hr3 := pow_pos hr 3
  have hrt := (lower ht).le
  have h3 : Scale.radius n ^ 3 ≤ t * Real.sqrt t := by
    rw [pow_succ]
    exact mul_le_mul hrt (Real.le_sqrt_of_sq_le hrt) hr.le ht0.le
  have h1 : 1 ≤ (Scale.radius n ^ 3)⁻¹ :=
    (one_le_inv₀ hr3).mpr (pow_le_one₀ hr.le (Scale.radius_le_one n))
  have hb := h.heat_bound t ht0 i j
  rw [Thermal.rpow_neg_three_halves_eq ht0] at hb
  refine (hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add h1 (inv_anti₀ hr3 h3)) h.hA₀.le)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

lemma row_eq (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (i : I) :
    Scale.single w (slice p n i) = ∫ t in window n, Real.exp (-t) := by
  unfold Scale.single slice
  simp_rw [← integral_const_mul]
  rw [← Thermal.setIntegral_finset_sum_fn]
  · refine setIntegral_congr_fun (measurable n) fun t ht => ?_
    have he : (∑ j, w j * (Real.exp (-t) * p t i j)) =
        Real.exp (-t) * (∑ j, w j * p t i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he,h.markov t (mem_Ioi.mp (subset n ht)).le i,mul_one]
  · intro j _
    exact (integrable h n i j).const_mul (w j)

end Size

theorem sup (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (i j : I) :
    slice p n i j ≤ 8 * A / Scale.radius n := by
  have hr := Scale.radius_pos n
  have ha := h.hA₀
  unfold slice
  calc
    _ ≤ ∫ t in window n, Real.exp (-t) * (2 * A / Scale.radius n ^ 3) := by
      refine setIntegral_mono_on (integrable h n i j)
        ((Size.exp_integrable n).mul_const (2 * A / Scale.radius n ^ 3))
        (measurable n) fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (Size.heat h ht i j) (Real.exp_pos _).le
    _ ≤ 4 * Scale.radius n ^ 2 * (2 * A / Scale.radius n ^ 3) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (Size.mass n) (by positivity)
    _ = _ := by field_simp; ring

theorem row (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (i : I) :
    Scale.single w (slice p n i) ≤ 4 * Scale.radius n ^ 2 := by
  rw [Size.row_eq h n i]
  exact Size.mass n

end Windows

end Ordered.ScaleEvolution
end
