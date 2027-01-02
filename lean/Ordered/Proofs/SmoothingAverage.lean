-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
public import Ordered.Proofs.SmoothingMotion

@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-- A sequence of smooth probability densities with a common initial support
constraint and support radii tending to zero. -/
theorem mollifiers {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ : ℕ → ContDiffBump origin, (∀ n, (φ n).rOut ≤ ρ) ∧
      Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
  let r := fun n : ℕ => ρ * (1 / ((n : ℝ) + 1))
  have h (n : ℕ) : 0 < r n := by unfold r; positivity
  refine ⟨fun n => ⟨r n / 2, r n, half_pos (h n), half_lt_self (h n)⟩, ?_, ?_⟩
  · intro n
    exact mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).mpr (by simp))
  · simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ

def average (φ : ContDiffBump origin) (w : MotionCoord → ℝ) : ℝ :=
  ∫ a, φ.normed da a * w a ∂da

theorem bound_integrand (φ : ContDiffBump origin) {w : MotionCoord → ℝ}
    (hb : ∀ a, w a ∈ Icc (0 : ℝ) 1) (a : MotionCoord) :
    ‖φ.normed da a * w a‖ ≤ φ.normed da a := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (φ.nonneg_normed _) (hb a).1)]
  exact mul_le_of_le_one_right (φ.nonneg_normed _) (hb a).2

theorem average_bound (φ : ContDiffBump origin) {w : MotionCoord → ℝ}
    (hb : ∀ a, w a ∈ Icc (0 : ℝ) 1) : |average φ w| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le φ.integrable_normed
    (.of_forall (bound_integrand φ hb))).trans_eq φ.integral_normed

theorem average_tendsto {φ : ℕ → ContDiffBump origin}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    {w : MotionCoord → ℝ} (hw : Measurable w) (hb : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    {z : ℝ} (hz : Tendsto w (𝓝 origin) (𝓝 z)) :
    Tendsto (fun n => average (φ n) w) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hc⟩ := Metric.eventually_nhds_iff.mp
    (hz.eventually (Metric.ball_mem_nhds z (half_pos he)))
  filter_upwards [hφ.eventually (gt_mem_nhds hd)] with n hn
  let ψ := φ n
  have hi : Integrable (ψ.normed da) da := ψ.integrable_normed
  have hw' : Integrable (fun a => ψ.normed da a * w a) da :=
    hi.mono' (ψ.continuous_normed.measurable.mul hw).aestronglyMeasurable
      (.of_forall (bound_integrand ψ hb))
  have hz' : (∫ a, ψ.normed da a * z ∂da) = z := by
    rw [integral_mul_const, ψ.integral_normed, one_mul]
  change dist (∫ a, ψ.normed da a * w a ∂da) z < ε
  rw [dist_eq_norm, ← hz', ← integral_sub hw' (hi.mul_const z)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε / 2)) ?_) ?_
  · refine .of_forall fun a => ?_
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (ψ.normed da a),
      abs_of_nonneg (ψ.nonneg_normed _)]
    by_cases ha : ψ.normed da a = 0
    · simp [ha]
    have hs : a ∈ Function.support (ψ.normed da) := ha
    rw [ψ.support_normed_eq, Metric.mem_ball] at hs
    have hh : dist (w a) z < ε / 2 := hc (hs.trans hn)
    rw [dist_eq_norm] at hh
    exact mul_le_mul_of_nonneg_left hh.le (ψ.nonneg_normed _)
  · rw [integral_mul_const, ψ.integral_normed, one_mul]
    exact half_lt_self he

end Ordered.Smoothing
end
