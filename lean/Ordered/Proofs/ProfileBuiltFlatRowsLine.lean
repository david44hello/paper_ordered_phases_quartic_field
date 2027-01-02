-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsWave
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Bounds and the Gaussian limit of the heat kernel on εℤ, from the integral over all frequencies. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open LineWalk

def profile (ε s x k : ℝ) : ℝ := (Ioc (-(π/ε)) (π/ε)).indicator
  (fun k => cos (x*k) * exp (-(s*(k*sinc (ε*k/2))^2))) k

theorem rate_sinc {ε : ℝ} (he : 0 < ε) (k : ℝ) : rate ε (ε*k) = (k*sinc (ε*k/2))^2 := by
  have h (y : ℝ) : sin y = y*sinc y := by
    by_cases hy : y = 0
    · simp [hy]
    · rw [sinc_of_ne_zero hy]; field_simp
  have h1 : cos (ε*k) = 1 - 2*sin (ε*k/2)^2 := by
    have h2 := cos_two_mul (ε*k/2)
    have h3 := sin_sq_add_cos_sq (ε*k/2)
    rw [show 2*(ε*k/2) = ε*k by ring] at h2
    linarith
  rw [rate,h1,h]
  field_simp
  ring

theorem heat_profile {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    heat ε s m = (2*π)⁻¹ * ∫ k, profile ε s (m*ε) k := by
  have hp := pi_pos
  have h := intervalIntegral.smul_integral_comp_mul_left (a := -(π/ε)) (b := π/ε)
    (fun θ => cos (m*θ) * exp (-(s*rate ε θ))) ε
  rw [mul_neg,mul_div_cancel₀ _ he.ne',smul_eq_mul] at h
  have h1 : (∫ k, profile ε s (m*ε) k) =
      ∫ k in (-(π/ε))..(π/ε), cos (m*(ε*k)) * exp (-(s*rate ε (ε*k))) := by
    unfold profile
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le
      (by have := div_pos hp he; linarith)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [rate_sinc he,mul_assoc]
  rw [heat_wave he hs,wave,← h,h1]
  field_simp

theorem profile_bound {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (x k : ℝ) :
    ‖profile ε s x k‖ ≤ exp (-(s*(4/π^2))*k^2) := by
  unfold profile
  by_cases hk : k ∈ Ioc (-(π/ε)) (π/ε)
  · rw [indicator_of_mem hk,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)).trans (exp_le_exp.mpr ?_)
    have h1 : |ε*k| ≤ π := by
      rw [abs_le]
      have h2 := (div_lt_iff₀ he).mp (show -π/ε < k by rw [neg_div]; exact hk.1)
      have h3 := (le_div_iff₀ he).mp hk.2
      constructor <;> linarith
    have h2 := cos_le_one_sub_mul_cos_sq h1
    have h3 : 4/π^2*k^2 ≤ (k*sinc (ε*k/2))^2 := by
      rw [← rate_sinc he,rate,le_div_iff₀ (by positivity)]
      calc
        _ = 2*(2/π^2*(ε*k)^2) := by ring
        _ ≤ _ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs
    linarith
  · rw [indicator_of_notMem hk,norm_zero]
    exact (exp_pos _).le

theorem profile_measurable (ε s x : ℝ) : Measurable (profile ε s x) := by
  have h := continuous_sinc
  exact (by fun_prop : Continuous fun k => cos (x*k) * exp (-(s*(k*sinc (ε*k/2))^2))).measurable.indicator
    measurableSet_Ioc

theorem scale_pos {s : ℝ} (hs : 0 < s) : 0 < s*(4/π^2) := by have := pi_pos; positivity

/-- The Gaussian on the line, as a Fourier integral. -/
def gauss (s x : ℝ) : ℝ := (2*π)⁻¹ * ∫ k, cos (x*k) * exp (-(s*k^2))

theorem heat_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ} {m : ι → ℤ}
    {s x : ℝ} (hs : 0 < s) (he : ∀ᶠ i in l, 0 < ε i) (h0 : Tendsto ε l (𝓝 0))
    (hm : Tendsto (fun i => (m i:ℝ)*ε i) l (𝓝 x)) :
    Tendsto (fun i => heat (ε i) s (m i)) l (𝓝 (gauss s x)) := by
  have hp := pi_pos
  have h : Tendsto (fun i => (2*π)⁻¹ * ∫ k, profile (ε i) s ((m i)*ε i) k) l (𝓝 (gauss s x)) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun k => exp (-(s*(4/π^2))*k^2))
      (Eventually.of_forall fun i => (profile_measurable _ _ _).aestronglyMeasurable)
      (he.mono fun i hi => ae_of_all _ fun k => profile_bound hi hs.le _ _)
      (integrable_exp_neg_mul_sq (scale_pos hs)) (ae_of_all _ fun k => ?_))
    have h1 : Tendsto (fun i => ε i*k) l (𝓝 0) := by simpa using h0.mul_const k
    have h2 : Tendsto (fun i => sinc (ε i*k/2)) l (𝓝 1) := by
      have h3 := (continuous_sinc.tendsto 0).comp (by simpa using h1.div_const 2 :
        Tendsto (fun i => ε i*k/2) l (𝓝 0))
      simpa [Function.comp_def] using h3
    have h3 : Tendsto (fun i => cos ((m i)*ε i*k) * exp (-(s*(k*sinc (ε i*k/2))^2))) l
        (𝓝 (cos (x*k) * exp (-(s*(k*1)^2)))) :=
      ((continuous_cos.tendsto _).comp (hm.mul_const k)).mul
        ((continuous_exp.tendsto _).comp ((((h2.const_mul k).pow 2).const_mul s).neg))
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [he,h1.eventually (Metric.ball_mem_nhds (0:ℝ) hp)] with i hi hk
    rw [Real.dist_eq,sub_zero,abs_lt] at hk
    unfold profile
    rw [indicator_of_mem]
    exact ⟨by rw [← neg_div,div_lt_iff₀ hi]; linarith,by rw [le_div_iff₀ hi]; linarith⟩
  exact h.congr' (he.mono fun i hi => (heat_profile hi hs.le _).symm)

theorem heat_root {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) (m : ℤ) : heat ε s m ≤ (√s)⁻¹ := by
  have hp := pi_pos
  have h1 : ∫ k, profile ε s (m*ε) k ≤ √(π/(s*(4/π^2))) := by
    rw [← integral_gaussian]
    exact (le_abs_self _).trans (norm_integral_le_of_norm_le
      (integrable_exp_neg_mul_sq (scale_pos hs)) (ae_of_all _ fun k => profile_bound he hs.le _ _))
  have h2 : √(π/(s*(4/π^2))) ≤ 2*π*(√s)⁻¹ := by
    rw [show π/(s*(4/π^2)) = (π^3/4)/s by field_simp,Real.sqrt_div (by positivity),div_eq_mul_inv]
    gcongr
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [pi_le_four,sq_nonneg π,mul_nonneg (sq_nonneg π) (sub_nonneg.mpr pi_le_four)]⟩
  rw [heat_profile he hs.le]
  calc
    _ ≤ (2*π)⁻¹ * (2*π*(√s)⁻¹) := by gcongr; exact h1.trans h2
    _ = _ := by field_simp

theorem heat_gap {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    |heat ε s 0 - heat ε s m| ≤ 4*((m:ℝ)*ε)^2 * ((√s)⁻¹*s⁻¹) := by
  have hp := pi_pos
  let b := s*(4/π^2)
  have hb : 0 < b := scale_pos hs
  let x := (m:ℝ)*ε
  have hi (y : ℝ) : Integrable (profile ε s y) := (integrable_exp_neg_mul_sq hb).mono'
    (profile_measurable _ _ _).aestronglyMeasurable (ae_of_all _ fun k => profile_bound he hs.le _ _)
  have h1 : ∀ k, ‖profile ε s 0 k - profile ε s x k‖ ≤ x^2/b * exp (-(b/2)*k^2) := by
    intro k
    have h2 : profile ε s 0 k - profile ε s x k = (1 - cos (x*k)) * profile ε s 0 k := by
      unfold profile
      by_cases hk : k ∈ Ioc (-(π/ε)) (π/ε)
      · simp only [indicator_of_mem hk,zero_mul,cos_zero]; ring
      · simp only [indicator_of_notMem hk]; ring
    have h3 : ‖1 - cos (x*k)‖ ≤ (x*k)^2/2 := by
      rw [Real.norm_of_nonneg (by linarith [cos_le_one (x*k)])]
      linarith [one_sub_sq_div_two_le_cos (x := x*k)]
    have h4 : b*k^2/2 ≤ exp (b*k^2/2) := by linarith [add_one_le_exp (b*k^2/2)]
    have h5 : exp (-b*k^2) * exp (b*k^2/2) = exp (-(b/2)*k^2) := by rw [← exp_add]; congr 1; ring
    rw [h2,norm_mul]
    calc
      _ ≤ (x*k)^2/2 * exp (-b*k^2) :=
        mul_le_mul h3 (profile_bound he hs.le _ _) (norm_nonneg _) (by positivity)
      _ = x^2/b * (exp (-b*k^2) * (b*k^2/2)) := by field_simp
      _ ≤ x^2/b * (exp (-b*k^2) * exp (b*k^2/2)) := by gcongr
      _ = _ := by rw [h5]
  have h6 : |∫ k, (profile ε s 0 k - profile ε s x k)| ≤ x^2/b * √(π/(b/2)) := by
    rw [← integral_gaussian,← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul _)
      (ae_of_all _ h1)
  have h7 : √(π/(b/2)) ≤ 6*(√s)⁻¹ := by
    rw [show π/(b/2) = (π^3/2)/s by unfold b; field_simp; ring,Real.sqrt_div (by positivity),div_eq_mul_inv]
    gcongr
    rw [sqrt_le_iff]
    have h8 : π^3 ≤ 4^3 := by gcongr; exact pi_le_four
    exact ⟨by norm_num,by linarith⟩
  rw [heat_profile he hs.le,heat_profile he hs.le,← mul_sub,Int.cast_zero,zero_mul,
    ← integral_sub (hi _) (hi _),abs_mul,abs_of_pos (by positivity : 0 < (2*π)⁻¹)]
  calc
    _ ≤ (2*π)⁻¹ * (x^2/b * (6*(√s)⁻¹)) := by gcongr; exact h6.trans (by gcongr)
    _ = (3*π/4) * x^2 * ((√s)⁻¹*s⁻¹) := by unfold b; field_simp; ring
    _ ≤ _ := by gcongr; linarith [pi_le_four]

end Ordered.Profile.Built.Flat
end
