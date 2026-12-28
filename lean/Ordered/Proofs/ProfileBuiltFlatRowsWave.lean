-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeTime
public import Mathlib.Topology.Algebra.Order.Floor

/-! The heat kernel on εℤ is a Fourier integral over one period. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open LineWalk

def rate (ε θ : ℝ) := (2 - 2*cos θ)/ε^2

theorem rate_cont (ε : ℝ) : Continuous (rate ε) := by unfold rate; fun_prop

theorem rate_range (ε θ : ℝ) : 0 ≤ rate ε θ ∧ rate ε θ ≤ 4/ε^2 := by
  have h1 := cos_le_one θ
  have h2 := neg_one_le_cos θ
  unfold rate
  exact ⟨div_nonneg (by linarith) (sq_nonneg _),div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)⟩

def wave (ε s : ℝ) (m : ℤ) : ℝ :=
  (2*π*ε)⁻¹ * ∫ θ in (-π)..π, cos (m*θ) * exp (-(s*rate ε θ))

theorem wave_cont (ε s : ℝ) (m : ℤ) : Continuous fun θ => cos (m*θ) * exp (-(s*rate ε θ)) := by
  have h := rate_cont ε
  fun_prop

theorem wave_deriv (ε s : ℝ) (m : ℤ) :
    HasDerivAt (fun u => wave ε u m) (diffusion ε (wave ε s) m) s := by
  let f' (u θ : ℝ) := cos (m*θ) * (exp (-(u*rate ε θ)) * (-rate ε θ))
  have hc := rate_cont ε
  have hf' : Continuous (f' s) := by unfold f'; fun_prop
  have hb : ∀ᵐ θ : ℝ, θ ∈ uIoc (-π) π → ∀ u ∈ Metric.ball s 1,
      ‖f' u θ‖ ≤ exp ((|s|+1)*(4/ε^2)) * (4/ε^2) := by
    refine ae_of_all _ fun θ _ u hu => ?_
    obtain ⟨h0,h1⟩ := rate_range ε θ
    have hu' : |u| ≤ |s|+1 := by
      have h := abs_sub_abs_le_abs_sub u s
      rw [Metric.mem_ball,Real.dist_eq] at hu
      linarith
    have h2 : -(u*rate ε θ) ≤ (|s|+1)*(4/ε^2) := by
      calc
        _ ≤ |u| * rate ε θ := by nlinarith [neg_abs_le u]
        _ ≤ _ := by gcongr
    unfold f'
    rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg h0]
    calc
      _ ≤ 1*(exp ((|s|+1)*(4/ε^2)) * (4/ε^2)) := by
        gcongr
        exact abs_cos_le_one _
      _ = _ := one_mul _
  have hd : ∀ᵐ θ : ℝ, θ ∈ uIoc (-π) π → ∀ u ∈ Metric.ball s 1,
      HasDerivAt (fun u => cos (m*θ) * exp (-(u*rate ε θ))) (f' u θ) u := by
    refine ae_of_all _ fun θ _ u _ => ?_
    have h := (((hasDerivAt_id u).mul_const (rate ε θ)).neg).exp.const_mul (cos (m*θ))
    simpa [f'] using h
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun u => (wave_cont ε u m).aestronglyMeasurable)
    ((wave_cont ε s m).intervalIntegrable _ _) hf'.aestronglyMeasurable hb
    intervalIntegrable_const hd).2.const_mul ((2*π*ε)⁻¹)
  have hi (k : ℤ) := (wave_cont ε s k).intervalIntegrable (μ := volume) (-π) π
  have he : ∫ θ in (-π)..π, f' s θ = ((∫ θ in (-π)..π, cos ((m+1:ℤ)*θ) * exp (-(s*rate ε θ))) +
      (∫ θ in (-π)..π, cos ((m-1:ℤ)*θ) * exp (-(s*rate ε θ))) -
      2*∫ θ in (-π)..π, cos (m*θ) * exp (-(s*rate ε θ)))/ε^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi _) (hi _),
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) ((hi _).const_mul 2),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [f',rate]
    push_cast
    rw [add_mul,sub_mul,one_mul,cos_add,cos_sub]
    ring
  rw [he] at h
  refine (show HasDerivAt (fun u => wave ε u m) _ s from h).congr_deriv ?_
  unfold diffusion wave
  ring

theorem wave_zero {ε : ℝ} (he : 0 < ε) (m : ℤ) : wave ε 0 m = if m = 0 then ε⁻¹ else 0 := by
  have hp := pi_pos
  unfold wave
  split_ifs with h
  · subst h
    simp
    field_simp
    ring
  · have hm : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
    have h1 : ∫ θ in (-π)..π, cos (m*θ) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hm,integral_cos,mul_neg,sin_neg,
        sin_int_mul_pi]
      simp
    simp [h1]

theorem wave_bound {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) : |wave ε s m| ≤ ε⁻¹ := by
  have hp := pi_pos
  have h : ‖∫ θ in (-π)..π, cos (m*θ) * exp (-(s*rate ε θ))‖ ≤ 1*|π - -π| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (rate_range ε θ).1)))
  rw [Real.norm_eq_abs,one_mul,sub_neg_eq_add,abs_of_pos (by positivity : 0 < π+π)] at h
  unfold wave
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2*π*ε)⁻¹)]
  calc
    _ ≤ (2*π*ε)⁻¹ * (π+π) := by gcongr
    _ = _ := by field_simp; ring

theorem heat_right {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    HasDerivWithinAt (fun u => heat ε u m) (diffusion ε (heat ε s) m) (Ici s) s := by
  rcases hs.eq_or_lt with rfl | h
  · exact initial_deriv he m
  · exact (heat_deriv he h m).hasDerivWithinAt

theorem heat_continuous {ε : ℝ} (he : 0 < ε) (m : ℤ) :
    ContinuousOn (fun u => heat ε u m) (Ici 0) := by
  intro s hs
  rcases (show (0:ℝ) ≤ s from hs).eq_or_lt with h | h
  · subst h
    exact (initial_deriv he m).continuousWithinAt
  · exact (heat_deriv he h m).continuousAt.continuousWithinAt

theorem heat_wave_step {ε : ℝ} (he : 0 < ε) (n : ℕ) : ∀ s, 0 ≤ s → ∀ m : ℤ,
    ‖heat ε s m - wave ε s m‖ ≤ 2*ε⁻¹ * ((4/ε^2)^n * s^n/(n.factorial:ℝ)) := by
  induction n with
  | zero =>
    intro s hs m
    have h1 := wave_bound he hs m
    have h2 := heat_le_inv he hs m
    have h3 := nonneg he hs m
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg h3,Real.norm_eq_abs]
    linarith
  | succ n ih =>
    intro S hS m
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun s => heat ε s m - wave ε s m)
      (f' := fun s => diffusion ε (heat ε s) m - diffusion ε (wave ε s) m)
      (B := fun s => 2*ε⁻¹ * ((4/ε^2)^(n+1) * s^(n+1)/((n+1).factorial:ℝ)))
      (B' := fun s => (4/ε^2) * (2*ε⁻¹ * ((4/ε^2)^n * s^n/(n.factorial:ℝ)))) (a := 0) (b := S)
      ?_ ?_ ?_ ?_ ?_ (right_mem_Icc.mpr hS)
    · exact ((heat_continuous he m).mono Icc_subset_Ici_self).sub
        fun s _ => (wave_deriv ε s m).continuousAt.continuousWithinAt
    · exact fun s hs => (heat_right he hs.1 m).sub (wave_deriv ε s m).hasDerivWithinAt
    · simp only [heat_zero he,wave_zero he,sub_self,norm_zero]
      positivity
    · intro s
      have h := (((hasDerivAt_pow (n+1) s).const_mul ((4/ε^2)^(n+1))).div_const
        ((n+1).factorial:ℝ)).const_mul (2*ε⁻¹)
      convert h using 1
      have h1 : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h2 : (n:ℝ)+1 ≠ 0 := by positivity
      rw [Nat.factorial_succ,pow_succ (4/ε^2) n]
      push_cast
      field_simp
    · intro s hs
      let B := 2*ε⁻¹ * ((4/ε^2)^n * s^n/(n.factorial:ℝ))
      have h (k : ℤ) : |heat ε s k - wave ε s k| ≤ B := ih s hs.1 k
      have e : diffusion ε (heat ε s) m - diffusion ε (wave ε s) m =
          ((heat ε s (m+1) - wave ε s (m+1)) + (heat ε s (m-1) - wave ε s (m-1)) -
            2*(heat ε s m - wave ε s m))/ε^2 := by unfold diffusion; ring
      have h1 := abs_le.mp (h (m+1))
      have h2 := abs_le.mp (h (m-1))
      have h3 := abs_le.mp (h m)
      rw [e,norm_div,Real.norm_of_nonneg (sq_nonneg ε),div_le_iff₀ (by positivity),Real.norm_eq_abs]
      calc
        _ ≤ 4*B := abs_le.mpr ⟨by linarith,by linarith⟩
        _ = _ := by unfold B; field_simp

theorem heat_wave {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) : heat ε s m = wave ε s m := by
  have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop (4/ε^2*s)).const_mul (2*ε⁻¹))
  rw [mul_zero] at h
  have h0 := ge_of_tendsto h (Eventually.of_forall fun n =>
    (heat_wave_step he n s hs m).trans_eq (by rw [mul_pow]))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Ordered.Profile.Built.Flat
end
