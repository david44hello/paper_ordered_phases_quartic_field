-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChart

/-! Every point near the pole has a representative in the normal ball. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

theorem dist_sq (hR : 0 < R) (x : Sphere3 R) :
    ‖(pole hR:E3) - (x:E3)‖^2 = (R - (x:E3) 0)^2 + normalSphereRadius x ^ 2 := by
  have hp0 : (pole hR:E3) 0 = R := by
    change R * cos (normalSphereRadius 0/R) = R
    simp [normalSphereRadius]
  have hp1 : (pole hR:E3) 1 = 0 := by
    change J R 0 * (0:E3) 1 = _
    simp
  have hp2 : (pole hR:E3) 2 = 0 := by
    change J R 0 * (0:E3) 2 = _
    simp
  rw [norm_sq,r_sq,r_sq]
  simp [hp0,hp1,hp2]

theorem mul_sinc (u : ℝ) : Real.sinc u * u = sin u := by
  by_cases h : u = 0
  · simp [h]
  rw [sinc_of_ne_zero h,div_mul_cancel₀ _ h]

theorem local_inverse (hR : 0 < R) (x : Sphere3 R)
    (h : ‖(pole hR:E3) - (x:E3)‖ < R/5) :
    ∃ u, 0 ≤ u ∧ u ≤ π/2 ∧ R * cos u = (x:E3) 0 ∧
      normalSphereRadius x = R * sin u ∧ R * u ≤ 2 * normalSphereRadius x := by
  have h1 := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp x.property)
  rw [norm_sq] at h1
  have h2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [dist_sq] at h2
  have hx : 0 ≤ (x:E3) 0 := by
    nlinarith [sq_nonneg (normalSphereRadius x)]
  have hq : (x:E3) 0 ≤ R := by nlinarith [sq_nonneg (normalSphereRadius x)]
  let u := arccos ((x:E3) 0 / R)
  have hu0 : 0 ≤ u := arccos_nonneg _
  have hu : u ≤ π/2 := arccos_le_pi_div_two.mpr (div_nonneg hx hR.le)
  have hc : R * cos u = (x:E3) 0 := by
    rw [show cos u = (x:E3) 0/R from cos_arccos
      (by exact le_trans (by norm_num) (div_nonneg hx hR.le)) ((div_le_one hR).mpr hq)]
    field_simp
  have hs : normalSphereRadius x = R * sin u := by
    apply (sq_eq_sq₀ (normalSphereRadius_nonneg _) (mul_nonneg hR.le
      (sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [pi_pos])))).mp
    rw [mul_pow,sin_sq, mul_sub,mul_one,← mul_pow,hc]
    linarith
  refine ⟨u,hu0,hu,hc,hs,?_⟩
  rw [hs,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ hR.le
  have hh : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  linarith [mul_le_mul_of_nonneg_right hh hu0,mul_le_sin hu0 hu]

def invPoint (t u : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 ![t,x 1 / Real.sinc u,x 2 / Real.sinc u]

theorem cover (hR : 0 < R) (p : Cyl R) (hp : chord (origin hR) p < R/5) :
    p ∈ face hR := by
  rcases p with ⟨t,x⟩
  change cylDist R (t-0) (pole hR) x < R/5 at hp
  rw [sub_zero] at hp
  have he := (sq_add_norm_sub_sq_le_cylDistSq hR t (pole hR) x).trans_lt
    ((sqrt_lt (cylDistSq_nonneg _ _ _ _) (by positivity)).mp hp)
  have hq : ‖(pole hR:E3) - (x:E3)‖ < R/5 := by nlinarith [sq_nonneg t]
  obtain ⟨u,hu0,hu,hc,hs,hb⟩ := local_inverse hR x hq
  have hj : 0 < Real.sinc u := sinc_pos (by rw [abs_of_nonneg hu0]; linarith [pi_pos])
  let z := invPoint t u x
  have hz : normalSphereRadius z = R*u := by
    apply (sq_eq_sq₀ (normalSphereRadius_nonneg _) (mul_nonneg hR.le hu0)).mp
    rw [r_sq]
    change ((x:E3) 1 / Real.sinc u)^2 + ((x:E3) 2 / Real.sinc u)^2 = _
    rw [div_pow,div_pow,← add_div,← r_sq,hs,← mul_sinc u]
    field_simp
  refine ⟨z,mem_closedBall_zero_iff.mpr ?_,?_⟩
  · have hb' := pow_le_pow_left₀ (mul_nonneg hR.le hu0) hb 2
    have hn : ‖z‖^2 = t^2 + (R*u)^2 := by rw [norm_sq,hz]; rfl
    rw [dist_sq] at he
    nlinarith [sq_nonneg t, sq_nonneg (R-(x:E3) 0)]
  apply Prod.ext (by rfl)
  apply Subtype.ext
  change sphereExpMap R z = (x:E3)
  have hz' : normalSphereRadius z/R = u := by rw [hz,mul_div_cancel_left₀ _ hR.ne']
  ext i
  fin_cases i
  · change R*cos (normalSphereRadius z/R) = _
    rw [hz',hc]
    rfl
  · change Real.sinc (normalSphereRadius z/R) * ((x:E3) 1/Real.sinc u) = _
    rw [hz',mul_div_cancel₀ _ hj.ne']
    rfl
  · change Real.sinc (normalSphereRadius z/R) * ((x:E3) 2/Real.sinc u) = _
    rw [hz',mul_div_cancel₀ _ hj.ne']
    rfl

end Ordered.FiniteParts.Flux.Chart
end
