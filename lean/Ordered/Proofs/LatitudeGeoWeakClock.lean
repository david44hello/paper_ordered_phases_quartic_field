-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakStencil

/-! The ring Laplacian on a separated product, and the time part of the metric operator in terms of the root of the factor. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter
open scoped Topology ContDiff
namespace Ordered.Charts.Zonal
open Latitude RingHeat

variable (P : Physical) (F : Factor P)

/-- Time part of one plus the metric Laplacian on a separated test. -/
def clockPart (χ : ℝ → ℝ) (κ t : ℝ) :=
  χ t - deriv (fun u => F.f u * deriv χ u) t / F.f t^3 + κ * χ t/(P.R^2 * F.f t^2)

def bend (w : ℝ → ℝ) (ε t : ℝ) := (2*w t - w (t+ε) - w (t-ε))/ε^2

theorem ring_lap {n m N : ℕ} [NeZero m] [NeZero N] {χ : ℝ → ℝ}
    (hp : Function.Periodic χ P.period) (U : Latitude.Sites n m → ℝ)
    (t : ZMod N) (x : Latitude.Sites n m) :
    let w := fun s => F.u s * χ s
    let s := P.instant t
    let ε := P.period/N
    (P.ringModel F n m N).mesh.lap (fun z => χ (P.instant z.1) * U z.2) (t,x) =
      (w s * (sphere P.R n m).lap U x + U x * (bend w ε s - χ s * bend F.u ε s))/F.u s^5 := by
  intro w s ε
  have hR := P.radius_pos
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hε : 0 < ε := div_pos P.period_pos hN0
  have hl : (P.ringModel F n m N).mesh =
      (P.ring n m N).change fun z => (F.u (P.instant z.1))^2 := rfl
  have hu (z : ZMod N × Latitude.Sites n m) : 0 < F.u (P.instant z.1) := F.pos _
  have hsv := sphere_valid hR n m
  have pw : Function.Periodic w P.period := F.periodic.mul hp
  rw [hl, change_lap _ (ρ := fun z : ZMod N × Latitude.Sites n m => F.u (P.instant z.1)) hu]
  have c1 : (fun z : ZMod N × Latitude.Sites n m => F.u (P.instant z.1) *
      (χ (P.instant z.1) * U z.2)) = fun z => w (P.instant z.1) * U z.2 := by
    funext z
    simp only [w]
    ring
  have c2 : (P.ring n m N).lap (fun z => w (P.instant z.1) * U z.2) (t,x) =
      w s * (sphere P.R n m).lap U x + U x * bend w ε s := by
    change ((sphere P.R n m).periodic N ε).lap _ _ = _
    rw [hsv.periodic_lap hε, CircleHeat.lap]
    dsimp only
    rw [Mesh.lap_scale]
    have n1 : w (P.instant (t+1)) = w (s + ε) := cyclic_next pw t
    have n2 : w (P.instant (t-1)) = w (s - ε) := cyclic_prev pw t
    rw [n1, n2, bend]
    ring
  have c3 : (P.ring n m N).lap (fun z => F.u (P.instant z.1)) (t,x) = bend F.u ε s := by
    change ((sphere P.R n m).periodic N ε).lap _ _ = _
    rw [hsv.periodic_lap hε, CircleHeat.lap]
    dsimp only
    rw [F.sample_next, F.sample_prev]
    have : (sphere P.R n m).lap (fun _ => F.u (P.instant t)) x = 0 := by simp [Mesh.lap]
    rw [this, zero_add]
    rfl
  rw [c1, c2, c3]
  ring

variable {F}

theorem smooth_first {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) :
    (∀ t, HasDerivAt χ (deriv χ t) t) ∧ (∀ t, HasDerivAt (deriv χ) (deriv (deriv χ) t) t) ∧
      Continuous (deriv (deriv χ)) := by
  have h1 : ContDiff ℝ 2 (deriv χ) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (2+1) χ by norm_num; exact h)).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv χ)) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) (deriv χ) by norm_num; exact h1)).2.2
  exact ⟨fun t => (h.differentiable (by norm_num) t).hasDerivAt,
    fun t => (h1.differentiable (by norm_num) t).hasDerivAt, h2.continuous⟩

/-- Second derivative of the product with the root of the factor. -/
def bent (F : Factor P) (χ : ℝ → ℝ) (t : ℝ) :=
  F.w t * χ t + 2*(F.v t * deriv χ t) + F.u t * deriv (deriv χ) t

theorem bent_first {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) (t : ℝ) :
    HasDerivAt (fun s => F.u s * χ s) (F.v t * χ t + F.u t * deriv χ t) t :=
  (F.first t).mul ((smooth_first h).1 t)

theorem bent_second {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) (t : ℝ) :
    HasDerivAt (fun s => F.v s * χ s + F.u s * deriv χ s) (bent P F χ t) t := by
  obtain ⟨h1,h2,-⟩ := smooth_first h
  exact (((F.second t).mul (h1 t)).add ((F.first t).mul (h2 t))).congr_deriv
    (by unfold bent; ring)

theorem flux_deriv {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) (t : ℝ) :
    deriv (fun u => F.f u * deriv χ u) t = F.u t * (bent P F χ t - χ t * F.w t) := by
  obtain ⟨h1,h2,-⟩ := smooth_first h
  have h3 : HasDerivAt F.f (2*F.u t*F.v t) t := ((F.first t).pow 2).congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun u => F.f u * deriv χ u)
      (2*F.u t*F.v t * deriv χ t + F.f t * deriv (deriv χ) t) t := h3.mul (h2 t)
  rw [h4.deriv]
  unfold bent Factor.f
  ring

theorem bent_cont {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) : Continuous (bent P F χ) := by
  obtain ⟨h1,h2,h3⟩ := smooth_first h
  have a1 := F.continuous
  have a2 : Continuous F.v := continuous_iff_continuousAt.mpr fun t => (F.second t).continuousAt
  have a3 := F.cont
  have a4 := h.continuous
  have a5 : Continuous (deriv χ) := continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt
  unfold bent
  fun_prop

theorem clock_eq {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) (κ t : ℝ) :
    clockPart P F χ κ t = χ t - (bent P F χ t - χ t * F.w t)/F.u t^5 +
      κ * χ t/(P.R^2 * F.u t^4) := by
  have := (F.pos t).ne'
  rw [clockPart, flux_deriv P h]
  unfold Factor.f
  congr 2
  · field_simp
  · ring

theorem clock_cont {χ : ℝ → ℝ} (h : ContDiff ℝ 3 χ) (κ : ℝ) :
    Continuous (clockPart P F χ κ) := by
  have h1 := bent_cont P (F := F) h
  have h2 := h.continuous
  have h3 := F.continuous
  have h4 := F.cont
  have hR := P.radius_pos
  rw [funext (clock_eq P h κ)]
  refine (h2.sub ((h1.sub (h2.mul h4)).div (h3.pow 5) fun t => (pow_pos (F.pos t) 5).ne')).add
    ((continuous_const.mul h2).div (continuous_const.mul (h3.pow 4)) fun t => ?_)
  have := F.pos t
  positivity

theorem height_bound {A B C : ℝ} (h1 : A^2 + B^2 + C^2 = 1) (s θ : ℝ) :
    |arcHeight A B C s θ| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have hc := sin_sq_add_cos_sq s
  have hd := sin_sq_add_cos_sq θ
  have e1 : tilt A B C s θ^2 + turn B C θ^2 = 1 - arcHeight A B C s θ^2 := by
    unfold tilt turn arcHeight side
    linear_combination (A^2 + (B*cos θ + C*sin θ)^2) * hc + (B^2 + C^2) * hd + h1
  nlinarith [sq_nonneg (tilt A B C s θ), sq_nonneg (turn B C θ)]

end Ordered.Charts.Zonal
end
