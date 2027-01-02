-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatClock

/-!
# Displacement of the changed ring walk
Compare the generator
on squared circular displacement to that on a quadratic in a fixed lift.
The point opposite the initial site requires only a one-sided inequality.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι} {N : ℕ} [NeZero N] {ε : ℝ}

/-- The time-only part of the generator. The conductance uses the geometric
mean at the two endpoints and the mass uses the cube at the first point. -/
theorem Valid.time_generator (h : G.Valid) (hε : 0 < ε)
    {u : ZMod N → ℝ} (hu : ∀ i, 0 < u i) (f : ZMod N → ℝ) (t : ZMod N) (i : ι) :
    ((G.periodic N ε).change (fun x => u x.1 ^ 2)).generator (fun x => f x.1) (t,i) =
      (u (t+1) * (f (t+1) - f t) + u (t-1) * (f (t-1) - f t)) / (u t ^ 5 * ε^2) := by
  let H := G.periodic N ε
  let g := fun x : ZMod N × ι => u x.1 ^ 2
  have hc := H.conjugate g (fun j => sq_pos_of_pos (hu _)) (fun x => f x.1) (t,i)
  have ht (v : ZMod N → ℝ) : H.lap (fun x => v x.1) (t,i) =
      (2 * v t - v (t+1) - v (t-1)) / ε ^ 2 := by
    unfold H
    rw [h.periodic_lap hε, CircleHeat.lap]
    simp [lap]
  have hr (x : ZMod N × ι) : sqrt (g x) = u x.1 := sqrt_sq (hu _).le
  have he : liftField g (fun x => f x.1) = (fun x => u x.1 * f x.1) := by
    funext x; rw [liftField, hr]
  simp only [pot, he, hr] at hc
  rw [ht u, ht (fun x => u x * f x)] at hc
  rw [generator_apply]
  change -((H.change g).lap (fun x => f x.1) (t,i)) = _
  rw [eq_sub_of_add_eq hc]
  change -( (u t * f t + _) / ((u t ^ 2)^2 * u t) -
    ((u t + _) / ((u t ^ 2)^2 * u t)) * f t) = _
  have hp := hu t
  field_simp
  ring

theorem Valid.first_moment (h : G.Valid) {r : ι → ℝ}
    {C : ℝ} (hc : ∀ j, G.generator (fun i => r i ^ 2) j ≤ C)
    {i : ι} (hz : r i = 0) {t : ℝ} (ht : 0 < t) :
    kAct G.w (G.kernel t) r i ≤ sqrt (C * t) := by
  have hv := h.flow_drift (fun i => r i ^ 2) hc i ht
  rw [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
  have hw (j : ι) := mul_nonneg (h.pos j).le (h.kernel_nn ht.le i j)
  have hu : (kAct G.w (G.kernel t) r i)^2 ≤ kAct G.w (G.kernel t) (fun j => r j ^ 2) i := by
    conv_rhs => rw [← one_mul (kAct _ _ _ _), ← h.kernel_mass t i]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  exact Real.le_sqrt_of_sq_le (hu.trans hv)

end Mesh

namespace CircleHeat

variable {N : ℕ} [NeZero N] {ε L : ℝ}

private theorem rate_bound {b c k : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : b ≤ 5) (hv : c ≤ 5)
    (hbc : |b-c| ≤ 2*L*ε) (i t : ZMod N) (hk : k = ((t-i).valMinAbs : ℝ)) :
    b * (distance ε i (t+1)^2 - distance ε i t^2) +
    c * (distance ε i (t-1)^2 - distance ε i t^2) ≤
      (10 + 2*L*(N*ε)) * ε^2 := by
  have hp := lift_sq ε i (t+1) ((t-i).valMinAbs + 1) (by
    rw [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs]; abel)
  have hm := lift_sq ε i (t-1) ((t-i).valMinAbs - 1) (by
    rw [Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs]; abel)
  push_cast at hp hm
  rw [← hk] at hp hm
  have hd : |ε*k| ≤ N*ε/2 := by
    rw [hk, abs_mul, abs_of_pos hε]
    simpa [distance] using distance_diam hε i t
  have hh : (b-c) * (ε*k) ≤ 2*L*ε * (N*ε/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hbc hd (abs_nonneg _) (by positivity)
  rw [distance_sq ε i t, ← hk]
  linarith [mul_le_mul_of_nonneg_left hp hb, mul_le_mul_of_nonneg_left hm hc,
    mul_le_mul_of_nonneg_right hu (sq_nonneg ε), mul_le_mul_of_nonneg_right hv (sq_nonneg ε),
    mul_le_mul_of_nonneg_right hh hε.le]

theorem changed_generator {ι : Type*} [Fintype ι] {G : Mesh ι}
    (h : G.Valid) (hε : 0 < ε) (hL : 0 ≤ L) {u : ZMod N → ℝ} (hu : ∀ i, 1 ≤ u i ∧ u i ≤ 5)
    (hl : ∀ i j, |u j - u i| ≤ L * distance ε i j)
    (i : ZMod N) (j : ZMod N × ι) :
    ((G.periodic N ε).change (fun x => u x.1 ^ 2)).generator
      (fun x => distance ε i x.1 ^ 2) j ≤ 10 + 2 * L * (N * ε) := by
  rcases j with ⟨t,a⟩
  have hp (r : ZMod N) := zero_lt_one.trans_le (hu r).1
  have h1 := (hl t (t+1)).trans (mul_le_mul_of_nonneg_left (distance_step hε t).1 hL)
  have h2 := (hl t (t-1)).trans (mul_le_mul_of_nonneg_left (distance_step hε t).2 hL)
  have hd : |u (t+1) - u (t-1)| ≤ 2 * L * ε := by
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le (u (t+1)) (u t) (u (t-1))]
  rw [h.time_generator hε hp (fun j => distance ε i j ^ 2), div_le_iff₀ (mul_pos (pow_pos (hp t) 5)
    (sq_pos_of_pos hε))]
  refine (rate_bound hε hL (hp _).le (hp _).le (hu _).2 (hu _).2 hd i t rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hu t).1))
    (by positivity)

end CircleHeat

namespace Physical

variable (P : Physical)

theorem root_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (t : ℝ) :
    1 ≤ (P.smoothFactor ℓ hℓ hT).u t ∧ (P.smoothFactor ℓ hℓ hT).u t ≤ 5 := by
  have hb := P.smooth_bounds hℓ hT t
  unfold Factor.f at hb
  have hp := (P.smoothFactor ℓ hℓ hT).pos t
  constructor <;> nlinarith [hb.1,hb.2]

/-- The displacement estimate in (match:ring) for the finite heat
density itself, uniformly in all mesh parameters at fixed geometry. -/
theorem changed_displacement {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) :
    ∃ C > (0:ℝ), ∀ (n m N : ℕ) [NeZero m] [NeZero N],
    let G := (P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).mesh
    ∀ i, ∀ t > (0:ℝ),
      (∑ j, G.w j * G.kernel t i j * CircleHeat.distance (P.dt N) i.1 j.1) ≤ C * sqrt t := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨L,hL,hl⟩ := F.uniform_lipschitz
  have hp := P.period_pos
  refine ⟨sqrt (10 + 2*L*P.period), by positivity, ?_⟩
  intro n m N _ _ G i t ht
  let R := P.ringModel F n m N
  have hh := CircleHeat.changed_generator (Latitude.sphere_valid P.radius_pos n m)
    (P.dt_pos N) hL (u := fun t => F.u (P.instant t))
    (fun j => P.root_bounds hℓ hT _) (hl N) i.1
  rw [P.full_period N] at hh
  rw [← sqrt_mul (by positivity)]
  exact R.ok.first_moment (r := fun j => CircleHeat.distance (P.dt N) i.1 j.1)
    hh (CircleHeat.distance_zero _ _) ht

end Physical

end Ordered.Charts
