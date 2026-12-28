-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatSphere

/-! Consistency of the ring Laplacian on separated tests, without a cutoff at the poles. The pointwise error is small after multiplication by the polar radius. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace Ordered.Charts.RingHeat
open Latitude

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The metric operator on a separated function w/ρ times a sphere test. -/
def metric (F : Factor P) (w w2 : ℝ → ℝ) (k a : ℕ) (β : ℝ) (y : Coordinates) :=
  (F.w y.1 * (w y.1/F.u y.1) - w2 y.1)/F.u y.1^5 * sphereTest P k a β y.2.1 y.2.2 +
    (w y.1/F.u y.1)/(F.u y.1^4*P.R^2) * (degree k a * sphereTest P k a β y.2.1 y.2.2 -
      a*(a-1) * sphereTest P k (a-2) β y.2.1 y.2.2)

theorem ring_consistent {w w1 w2 : ℝ → ℝ} (pw : Function.Periodic w P.period)
    (hw1 : ∀ t, HasDerivAt w (w1 t) t) (hw2 : ∀ t, HasDerivAt w1 (w2 t) t) (cw : Continuous w2)
    (k a : ℕ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let F := P.smoothFactor ℓ hℓ hT
    ∀ᶠ p : Counts in fine, ∀ x : Ring p.1.1 p.1.2.1 p.1.2.2,
      |(ringMesh P hℓ hT p).lap (fun z => test P (fun t => w t/F.u t) k a β (center P z)) x -
        metric P F w w2 k a β (center P x)| ≤ ε / sin (midAngle x.2.1) := by
  intro F
  have hTp := P.period_pos
  obtain ⟨W,hW⟩ := periodic_bounded hTp pw
    (continuous_iff_continuousAt.mpr fun t => (hw1 t).continuousAt)
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  let η := ε/(2*W+2)
  have hη : 0 < η := by unfold η; positivity
  have hηε : η * (2*W+2) = ε := by unfold η; field_simp
  obtain ⟨d1,hd1,h1⟩ := differences hTp pw hw1 hw2 cw hη
  obtain ⟨d2,hd2,h2⟩ := differences hTp F.periodic F.first F.second F.cont hη
  have hf := fine_iff.mp (tendsto_id (α := Counts) (x := fine))
  have l1 := (tendsto_const_div_atTop_nhds_zero_nat P.period).comp hf.2.2
  filter_upwards [l1.eventually (gt_mem_nhds hd1), l1.eventually (gt_mem_nhds hd2),
    sphere_consistent P k a β hη] with p g1 g2 g3
  rintro ⟨t,i,j⟩
  have hR := P.radius_pos
  have hN0 : (0:ℝ) < p.1.2.2 := Nat.cast_pos.mpr (NeZero.pos _)
  have a1 := (h1 (P.period/p.1.2.2) ⟨by positivity, g1⟩ (P.instant t)).1
  have a2 := (h2 (P.period/p.1.2.2) ⟨by positivity, g2⟩ (P.instant t)).1
  have a3 := g3 i j
  have hs : 0 < sin (midAngle i) := by
    have := radius_pos hR p.2.1 i
    change 0 < P.R * sin (midAngle i) at this
    exact pos_of_mul_pos_right this hR.le
  have hu := P.root_bounds hℓ hT (P.instant t)
  change 1 ≤ F.u (P.instant t) ∧ _ at hu
  let q (z : Latitude.Sites p.1.1 p.1.2.1) := zonal k a (midAngle z.1) *
    wave k β (z.2.val * longitude p.1.2.1)
  have ht (z : Ring p.1.1 p.1.2.1 p.1.2.2) : test P (fun t => w t/F.u t) k a β (center P z) =
      (w (P.instant z.1)/F.u (P.instant z.1)) * q z.2 := by
    unfold test sphereTest
    rw [center_angle P (NeZero.pos _)]
    rfl
  have hl : ringMesh P hℓ hT p = (P.ring p.1.1 p.1.2.1 p.1.2.2).change
      fun z => (F.u (P.instant z.1))^2 := rfl
  have hu' (z : Ring p.1.1 p.1.2.1 p.1.2.2) : 0 < F.u (P.instant z.1) := F.pos _
  rw [hl, change_lap _ (ρ := fun z : Ring p.1.1 p.1.2.1 p.1.2.2 => F.u (P.instant z.1)) hu']
  simp only [ht]
  have c1 : (fun z : Ring p.1.1 p.1.2.1 p.1.2.2 => F.u (P.instant z.1) *
      (w (P.instant z.1)/F.u (P.instant z.1) * q z.2)) = fun z => w (P.instant z.1) * q z.2 := by
    funext z
    have := (hu' z).ne'
    field_simp
  have hsv := sphere_valid hR p.1.1 p.1.2.1
  have hε' : 0 < P.period/p.1.2.2 := by positivity
  have c2 : (P.ring p.1.1 p.1.2.1 p.1.2.2).lap (fun z => w (P.instant z.1) * q z.2) (t,i,j) =
      w (P.instant t) * (sphere P.R p.1.1 p.1.2.1).lap q (i,j) + q (i,j) *
        ((2*w (P.instant t) - w (P.instant t + P.period/p.1.2.2) -
          w (P.instant t - P.period/p.1.2.2))/(P.period/p.1.2.2)^2) := by
    change ((sphere P.R p.1.1 p.1.2.1).periodic p.1.2.2 (P.period/p.1.2.2)).lap _ _ = _
    rw [hsv.periodic_lap hε', CircleHeat.lap]
    dsimp only
    rw [Mesh.lap_scale]
    have n1 : w (P.instant (t+1)) = w (P.instant t + P.period/p.1.2.2) := cyclic_next pw t
    have n2 : w (P.instant (t-1)) = w (P.instant t - P.period/p.1.2.2) := cyclic_prev pw t
    rw [n1, n2]
    ring
  have c3 : (P.ring p.1.1 p.1.2.1 p.1.2.2).lap (fun z => F.u (P.instant z.1)) (t,i,j) =
        (2*F.u (P.instant t) - F.u (P.instant t + P.period/p.1.2.2) -
          F.u (P.instant t - P.period/p.1.2.2))/(P.period/p.1.2.2)^2 := by
    change ((sphere P.R p.1.1 p.1.2.1).periodic p.1.2.2 (P.period/p.1.2.2)).lap _ _ = _
    rw [hsv.periodic_lap hε', CircleHeat.lap]
    dsimp only
    rw [F.sample_next, F.sample_prev]
    have : (sphere P.R p.1.1 p.1.2.1).lap (fun _ => F.u (P.instant t)) (i,j) = 0 := by
      simp [Mesh.lap]
    rw [this, zero_add]
  rw [c1, c2, c3]
  have c4 : metric P F w w2 k a β (center P (t,i,j)) =
      (F.w (P.instant t) * (w (P.instant t)/F.u (P.instant t)) - w2 (P.instant t))/
        F.u (P.instant t)^5 * q (i,j) + (w (P.instant t)/F.u (P.instant t))/
        (F.u (P.instant t)^4*P.R^2) * (degree k a * q (i,j) - a*(a-1) *
          (zonal k (a-2) (midAngle i) * wave k β (j.val * longitude p.1.2.1))) := by
    unfold metric sphereTest
    rw [center_angle P (NeZero.pos _)]
    rfl
  rw [c4]
  change |(sphere P.R p.1.1 p.1.2.1).lap q (i,j) - _| ≤ _ at a3
  set L := (sphere P.R p.1.1 p.1.2.1).lap q (i,j)
  have hq : |q (i,j)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (zonal_le _ _ _) (wave_le _ _ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hwb := hW (P.instant t)
  have hqd : q (i,j) = zonal k a (midAngle i) * wave k β (j.val * longitude p.1.2.1) := rfl
  set U := F.u (P.instant t)
  set y := w (P.instant t)
  set DW := (2*y - w (P.instant t + P.period/p.1.2.2) -
          w (P.instant t - P.period/p.1.2.2))/(P.period/p.1.2.2)^2
  set DU := (2*U - F.u (P.instant t + P.period/p.1.2.2) -
          F.u (P.instant t - P.period/p.1.2.2))/(P.period/p.1.2.2)^2
  set g := wave k β (j.val * longitude p.1.2.1)
  have hU0 : 0 < U := by linarith [hu.1]
  have key : (y*L + q (i,j)*DW - y/U*q (i,j)*DU)/U^5 -
      ((F.w (P.instant t)*(y/U) - w2 (P.instant t))/U^5*q (i,j) + y/U/(U^4*P.R^2) *
        (degree k a*q (i,j) - a*(a-1)*(zonal k (a-2) (midAngle i)*g))) =
      (y*(L - (degree k a * zonal k a (midAngle i) - a*(a-1) * zonal k (a-2) (midAngle i)) *
          g/P.R^2) + q (i,j)*(DW + w2 (P.instant t)) -
        q (i,j)*(y/U)*(DU + F.w (P.instant t)))/U^5 := by
    rw [hqd]
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (show 0 < U^5 by positivity)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ hu.1)).trans ?_
  have hyU : |y/U| ≤ W := by
    rw [abs_div, abs_of_pos hU0]
    exact (div_le_self (abs_nonneg _) hu.1).trans hwb
  have hs1 := sin_le_one (midAngle i)
  have hηs : η ≤ η/sin (midAngle i) := le_div_self hη.le hs hs1
  have b1 : |y*(L - (degree k a * zonal k a (midAngle i) - a*(a-1) *
      zonal k (a-2) (midAngle i)) * g/P.R^2)| ≤ W * (η/sin (midAngle i)) := by
    rw [abs_mul]; exact mul_le_mul hwb a3 (abs_nonneg _) hW0
  have b2 : |q (i,j)*(DW + w2 (P.instant t))| ≤ 1 * (η/sin (midAngle i)) := by
    rw [abs_mul]; exact mul_le_mul hq (a1.trans hηs) (abs_nonneg _) zero_le_one
  have b3 : |q (i,j)*(y/U)*(DU + F.w (P.instant t))| ≤ 1 * W * (η/sin (midAngle i)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hq hyU (abs_nonneg _) zero_le_one) (a2.trans hηs)
      (abs_nonneg _) (by positivity)
  have t1 := abs_sub (y*(L - (degree k a * zonal k a (midAngle i) - a*(a-1) *
      zonal k (a-2) (midAngle i)) * g/P.R^2) + q (i,j)*(DW + w2 (P.instant t)))
      (q (i,j)*(y/U)*(DU + F.w (P.instant t)))
  have t2 := abs_add_le (y*(L - (degree k a * zonal k a (midAngle i) - a*(a-1) *
      zonal k (a-2) (midAngle i)) * g/P.R^2)) (q (i,j)*(DW + w2 (P.instant t)))
  calc _ ≤ W*(η/sin (midAngle i)) + 1*(η/sin (midAngle i)) + 1*W*(η/sin (midAngle i)) := by
        linarith
    _ = η*(2*W+1)/sin (midAngle i) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs.le
      linarith

end Ordered.Charts.RingHeat
end
