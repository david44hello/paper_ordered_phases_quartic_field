-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatStencil

/-! Consistency of the sphere part on zonal tests with a longitude wave, up to the poles. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace Ordered.Charts.RingHeat
open Latitude

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- Longitude factor with an arbitrary phase. -/
def wave (k : ℕ) (β θ : ℝ) := cos (k*θ + β)

theorem wave_periodic (k : ℕ) (β : ℝ) : Function.Periodic (wave k β) (2*π) := fun θ => by
  rw [wave, show (k:ℝ)*(θ + 2*π) + β = k*θ + β + k*(2*π) by ring, cos_add_nat_mul_two_pi]
  rfl

theorem wave_first (k : ℕ) (β θ : ℝ) : HasDerivAt (wave k β) (-(k * sin (k*θ+β))) θ := by
  have h := (((hasDerivAt_id' θ).const_mul (k:ℝ)).add_const β).cos
  exact h.congr_deriv (by ring)

theorem wave_second (k : ℕ) (β θ : ℝ) :
    HasDerivAt (fun x => -(k * sin (k*x+β))) (-(k^2 * wave k β θ)) θ := by
  have h := ((((hasDerivAt_id' θ).const_mul (k:ℝ)).add_const β).sin.const_mul (k:ℝ)).neg
  exact h.congr_deriv (by unfold wave; ring)

theorem wave_cont (k : ℕ) (β : ℝ) : Continuous (wave k β) := by unfold wave; fun_prop
theorem wave_le (k : ℕ) (β θ : ℝ) : |wave k β θ| ≤ 1 := abs_cos_le_one _

/-- The angular part of a test in physical coordinates. -/
def sphereTest (k a : ℕ) (β : ℝ) (s θ : ℝ) := zonal k a (s/P.R) * wave k β θ

def test (v : ℝ → ℝ) (k a : ℕ) (β : ℝ) (y : Coordinates) :=
  v y.1 * sphereTest P k a β y.2.1 y.2.2

theorem center_angle {n m N : ℕ} (hn : 0 < n) (x : Ring n m N) :
    (center P x).2.1/P.R = midAngle x.2.1 := by
  have := P.radius_pos.ne'
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (x.2.1.val * width P.R n + width P.R n/2)/P.R = _
  unfold width midAngle angle
  push_cast
  field_simp
  ring

/-- Uniform consistency of the round sphere part. -/
theorem sphere_consistent (k a : ℕ) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Counts in fine, ∀ i j,
      |(sphere P.R p.1.1 p.1.2.1).lap (fun x => zonal k a (midAngle x.1) *
          wave k β (x.2.val * longitude p.1.2.1)) (i,j) -
        (degree k a * zonal k a (midAngle i) - a*(a-1) * zonal k (a-2) (midAngle i)) *
          wave k β (j.val * longitude p.1.2.1) / P.R^2| ≤ ε / sin (midAngle i) := by
  have hR := P.radius_pos
  have hR1 : 1 ≤ P.R := P.hR
  obtain ⟨M,hM⟩ := periodic_bounded two_pi_pos
    (periodic_deriv (periodic_deriv (zonal_periodic k a) (zonal_deriv k a)) (zonal_deriv2 k a))
    (zonal2_cont k a)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let η := min 1 (ε/(M+4))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (M+4) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨d1,hd1,h1⟩ := differences two_pi_pos (zonal_periodic k a) (zonal_deriv k a)
    (zonal_deriv2 k a) (zonal2_cont k a) hη
  obtain ⟨d2,hd2,h2⟩ := differences two_pi_pos (wave_periodic k β) (wave_first k β)
    (wave_second k β) (by have := wave_cont k β; fun_prop) hη
  have hf := fine_iff.mp (tendsto_id (α := Counts) (x := fine))
  have l1 := (tendsto_const_div_atTop_nhds_zero_nat π).comp hf.1
  have l2 := (tendsto_const_div_atTop_nhds_zero_nat (2*π)).comp hf.2.1
  have l3 := shape_limit.comp hf.1
  filter_upwards [l1.eventually (gt_mem_nhds hd1), l2.eventually (gt_mem_nhds hd2),
    l3.eventually (Metric.ball_mem_nhds 1 hη)] with p g1 g2 g3 i j
  have hn0 : (0:ℝ) < p.1.1 := Nat.cast_pos.mpr (NeZero.pos _)
  have hm0 : (0:ℝ) < p.1.2.1 := Nat.cast_pos.mpr (NeZero.pos _)
  have a1 := h1 (π/p.1.1) ⟨by positivity, g1⟩ (midAngle i)
  have a2 := (h2 (2*π/p.1.2.1) ⟨by positivity, g2⟩ (j.val * (2*π/p.1.2.1))).1
  have hs : 0 < sin (midAngle i) := by
    have := radius_pos hR p.2.1 i
    change 0 < P.R * sin (midAngle i) at this
    exact pos_of_mul_pos_right this hR.le
  have hs1 := sin_le_one (midAngle i)
  have hsh : |shape p.1.1 - 1| ≤ η := (Real.dist_eq _ _ ▸ (Metric.mem_ball.mp g3)).le
  rw [RingModes.lap_split hR p.2.1]
  dsimp only
  have m1 : (RingModes.merMesh P.R p.1.1).lap (fun i' => zonal k a (midAngle i') *
      wave k β (j.val * longitude p.1.2.1)) i = wave k β (j.val * longitude p.1.2.1) *
      (RingModes.merMesh P.R p.1.1).lap (fun i' => zonal k a (midAngle i')) i := by
    rw [← Mesh.lap_scale]
    congr 1
    funext i'
    ring
  rw [m1, meridian_lap hR p.2.1]
  have n1 : wave k β ((j+1).val * longitude p.1.2.1) =
      wave k β (j.val * (2*π/p.1.2.1) + 2*π/p.1.2.1) := cyclic_next (wave_periodic k β) j
  have n2 : wave k β ((j-1).val * longitude p.1.2.1) =
      wave k β (j.val * (2*π/p.1.2.1) - 2*π/p.1.2.1) := cyclic_prev (wave_periodic k β) j
  rw [n1, n2]
  have eq := zonal_equation k a hs.ne'
  change |_ + _ / (P.R * sin (midAngle i))^2 - _| ≤ _
  rw [← eq]
  have hl : longitude p.1.2.1 = 2*π/p.1.2.1 := rfl
  rw [hl]
  set g := wave k β (j.val * (2*π/p.1.2.1))
  set h := zonal k a (midAngle i)
  set S := sin (midAngle i)
  set D2 := (2*h - zonal k a (midAngle i + π/p.1.1) - zonal k a (midAngle i - π/p.1.1))/(π/p.1.1)^2
  set D1 := (zonal k a (midAngle i + π/p.1.1) - zonal k a (midAngle i - π/p.1.1))/(2*(π/p.1.1))
  set gp := wave k β (j.val * (2*π/p.1.2.1) + 2*π/p.1.2.1)
  set gm := wave k β (j.val * (2*π/p.1.2.1) - 2*π/p.1.2.1)
  set W2 := (2*g - gp - gm)/(2*π/p.1.2.1)^2 with hW2
  have key : g * ((shape p.1.1 * D2 - cos (midAngle i)/S * D1)/P.R^2) +
      (2*(h*g) - h*gp - h*gm)/(2*π/p.1.2.1)^2/(P.R*S)^2 -
      (-zonal2 k a (midAngle i) - cos (midAngle i)/S * zonal1 k a (midAngle i) + k^2/S^2*h) *
        g/P.R^2 =
      (g * ((shape p.1.1 - 1) * D2 + (D2 + zonal2 k a (midAngle i))) -
        g * cos (midAngle i) * (D1 - zonal1 k a (midAngle i))/S +
        (h * (W2 + -(k^2 * g)))/S^2)/P.R^2 := by
    rw [hW2]
    field_simp
    ring
  rw [key]
  have hg : |g| ≤ 1 := wave_le _ _ _
  have hd : |D2| ≤ M + 1 := by
    have t1 := abs_sub (D2 + zonal2 k a (midAngle i)) (zonal2 k a (midAngle i))
    rw [add_sub_cancel_right] at t1
    linarith [a1.1, hM (midAngle i)]
  have b1 : |g * ((shape p.1.1 - 1) * D2 + (D2 + zonal2 k a (midAngle i)))| ≤ η*(M+2)/S := by
    rw [abs_mul]
    have t1 : |(shape p.1.1 - 1) * D2 + (D2 + zonal2 k a (midAngle i))| ≤ η*(M+1) + η := by
      refine (abs_add_le _ _).trans (add_le_add ?_ a1.1)
      rw [abs_mul]
      exact mul_le_mul hsh hd (abs_nonneg _) hη.le
    calc _ ≤ 1 * (η*(M+1) + η) := mul_le_mul hg t1 (abs_nonneg _) zero_le_one
      _ = η*(M+2) := by ring
      _ ≤ _ := le_div_self (by positivity) hs hs1
  have b2 : |g * cos (midAngle i) * (D1 - zonal1 k a (midAngle i))/S| ≤ η/S := by
    rw [abs_div, abs_of_pos hs]
    apply div_le_div_of_nonneg_right _ hs.le
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * η := by
          have := abs_cos_le_one (midAngle i)
          gcongr
          exact a1.2
      _ = _ := by ring
  have b3 : |(h * (W2 + -(k^2 * g)))/S^2| ≤ η/S := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have z : W2 + -(k^2 * g) = 0 := by
        have w0 (θ : ℝ) : wave k β θ = cos β := by simp [wave, hk]
        rw [hW2]
        simp only [g, gp, gm, w0, hk]
        simp
        left; ring
      rw [z]
      simp
      positivity
    · have hh : |h| ≤ S := by
        change |sin (midAngle i)^k * cos (midAngle i)^a| ≤ _
        rw [abs_mul, abs_pow, abs_pow, abs_of_pos hs]
        calc _ ≤ S^k * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)) (by positivity)
          _ ≤ S := by rw [mul_one]; exact pow_le_of_le_one hs.le hs1 hk.ne'
      rw [abs_div, abs_mul, abs_of_pos (show 0 < S^2 by positivity), div_le_div_iff₀ (by positivity) hs]
      calc _ ≤ S * η * S := by gcongr
        _ = _ := by ring
  rw [abs_div, abs_of_pos (show 0 < P.R^2 by positivity)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ hR1)).trans ?_
  have t1 := abs_add_le (g * ((shape p.1.1 - 1) * D2 + (D2 + zonal2 k a (midAngle i))) -
        g * cos (midAngle i) * (D1 - zonal1 k a (midAngle i))/S) ((h * (W2 + -(k^2 * g)))/S^2)
  have t2 := abs_sub (g * ((shape p.1.1 - 1) * D2 + (D2 + zonal2 k a (midAngle i))))
        (g * cos (midAngle i) * (D1 - zonal1 k a (midAngle i))/S)
  calc _ ≤ η*(M+2)/S + η/S + η/S := by linarith
    _ = η*(M+4)/S := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hηε hs.le

end Ordered.Charts.RingHeat
end
