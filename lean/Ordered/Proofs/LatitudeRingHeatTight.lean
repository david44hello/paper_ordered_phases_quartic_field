-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatDefect

/-! One finite-dimensional space approximates bounded graph functions of bounded energy, for all fine ring graphs. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem norm_of_sq {x : Space (vol P hℓ hT)} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖^2 ≤ c^2) : ‖x‖ ≤ c :=
  le_of_sq_le_sq h hc

/-- Compare the graph step function with the coarse one. -/
theorem coarse_error {η : ℝ} (hη : 0 < η) (p : Counts) (v : ℕ × ℕ × ℕ → ℝ) {S : ℝ}
    (hv : ∀ z, |v z| ≤ S) :
    ‖up (ringCells P hℓ hT p) (fun i => v (cell P η i)) -
      (step_coarse_mem P hℓ hT v hη).toLp _‖^2 ≤
      S^2 * ∫ x, defect P hℓ hT η p x ^ 2 ∂vol P hℓ hT := by
  rw [Heat.Kernel.sq_norm, ← integral_const_mul]
  have hS : 0 ≤ S := (abs_nonneg _).trans (hv 0)
  have hd : MemLp (defect P hℓ hT η p) 2 (vol P hℓ hT) :=
    MemLp.of_bound (defect_meas P hℓ hT η p).aestronglyMeasurable (25^3+3)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (defect_nn P hℓ hT η p x)]
        exact defect_le P hℓ hT η p x)
  apply integral_mono_ae (Lp.memLp _).integrable_sq (hd.integrable_sq.const_mul _)
  filter_upwards [Lp.coeFn_sub (up (ringCells P hℓ hT p) (fun i => v (cell P η i)))
    ((step_coarse_mem P hℓ hT v hη).toLp _), lift_ae (ringCells P hℓ hT p) (fun i => v (cell P η i)),
    (step_coarse_mem P hℓ hT v hη).coeFn_toLp] with x h1 h2 h3
  rw [h1, Pi.sub_apply, up_apply, h2, h3, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  change |√((ringCells P hℓ hT p).density (siteAt P p x)) * v (cell P η (siteAt P p x)) -
    v (coarse P η x)| ≤ _
  have h4 : √((ringCells P hℓ hT p).density (siteAt P p x)) * v (cell P η (siteAt P p x)) -
      v (coarse P η x) = (√((ringCells P hℓ hT p).density (siteAt P p x)) - 1) *
        v (cell P η (siteAt P p x)) + (v (cell P η (siteAt P p x)) - v (coarse P η x)) := by ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, defect, mul_add, mul_comm S]
  refine add_le_add (mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)) ?_
  by_cases h5 : cell P η (siteAt P p x) = coarse P η x
  · simp [h5]
  · rw [indicator_of_mem (show x ∈ {x | cell P η (siteAt P p x) ≠ coarse P η x} from h5)]
    linarith [abs_sub (v (cell P η (siteAt P p x))) (v (coarse P η x)),
      hv (cell P η (siteAt P p x)), hv (coarse P η x)]

/-- Uniform energy and supremum bounds give the common approximation. -/
theorem tight_of_bounds
    (B : ∀ p : Counts, (Ring p.1.1 p.1.2.1 p.1.2.2 → ℝ) →L[ℝ] (Ring p.1.1 p.1.2.1 p.1.2.2 → ℝ))
    {C S : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S)
    (he : ∀ p u, (ringMesh P hℓ hT p).energy (B p u) ≤ C * (ringMesh P hℓ hT p).L2sq u)
    (hs : ∀ p u i, (B p u i)^2 ≤ S^2 * (ringMesh P hℓ hT p).L2sq u) :
    Tight fine fun p => conj (ringCells P hℓ hT p) (B p) := by
  intro ε hε
  let A := 25^3 * (12 * (2 + P.R^2)) * (C+1)
  have hA : 0 < A := by unfold A; positivity
  let η := ε/(2*√A)
  have hη : 0 < η := by unfold η; positivity
  have hAη : A * η^2 = (ε/2)^2 := by
    have := sq_sqrt hA.le
    unfold η
    rw [div_pow, mul_pow, this]
    field_simp
  refine ⟨tiles P hℓ hT hη, inferInstance, ?_⟩
  have hsmall : ∀ᶠ p in fine, S^2 * ∫ x, defect P hℓ hT η p x ^ 2 ∂vol P hℓ hT < (ε/2)^2 := by
    have h := (defect_limit P hℓ hT hη).const_mul (S^2)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall, steps_small P hη] with p h1 ⟨h2,h3,h4⟩ x
  let u := B p (down (ringCells P hℓ hT p) x)
  have hv := ringValid P hℓ hT p
  have hx := down_sq (ringCells P hℓ hT p) hv x
  have hu : ∀ i, |u i| ≤ S * ‖x‖ := fun i => by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (hs p _ i).trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  obtain ⟨v,hv1,hv2⟩ := average_error P hη p.2.1 u hu
  refine ⟨_, step_tiles P hℓ hT hη v, ?_⟩
  have e1 : ‖up (ringCells P hℓ hT p) (fun i => u i - v (cell P η i))‖ ≤ ε/2 * ‖x‖ := by
    apply norm_of_sq P hℓ hT (by positivity)
    rw [up_norm _ hv]
    have k1 : meshError P p.1.1 p.1.2.1 p.1.2.2 η ≤ 12 * (2 + P.R^2) * η^2 := by
      have d1 := (P.dt_pos p.1.2.2).le
      have d2 := (width_pos P.radius_pos p.2.1).le
      have d3 := (longitude_pos p.1.2.1).le
      have r1 : (η + P.dt p.1.2.2)^2 ≤ (2*η)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have r2 : (η + width P.R p.1.1)^2 ≤ (2*η)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have r3 : (P.R * (η + longitude p.1.2.1))^2 ≤ (P.R * (2*η))^2 := by
        have := P.radius_pos
        gcongr
        linarith
      unfold meshError
      linarith [show (P.R * (2*η))^2 = 4 * P.R^2 * η^2 by ring]
    have k2 := (mesh_energy P hℓ hT p u).trans ((he p _).trans (mul_le_mul_of_nonneg_left hx hC))
    have k3 := (P.ring_valid p.1.1 p.1.2.1 p.1.2.2).energy_nn u
    calc _ ≤ 25^3 * (P.ring p.1.1 p.1.2.1 p.1.2.2).L2sq (fun i => u i - v (cell P η i)) :=
          mesh_sq P hℓ hT p _
      _ ≤ 25^3 * ((12 * (2 + P.R^2) * η^2) * (C * ‖x‖^2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hv2.trans (mul_le_mul k1 k2 k3 (by positivity))
      _ ≤ (A * η^2) * ‖x‖^2 := by
          have : 0 ≤ 25^3 * (12 * (2 + P.R^2)) * η^2 * ‖x‖^2 := by positivity
          unfold A
          linarith
      _ = _ := by rw [hAη]; ring
  have e2 := coarse_error P hℓ hT hη p v hv1
  have e3 : ‖up (ringCells P hℓ hT p) (fun i => v (cell P η i)) -
      (step_coarse_mem P hℓ hT v hη).toLp _‖ ≤ ε/2 * ‖x‖ := by
    apply norm_of_sq P hℓ hT (by positivity)
    refine e2.trans ?_
    rw [mul_pow, mul_pow, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)
  have e4 : conj (ringCells P hℓ hT p) (B p) x - (step_coarse_mem P hℓ hT v hη).toLp _ =
      up (ringCells P hℓ hT p) (fun i => u i - v (cell P η i)) +
      (up (ringCells P hℓ hT p) (fun i => v (cell P η i)) -
        (step_coarse_mem P hℓ hT v hη).toLp _) := by
    rw [show (fun i => u i - v (cell P η i)) = u - fun i => v (cell P η i) from rfl, map_sub]
    change up _ u - _ = _
    abel
  rw [e4]
  exact (norm_add_le _ _).trans (by linarith)

end Ordered.Charts.RingHeat
end
