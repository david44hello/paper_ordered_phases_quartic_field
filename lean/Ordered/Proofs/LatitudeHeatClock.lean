-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatBounds

/-!
# Lipschitz control in the nearest physical time lift
Compare the shortest
time separation in the Thermal distance and in the line subtractions.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Ordered.Charts

namespace TimeLift

variable {N : ℕ} [NeZero N]

theorem cast_displacement (t u : ZMod N) : (displacement t u : ZMod N) = u-t := by
  simp [displacement]

theorem length (t u : ZMod N) :
    (displacement t u).natAbs = (u-t).valMinAbs.natAbs := by
  have he := (cast_displacement t u).trans (ZMod.coe_valMinAbs _).symm
  apply le_antisymm
  · apply ZMod.natAbs_min_of_le_div_two N _ _ he
    have h := nearest t u
    have hx := (displacement t u).natAbs_eq
    rw [abs_eq_max_neg] at h
    omega
  · exact ZMod.natAbs_min_of_le_div_two N _ _ he.symm (ZMod.natAbs_valMinAbs_le _)

end TimeLift

namespace CircleHeat

variable {N : ℕ} [NeZero N] {ε : ℝ}

theorem distance_step (hε : 0 < ε) (t : ZMod N) :
    distance ε t (t+1) ≤ ε ∧ distance ε t (t-1) ≤ ε := by
  constructor
  · apply le_of_sq_le_sq _ hε.le
    exact (lift_sq ε t (t+1) 1 (by simp)).trans_eq (by norm_num)
  · apply le_of_sq_le_sq _ hε.le
    exact (lift_sq ε t (t-1) (-1) (by push_cast; abel)).trans_eq (by norm_num)

theorem distance_diam (hε : 0 < ε) (t u : ZMod N) :
    distance ε t u ≤ N * ε / 2 := by
  have hn : 2 * ((u-t).valMinAbs.natAbs : ℝ) ≤ N := by
    exact_mod_cast show 2 * (u-t).valMinAbs.natAbs ≤ N by
      have := ZMod.natAbs_valMinAbs_le (u-t); omega
  unfold distance
  linarith [mul_le_mul_of_nonneg_left hn hε.le]

end CircleHeat

namespace Physical

variable (P : Physical) {N : ℕ} [NeZero N]

def dt (P : Physical) (N : ℕ) := P.period / N

theorem dt_pos (N : ℕ) [NeZero N] : 0 < P.dt N :=
  div_pos P.period_pos (Nat.cast_pos.mpr (NeZero.pos _))

theorem full_period (N : ℕ) [NeZero N] : N * P.dt N = P.period :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N).ne'

theorem step_le (N : ℕ) [NeZero N] : P.dt N ≤ P.period :=
  (le_mul_of_one_le_left (P.dt_pos N).le
    (by exact_mod_cast (NeZero.pos N) : (1:ℝ) ≤ N)).trans_eq (P.full_period N)

theorem physical_distance (t u : ZMod N) :
    CircleHeat.distance (P.dt N) t u =
      |P.instant u + TimeLift.winding t u * P.period - P.instant t| := by
  have hp := P.dt_pos N
  have he : P.instant u + TimeLift.winding t u * P.period - P.instant t =
      P.dt N * TimeLift.displacement t u := by
    change u.val * P.dt N + _ - t.val * P.dt N = _
    unfold TimeLift.displacement
    push_cast
    linear_combination -(TimeLift.winding t u : ℝ) * P.full_period N
  rw [he, abs_mul, abs_of_pos hp, CircleHeat.distance, ← TimeLift.length]
  simp

theorem distance_bound (t u : ZMod N) :
    CircleHeat.distance (P.dt N) t u ≤ P.period / 2 := by
  simpa only [P.full_period N] using CircleHeat.distance_diam (P.dt_pos N) t u

/-- The derivative only has to be bounded on three adjacent periods. -/
theorem lipschitz_sample {a : ℝ → ℝ} (hper : Function.Periodic a P.period)
    {M : ℝ} (hl : ∀ x ∈ Icc (-P.period) (2*P.period), ∀ y ∈ Icc (-P.period) (2*P.period),
      |a y - a x| ≤ M * |y-x|) (t u : ZMod N) :
    |a (P.instant u) - a (P.instant t)| ≤ M * CircleHeat.distance (P.dt N) t u := by
  have h1 := P.instant_mem t
  have h2 := P.distance_bound t u
  rw [P.physical_distance] at h2 ⊢
  have hv := abs_le.mp h2
  have hp := P.period_pos
  have hm : P.instant t ∈ Icc (-P.period) (2*P.period) := by
    constructor <;> linarith [h1.1,h1.2]
  have hn : P.instant u + TimeLift.winding t u * P.period ∈ Icc (-P.period) (2*P.period) := by
    constructor <;> linarith [h1.1,h1.2,hv.1,hv.2]
  have h := hl _ hm _ hn
  have hper' := hper.zsmul (TimeLift.winding t u) (P.instant u)
  rw [zsmul_eq_mul] at hper'
  rwa [hper'] at h

end Physical

namespace Factor

variable {P : Physical} (F : Factor P)

theorem uniform_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ) [NeZero N] (t u : ZMod N),
    |F.u (P.instant u) - F.u (P.instant t)| ≤ L * CircleHeat.distance (P.dt N) t u := by
  have hp := P.period_pos
  have hc : Continuous (fun t => |F.v t|) :=
    (continuous_iff_continuousAt.mpr fun s => (F.second s).continuousAt).abs
  let S := Icc (-P.period) (2*P.period)
  obtain ⟨r, -, hr⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -P.period ≤ 2*P.period)) hc.continuousOn
  refine ⟨|F.v r|,abs_nonneg _,?_⟩
  have hxy : ∀ x ∈ S, ∀ y ∈ S, x < y → |F.u y - F.u x| ≤ |F.v r| * |y-x| := by
    intro x hx y hy he
    obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope F.u F.v he F.continuous.continuousOn
      (fun t _ => F.first t)
    have hcr : |F.v c| ≤ |F.v r| := hr (show c ∈ S from
      ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩)
    rw [eq_div_iff (sub_pos.mpr he).ne'] at hd
    rw [← hd, abs_mul]
    exact mul_le_mul_of_nonneg_right hcr (abs_nonneg _)
  intro N _ t u
  apply P.lipschitz_sample F.periodic _ t u
  intro x hx y hy
  rcases lt_trichotomy x y with he | rfl | he
  · exact hxy _ hx _ hy he
  · simp
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact hxy _ hy _ hx he

end Factor

end Ordered.Charts
