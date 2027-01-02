-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRing

/-!
# Uniform convergence of V_N
A twice differentiable
periodic square root with continuous second derivative suffices.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Real

namespace Ordered.Charts

/-- Cauchy's mean value theorem applied to the symmetric sum, then
the ordinary mean value theorem applied to the derivative. -/
theorem central_difference {u v w : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, |y - t| < δ ∧ (2*u t - u (t+δ) - u (t-δ)) / δ^2 = -w y := by
  let s := fun r => u (t + r) + u (t - r)
  have hs : ∀ r, HasDerivAt s (v (t+r) - v (t-r)) r := by
    intro r
    have hp := (hu (t+r)).comp r ((hasDerivAt_id' r).const_add t)
    have hm := (hu (t-r)).comp r ((hasDerivAt_id' r).const_sub t)
    simpa [s, Function.comp_def, sub_eq_add_neg] using! hp.add hm
  obtain ⟨c, hc, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope s
    (fun r => v (t+r) - v (t-r)) hδ
    (continuous_iff_continuousAt.mpr (fun r => (hs r).continuousAt)).continuousOn
    (fun r _ => hs r) (fun r => r^2) (fun r => 2*r) (by fun_prop)
    (fun r _ => by simpa using! (hasDerivAt_id' r).pow 2)
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope v w
    (by linarith [hc.1] : t-c < t+c)
    (continuous_iff_continuousAt.mpr (fun r => (hv r).continuousAt)).continuousOn
    (fun r _ => hv r)
  refine ⟨y, abs_lt.mpr ⟨by linarith [hy.1,hc.2], by linarith [hy.2,hc.2]⟩, ?_⟩
  norm_num [s] at e
  rw [ey, ← neg_div, div_eq_div_iff (by positivity) (by linarith [hc.1])]
  linarith

structure Factor (P : Physical) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  pos : ∀ t, 0 < u t
  periodic : Function.Periodic u P.period
  first : ∀ t, HasDerivAt u (v t) t
  second : ∀ t, HasDerivAt v (w t) t
  cont : Continuous w

namespace Factor

variable {P : Physical} (F : Factor P)

def f (t : ℝ) := F.u t ^ 2
theorem positive (t : ℝ) : 0 < F.f t := sq_pos_of_pos (F.pos t)
theorem root (t : ℝ) : sqrt (F.f t) = F.u t := sqrt_sq (F.pos t).le

def potential (t : ℝ) := (F.u t - F.w t) / (F.f t ^ 2 * F.u t)
def discrete (δ t : ℝ) :=
  (F.u t + (2*F.u t - F.u (t+δ) - F.u (t-δ)) / δ^2) / (F.f t ^ 2 * F.u t)

theorem continuous : Continuous F.u :=
  continuous_iff_continuousAt.mpr fun t => (F.first t).continuousAt

theorem uniform {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ δ ∈ Ioo (0 : ℝ) d, ∀ t ∈ Icc (0 : ℝ) P.period,
      |F.discrete δ t - F.potential t| < η := by
  let K := Icc (0 : ℝ) P.period ×ˢ Icc (-1 : ℝ) (P.period + 1)
  let B (p : ℝ × ℝ) := (F.u p.1 - F.w p.2) / (F.f p.1 ^ 2 * F.u p.1)
  have hc : Continuous B := by
    have hu := F.continuous
    have hw := F.cont
    unfold B f
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => F.u p.1 - F.w p.2)).div
      (by fun_prop) (fun p => (mul_pos (sq_pos_of_pos (F.positive _)) (F.pos _)).ne')
  have hu : UniformContinuousOn B K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨d, hd, he⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  refine ⟨min d 1, lt_min hd one_pos, ?_⟩
  rintro δ ⟨hδ, hlo⟩ t ht
  obtain ⟨y, hy, ey⟩ := central_difference F.first F.second t hδ
  have hdt := (lt_min_iff.mp hlo).2
  have hy' := abs_lt.mp hy
  have hm : (t, y) ∈ K := ⟨ht, by constructor <;> linarith [ht.1, ht.2, hy'.1, hy'.2]⟩
  have hn : (t, t) ∈ K := ⟨ht, by constructor <;> linarith [ht.1, ht.2]⟩
  have hdy : dist (t,y) (t,t) < d := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hd (hy.trans (lt_min_iff.mp hlo).1)
  unfold discrete
  rw [ey, ← sub_eq_add_neg]
  exact (Real.dist_eq _ _ ▸ he (t,y) hm (t,t) hn hdy : |B (t,y) - B (t,t)| < η)

end Factor

namespace Physical

variable (P : Physical) {N : ℕ} [NeZero N]

def instant (t : ZMod N) : ℝ := t.val * (P.period / N)

theorem instant_mem (t : ZMod N) : P.instant t ∈ Icc 0 P.period := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp := P.period_pos
  unfold instant
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm P.period]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ZMod.val_lt t).le) hp.le

theorem instant_step (t : ZMod N) :
    P.instant (t + 1) = P.instant t + P.period / N ∨
    P.instant (t + 1) + P.period = P.instant t + P.period / N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  unfold instant
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  by_cases ht : t.val + 1 < N
  · left
    rw [Nat.mod_eq_of_lt ht, Nat.cast_add, Nat.cast_one]
    ring
  · right
    have he : t.val + 1 = N := by have := ZMod.val_lt t; omega
    rw [he, Nat.mod_self, Nat.cast_zero, zero_mul, zero_add, ← add_one_mul]
    rw [← Nat.cast_add_one, he]
    field_simp

end Physical

namespace Factor

variable {P : Physical} (F : Factor P) {N : ℕ} [NeZero N]

theorem sample_next (t : ZMod N) :
    F.u (P.instant (t+1)) = F.u (P.instant t + P.period/N) := by
  rcases P.instant_step t with he | he
  · rw [he]
  · rw [← he, F.periodic]

theorem sample_prev (t : ZMod N) :
    F.u (P.instant (t-1)) = F.u (P.instant t - P.period/N) := by
  have h := P.instant_step (t-1)
  rw [sub_add_cancel] at h
  rcases h with he | he
  · rw [show P.instant t - P.period/N = P.instant (t-1) by linarith]
  · rw [show P.instant (t-1) = (P.instant t - P.period/N) + P.period by linarith,
      F.periodic]

theorem ring_pot {n m : ℕ} [NeZero m] (t : ZMod N) (i : Latitude.Sites n m) :
    (P.ring n m N).pot (fun x => F.f (P.instant x.1)) (t,i) =
      F.discrete (P.period / N) (P.instant t) := by
  unfold Physical.ring
  rw [Mesh.product_pot _ _ _ (Latitude.sphere_valid P.radius_pos n m)
    (fun s => F.f (P.instant s))]
  have hs : (Equiv.addRight (1 : ZMod N)).symm t = t - 1 := by
    apply (Equiv.addRight (1 : ZMod N)).injective
    rw [Equiv.apply_symm_apply]
    exact (sub_add_cancel t 1).symm
  simp only [Mesh.timePotential, F.root, Equiv.coe_addRight, hs,
    sample_next, sample_prev, discrete]

theorem ring_uniform {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ (n m : ℕ) [NeZero m] (i : ZMod N × Latitude.Sites n m),
      |(P.ring n m N).pot (fun x => F.f (P.instant x.1)) i - F.potential (P.instant i.1)| < η := by
  obtain ⟨d, hd, hδ⟩ := F.uniform hη
  obtain ⟨N₀, hN⟩ := exists_nat_gt (P.period / d)
  refine ⟨N₀, ?_⟩
  rintro N hNz hN₀ n m hm ⟨t, i⟩
  rw [ring_pot]
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact hδ _ ⟨div_pos P.period_pos hn, (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hd).mp (hN.trans_le (by exact_mod_cast hN₀)))⟩ _ (P.instant_mem _)

end Factor

namespace Factor

variable {P : Physical} (F : Factor P)

/-- On either exact arc the local exponential has exponent slope
±1/(2R). Both orientations yield the same potential. -/
theorem exact_potential {t c s : ℝ} (hs : s^2 = 1)
    (he : ∀ᶠ x in 𝓝 t, F.f x = exp ((c + s*x) / P.R)) :
    F.potential t = P.V (F.f t) := by
  let b := s / P.R / 2
  let g (x : ℝ) := exp (((c + s*x) / P.R) / 2)
  have hu : F.u =ᶠ[𝓝 t] g := by
    filter_upwards [he] with x hx
    rw [← F.root x, hx, ← Real.exp_half]
  have hd : ∀ x, HasDerivAt g (g x * b) x := by
    intro x
    simpa [b, g] using!
      ((((((hasDerivAt_id' x).const_mul s).const_add c).div_const P.R).div_const 2).exp)
  have hv : F.v =ᶠ[𝓝 t] fun x => g x * b := by
    filter_upwards [eventually_eventually_nhds.mpr hu] with x hx
    exact (F.first x).unique ((hd x).congr_of_eventuallyEq hx)
  have hw := (F.second t).unique (((hd t).mul_const b).congr_of_eventuallyEq hv)
  have hb : b ^ 2 = 1 / (4 * P.R^2) := by unfold b; rw [div_pow, div_pow, hs]; ring
  rw [← hu.eq_of_nhds, mul_assoc, ← sq, hb] at hw
  unfold potential Physical.V
  rw [hw]
  have hp := F.pos t
  have hf := F.positive t
  field_simp

theorem on_arc {t : ℝ} (ht : t ≠ P.period / 2)
    (he : F.f =ᶠ[𝓝 t] P.profile) :
    F.potential t = P.V (P.profile t) := by
  rw [← he.eq_of_nhds]
  rcases lt_or_gt_of_ne ht with h | h
  · apply F.exact_potential (c := 0) (s := 1) (by norm_num)
    filter_upwards [he, gt_mem_nhds h] with x hx hx'
    simp [hx, Physical.profile, min_eq_left (by linarith : x ≤ P.period - x)]
  · apply F.exact_potential (c := P.period) (s := -1) (by norm_num)
    filter_upwards [he, lt_mem_nhds h] with x hx hx'
    rw [hx, Physical.profile, min_eq_right (by linarith : P.period - x ≤ x)]
    simp [sub_eq_add_neg]

end Factor

end Ordered.Charts
