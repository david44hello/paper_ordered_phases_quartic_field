-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingEvenDefs
public import Ordered.Proofs.LatitudeGeoRingCubeTime

/-! One image times its time distance is bounded. The factor is Lipschitz and its bend is of second order. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built Thermal

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The derivative of a periodic function is periodic. -/
theorem even_periodic {u v : ℝ → ℝ} {c : ℝ} (hu : Function.Periodic u c)
    (h : ∀ t, HasDerivAt u (v t) t) : Function.Periodic v c := by
  intro t
  refine HasDerivAt.unique ?_ (h t)
  refine ((h (t+c)).comp_add_const t c).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => (hu s).symm

theorem even_time : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ (x y : RingSites n m N) (l : ℤ), 2 * |raw x y l| ≤ N →
      P.ringImage n m N l x y * P.evenTime x y l ≤ c ∧ P.evenTime x y l ≤ c := by
  have hp := P.period_pos
  have hs := Latitude.spatial_pos
  have hpi := pi_pos
  let c := 81*Latitude.spatialConstant*(P.period+π)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c+P.period,by linarith,?_⟩
  intro n m N _ _ hn hN x y l hl
  have he := P.step_pos N
  have ht : P.evenTime x y l ≤ P.period := by
    have h1 : 2*|((raw x y l:ℤ):ℝ)| ≤ N := by
      have h2 : ((2*|raw x y l| : ℤ):ℝ) ≤ ((N:ℤ):ℝ) := Int.cast_le.mpr hl
      push_cast at h2
      exact h2
    unfold evenTime
    rw [abs_mul,abs_of_pos he]
    have h3 := P.step_total N
    have h4 := mul_le_mul_of_nonneg_right h1 he.le
    have h5 : 0 ≤ |((raw x y l:ℤ):ℝ)| * (P.period/N) := by positivity
    linarith
  refine ⟨?_,by linarith⟩
  have h := LineWalk.green_displacement he (Latitude.spatial P.hR hn m) x.2 y.2 (raw x y l)
  rw [mul_comm]
  refine le_trans h ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ht π) (by positivity)) ?_
  change c ≤ _
  linarith

theorem even_factor : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N],
    let F := P.smoothFactor ℓ hℓ hT
    ∀ (x y : RingSites n m N) (l : ℤ), 2 * |raw x y l| ≤ N →
      |F.f (P.instant x.1) - F.f (P.instant y.1)| ≤ c * P.evenTime x y l ∧
      |P.srBend F (P.instant x.1) (P.instant y.1)| ≤ c * P.evenTime x y l^2 := by
  let F := P.smoothFactor ℓ hℓ hT
  let g := fun t => 2*(F.u t*F.v t)
  let k := fun t => 2*(F.v t*F.v t + F.u t*F.w t)
  have hf : ∀ t, HasDerivAt F.f (g t) t := fun t => by
    refine ((F.first t).fun_pow 2).congr_deriv ?_
    change _ = 2*(F.u t*F.v t)
    push_cast
    ring
  have hg : ∀ t, HasDerivAt g (k t) t := fun t => ((F.first t).mul (F.second t)).const_mul 2
  have cv : Continuous F.v := continuous_iff_continuousAt.mpr fun t => (F.second t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have ck : Continuous k := ((cv.mul cv).add (F.continuous.mul F.cont)).const_mul 2
  have pf : Function.Periodic F.f P.period := fun t => by
    change F.u (t+P.period)^2 = F.u t^2
    rw [F.periodic]
  have pg := even_periodic pf hf
  have pk := even_periodic pg hg
  obtain ⟨A,hA⟩ := (pg.isBounded_of_continuous P.period_pos.ne' cg).exists_norm_le
  obtain ⟨B,hB⟩ := (pk.isBounded_of_continuous P.period_pos.ne' ck).exists_norm_le
  have hA' (t) : ‖g t‖ ≤ A := hA _ (mem_range_self t)
  have hB' (t) : |k t| ≤ B := hB _ (mem_range_self t)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA' 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  refine ⟨A+B,by positivity,?_⟩
  intro n m N _ _ F' x y l _
  let s := P.instant x.1
  let d := P.instant y.1 - P.instant x.1 + l*P.period
  have hd : P.evenTime x y l = |d| := by
    unfold evenTime
    rw [P.raw_step]
  have h1 : F.f (P.instant y.1) = F.f (s+d) := by
    rw [show s+d = P.instant y.1 + l*P.period by simp only [s,d]; ring]
    exact (pf.int_mul l _).symm
  have h2 : F.f (2*s-P.instant y.1) = F.f (s-d) := by
    rw [show s-d = 2*s-P.instant y.1 - l*P.period by simp only [s,d]; ring]
    exact (pf.sub_int_mul_eq l).symm
  rw [hd]
  constructor
  · change |F.f s - F.f (P.instant y.1)| ≤ _
    rw [h1]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F.f) (f' := g) (s := univ)
      (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => hA' t) convex_univ
      (mem_univ (s+d)) (mem_univ s)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,show s-(s+d) = -d by ring,abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg d))
  · change |F.f (P.instant y.1) + F.f (2*s-P.instant y.1) - 2*F.f s| ≤ _
    rw [h1,h2]
    rcases (abs_nonneg d).eq_or_lt with h0 | h0
    · have hz : d = 0 := abs_eq_zero.mp h0.symm
      rw [hz]
      simp [two_mul]
    · obtain ⟨z,-,hz⟩ := central_difference hf hg s h0
      have hsum : F.f (s+d) + F.f (s-d) = F.f (s+|d|) + F.f (s-|d|) := by
        rcases abs_choice d with h | h <;> rw [h]
        rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]
      rw [div_eq_iff (by positivity)] at hz
      have he : F.f (s+d) + F.f (s-d) - 2*F.f s = k z * |d|^2 := by
        rw [hsum]
        linarith
      rw [he,abs_mul,abs_of_nonneg (sq_nonneg |d|)]
      exact mul_le_mul_of_nonneg_right ((hB' z).trans (by linarith)) (sq_nonneg _)

end Ordered.Charts.Physical
end
