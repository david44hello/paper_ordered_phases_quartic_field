-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatResolvent

/-! The resolvents converge on the image of every separated test. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {q : ℝ} (hq : 1 ≤ q)

omit P in
theorem apply_tendsto {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter β}
    {A : β → E →L[ℝ] E} {L : E →L[ℝ] E} (h : Tendsto A l (𝓝 L)) (x : E) :
    Tendsto (fun p => A p x) l (𝓝 (L x)) :=
  ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto L).comp h

theorem cls_comb {F G : Coordinates → ℝ} (hF : MemLp F 2 (vol P hℓ hT))
    (hG : MemLp G 2 (vol P hℓ hT)) (c : ℝ) :
    cls P hℓ hT (fun y => F y - c * G y) = cls P hℓ hT F - c • cls P hℓ hT G := by
  apply Lp.ext
  have hm : MemLp (fun y => F y - c * G y) 2 (vol P hℓ hT) := hF.sub (hG.const_mul c)
  filter_upwards [cls_ae P hℓ hT hm, cls_ae P hℓ hT hF, cls_ae P hℓ hT hG,
    Lp.coeFn_sub (cls P hℓ hT F) (c • cls P hℓ hT G), Lp.coeFn_smul c (cls P hℓ hT G)]
    with y a b d e f
  rw [a, e, Pi.sub_apply, f, Pi.smul_apply, b, d, smul_eq_mul]

/-- Coefficients of the continuum operator 1 + L/q on a separated test. -/
def high (F : Factor P) (q : ℝ) (w w2 : ℝ → ℝ) (d t : ℝ) :=
  w t/F.u t + ((F.w t*(w t/F.u t) - w2 t)/F.u t^5 + d*((w t/F.u t)/(F.u t^4*P.R^2)))/q
def low (F : Factor P) (q : ℝ) (w : ℝ → ℝ) (t : ℝ) := (w t/F.u t)/(F.u t^4*P.R^2)/q

section Regular
variable (F : Factor P) {w w1 w2 : ℝ → ℝ} (pw : Function.Periodic w P.period)
    (hw1 : ∀ t, HasDerivAt w (w1 t) t) (hw2 : ∀ t, HasDerivAt w1 (w2 t) t) (cw : Continuous w2)
include pw hw1

theorem ratio_cont : Continuous fun t => w t/F.u t :=
  (continuous_iff_continuousAt.mpr fun t => (hw1 t).continuousAt).div F.continuous
    fun t => (F.pos t).ne'

theorem low_cont : Continuous (low P F q w) := by
  have h1 := ratio_cont P F pw hw1
  have h2 := F.continuous
  have hR := P.radius_pos.ne'
  unfold low
  exact (h1.div (by fun_prop) fun t => mul_ne_zero (pow_ne_zero _ (F.pos t).ne')
    (pow_ne_zero _ hR)).div_const q

omit hw1 in
theorem low_periodic : Function.Periodic (low P F q w) P.period := fun t => by
  simp only [low, pw t, F.periodic t]

include hw2 cw

theorem high_cont (d : ℝ) : Continuous (high P F q w w2 d) := by
  have h1 := ratio_cont P F pw hw1
  have h2 := F.continuous
  have h3 := F.cont
  have hR := P.radius_pos.ne'
  unfold high
  have h4 : Continuous fun t => (F.w t*(w t/F.u t) - w2 t)/F.u t^5 :=
    ((h3.mul h1).sub cw).div (by fun_prop) fun t => pow_ne_zero _ (F.pos t).ne'
  have h5 : Continuous fun t => (w t/F.u t)/(F.u t^4*P.R^2) :=
    h1.div (by fun_prop) fun t => mul_ne_zero (pow_ne_zero _ (F.pos t).ne') (pow_ne_zero _ hR)
  fun_prop

omit cw in
theorem high_periodic (d : ℝ) : Function.Periodic (high P F q w w2 d) P.period := fun t => by
  have h1 := periodic_deriv (periodic_deriv pw hw1) hw2 t
  have h2 := periodic_deriv (periodic_deriv F.periodic F.first) F.second t
  simp only [high, pw t, F.periodic t, h1, h2]

end Regular

theorem test_mem2 {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g P.period)
    (k a : ℕ) (β : ℝ) : MemLp (test P g k a β) 2 (vol P hℓ hT) := by
  obtain ⟨B,hB⟩ := periodic_bounded P.period_pos hp hg
  exact bounded_mem P hℓ hT (test_cont P hg k a β) (test_bound P hB k a β)

/-- The resolvents on the image of a separated test. -/
theorem core_limit {w w1 w2 : ℝ → ℝ} (pw : Function.Periodic w P.period)
    (hw1 : ∀ t, HasDerivAt w (w1 t) t) (hw2 : ∀ t, HasDerivAt w1 (w2 t) t) (cw : Continuous w2)
    (k a : ℕ) (β : ℝ) :
    let F := P.smoothFactor ℓ hℓ hT
    Tendsto (fun p => res P hℓ hT hq p
      (cls P hℓ hT (test P (high P F q w w2 (degree k a)) k a β) -
        (a*(a-1):ℝ) • cls P hℓ hT (test P (low P F q w) k (a-2) β))) fine
      (𝓝 (cls P hℓ hT (test P (fun t => w t/F.u t) k a β))) := by
  intro F
  have hq0 : 0 < q := by linarith
  have c1 := ratio_cont P F pw hw1
  have c2 := low_cont P (q := q) F pw hw1
  have c3 := high_cont P (q := q) F pw hw1 hw2 cw (degree k a)
  have p1 : Function.Periodic (fun t => w t/F.u t) P.period := fun t => by
    simp only [pw t, F.periodic t]
  have p2 := low_periodic P (q := q) F pw
  have p3 := high_periodic P (q := q) F pw hw1 hw2 (degree k a)
  obtain ⟨B1,b1⟩ := periodic_bounded P.period_pos p1 c1
  obtain ⟨B2,b2⟩ := periodic_bounded P.period_pos p2 c2
  obtain ⟨B3,b3⟩ := periodic_bounded P.period_pos p3 c3
  rw [← cls_comb P hℓ hT (test_mem2 P hℓ hT c3 p3 k a β) (test_mem2 P hℓ hT c2 p2 k (a-2) β)]
  have t1 := test_cont P c3 k a β
  have t2 := test_cont P c2 k (a-2) β
  refine stable P hℓ hT hq (A := B1) (B := B3 + |(a*(a-1):ℝ)| * B2) (test_cont P c1 k a β)
    (by fun_prop) (test_bound P b1 k a β) (fun y => ?_) (fun ε hε => ?_)
  · refine (abs_sub _ _).trans (add_le_add (test_bound P b3 k a β y) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (test_bound P b2 k (a-2) β y) (abs_nonneg _)
  · filter_upwards [ring_consistent P hℓ hT pw hw1 hw2 cw k a β hε] with p hp x
    have h1 := hp x
    have e1 : (slowMesh P hℓ hT q p).op (fun z => test P (fun t => w t/F.u t) k a β (center P z)) x =
        test P (fun t => w t/F.u t) k a β (center P x) +
        (ringMesh P hℓ hT p).lap (fun z => test P (fun t => w t/F.u t) k a β (center P z)) x/q := by
      change _ + (slowMesh P hℓ hT q p).lap _ x = _
      rw [slow_lap]
    have e2 (y : Coordinates) : test P (high P F q w w2 (degree k a)) k a β y -
        a*(a-1)*test P (low P F q w) k (a-2) β y =
        test P (fun t => w t/F.u t) k a β y + metric P F w w2 k a β y/q := by
      simp only [test, high, low, metric]
      ring
    rw [e1, e2, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hq0]
    exact (div_le_self (abs_nonneg _) hq).trans h1

end Ordered.Charts.RingHeat
end
