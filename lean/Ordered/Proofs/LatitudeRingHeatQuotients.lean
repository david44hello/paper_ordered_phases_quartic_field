-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsPotential

/-! Uniform convergence of centered difference quotients of periodic functions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology BoundedContinuousFunction
namespace Ordered.Charts.RingHeat

theorem periodic_uniform {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic u T)
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ x y, |x - y| < d → |u x - u y| < ε := by
  have hc : UniformContinuousOn u (Icc (-1) (T+1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hu.continuousOn
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨min d 1, lt_min hd one_pos, fun x y hxy => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hxy
  let k := toIcoDiv hT 0 x
  have hx := toIcoMod_mem_Ico hT 0 x
  rw [toIcoMod, zero_add] at hx
  have h3 := abs_lt.mp h2
  have e := h (x - k • T) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y - k • T)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by
      rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact h1)
  rwa [Real.dist_eq, hp.sub_zsmul_eq, hp.sub_zsmul_eq] at e

theorem periodic_deriv {u v : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic u T)
    (hu : ∀ t, HasDerivAt u (v t) t) : Function.Periodic v T := by
  intro t
  have h1 := (hu (t+T)).comp_add_const t T
  have h2 : (fun x => u (x+T)) = u := funext hp
  rw [h2] at h1
  exact h1.unique (hu t)

/-- Uniform convergence of the centered quotients. -/
theorem differences {u v w : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic u T)
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, HasDerivAt v (w t) t) (hw : Continuous w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ δ ∈ Ioo 0 d, ∀ t, |(2*u t - u (t+δ) - u (t-δ))/δ^2 + w t| ≤ ε ∧
      |(u (t+δ) - u (t-δ))/(2*δ) - v t| ≤ ε := by
  have hpv := periodic_deriv hp hu
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  obtain ⟨d,hd,h1⟩ := periodic_uniform hT (periodic_deriv hpv hv) hw hε
  obtain ⟨e,he,h2⟩ := periodic_uniform hT hpv hcv hε
  refine ⟨min d e, lt_min hd he, fun δ hδ t => ⟨?_,?_⟩⟩
  · obtain ⟨y,hy,ey⟩ := central_difference hu hv t hδ.1
    rw [ey, neg_add_eq_sub, abs_sub_comm]
    exact (h1 _ _ (hy.trans (hδ.2.trans_le (min_le_left _ _)))).le
  · obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope u v (show t-δ < t+δ by linarith [hδ.1])
      (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).continuousOn (fun r _ => hu r)
    rw [show t + δ - (t - δ) = 2*δ by ring] at ey
    rw [← ey]
    exact (h2 _ _ ((abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩ : |y - t| < δ).trans
      (hδ.2.trans_le (min_le_right _ _)))).le

end Ordered.Charts.RingHeat
end
