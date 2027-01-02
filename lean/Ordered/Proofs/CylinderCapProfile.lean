-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderSource
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The exterior profile as a function of squared distance and the affine function joining its first derivative. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Cap

variable {R r : ℝ} {x : Sphere3 R} {p : Cyl R}

def outer (s : ℝ) := yukawaProfile (√s)
def slope (r : ℝ) := deriv yukawaProfile r / (2*r)
def innerPart (r s : ℝ) := yukawaProfile r + slope r * (s - r^2)

theorem differentiable_yuk {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ 2 yukawaProfile s :=
  profile_regular.1.contDiffAt (Ioi_mem_nhds hs)

theorem derivative_yuk {s : ℝ} (hs : 0 < s) :
    HasDerivAt yukawaProfile (deriv yukawaProfile s) s :=
  ((differentiable_yuk hs).differentiableAt (by norm_num)).hasDerivAt

theorem smooth_out {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ 2 outer s :=
  (differentiable_yuk (sqrt_pos.mpr hs)).comp s
    (contDiffAt_id.sqrt hs.ne')

theorem outer_at {s : ℝ} (hs : 0 < s) : HasDerivAt outer (slope (√s)) s := by
  have h := (derivative_yuk (sqrt_pos.mpr hs)).comp s (Real.hasDerivAt_sqrt hs.ne')
  simpa only [slope,div_eq_mul_inv,one_mul] using! h

theorem outer_value (hr : 0 < r) : outer (r^2) = yukawaProfile r := by
  rw [outer, sqrt_sq hr.le]

theorem outer_first (hr : 0 < r) : deriv outer (r^2) = slope r := by
  rw [(outer_at (pow_pos hr 2)).deriv, sqrt_sq hr.le]

theorem outer_second (hr : 0 < r) :
    deriv (deriv outer) (r^2) =
      (deriv (deriv yukawaProfile) r - deriv yukawaProfile r / r)/(4*r^2) := by
  have he : deriv outer =ᶠ[𝓝 (r^2)] fun y => slope (√y) :=
    (lt_mem_nhds (pow_pos hr 2)).mono fun _ h => (outer_at h).deriv
  have h2 := ((differentiable_yuk hr).derivWithin (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have h1 := h2.hasDerivAt.div ((hasDerivAt_id' r).const_mul 2) (by positivity)
  have hh : HasDerivAt slope ((deriv (deriv yukawaProfile) r * (2*r) -
      deriv yukawaProfile r * (2 * 1))/(2*r)^2) r := h1
  have hf := Real.hasDerivAt_sqrt (pow_pos hr 2).ne'
  have hv := hh
  conv at hv => arg 3; rw [← sqrt_sq hr.le]
  rw [he.deriv_eq]
  change deriv (slope ∘ Real.sqrt) (r^2) = _
  rw [(hv.comp (r^2) hf).deriv,sqrt_sq hr.le]
  field_simp
  ring

theorem inner_at (r s : ℝ) : HasDerivAt (innerPart r) (slope r) s := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' s).sub_const (r^2)).const_mul (slope r)).const_add (yukawaProfile r)

theorem inner_smooth (r s : ℝ) : ContDiffAt ℝ 2 (innerPart r) s := by
  unfold innerPart
  fun_prop

theorem decay : ∃ B : ℝ, ∀ s ≥ 1, |outer s| + |deriv outer s| ≤ B * exp (-√s) := by
  obtain ⟨B,h⟩ := profile_regular.2
  refine ⟨B,fun s hs => ?_⟩
  have hr : 1 ≤ √s := one_le_sqrt.mpr hs
  rw [outer,(outer_at (zero_lt_one.trans_le hs)).deriv,slope,abs_div,abs_of_pos
    (by positivity : 0 < 2*√s)]
  exact (add_le_add le_rfl (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*√s))).trans (h _ hr)

end Ordered.FiniteParts.Flux.Cap
end
