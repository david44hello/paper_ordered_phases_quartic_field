-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakLegendre
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat

/-! Zonal functions around an arbitrary axis, constant on rays, and their Laplacian. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace Ordered.Charts.Zonal

abbrev V := EuclideanSpace ℝ (Fin 3)

def height (e x : V) := ⟪e,x⟫ / ‖x‖
def zonal (e : V) (p : ℝ[X]) (x : V) := p.eval (height e x)

theorem height_smooth (e : V) {x : V} (hx : x ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n (height e) x :=
  (contDiffAt_const.inner ℝ contDiffAt_id).div (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

theorem eval_smooth (p : ℝ[X]) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) n

theorem zonal_smooth (e : V) (p : ℝ[X]) {x : V} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (zonal e p) x :=
  (eval_smooth p).contDiffAt.comp x (height_smooth e hx)

theorem zonal_scale (e : V) (p : ℝ[X]) {r : ℝ} (hr : 0 < r) (x : V) :
    zonal e p (r • x) = zonal e p x := by
  unfold zonal height
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr.le, mul_div_mul_left _ _ hr.ne']

/-- A second directional derivative computed along the line. -/
theorem second_line {f : V → ℝ} {x b : V} (hf : ContDiffAt ℝ 2 f x) {g : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => f (x + s • b)) (g t) t)
    (h' : HasDerivAt g a 0) : iteratedFDeriv ℝ 2 f x ![b,b] = a := by
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • b) b t := by
    simpa using ((hasDerivAt_id' t).smul_const b).const_add x
  have hc : Tendsto (fun s : ℝ => x + s • b) (𝓝 0) (𝓝 x) := by
    have := (hl 0).continuousAt.tendsto
    simpa using this
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • b) b) (fderiv ℝ (fderiv ℝ f) x b b) 0 := by
    have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0:ℝ) • b) := by
      simpa using h1.hasFDerivAt
    have h5 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • b)) (fderiv ℝ (fderiv ℝ f) x b) 0 :=
      h3.comp_hasDerivAt (0:ℝ) (hl 0)
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt (0:ℝ) h5
  have h4 : (fun s : ℝ => fderiv ℝ f (x + s • b) b) =ᶠ[𝓝 0] g := by
    have h5 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
    filter_upwards [h, hc.eventually h5] with t ht hd
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hl t)).unique ht
  rw [iteratedFDeriv_two_apply]
  exact h2.unique (h'.congr_of_eventuallyEq h4)

variable {A B N D : ℝ}

theorem line_first (t : ℝ) (h : 0 < N + 2*t*D + t^2) :
    HasDerivAt (fun s => (A+s*B)/√(N+2*s*D+s^2))
      (B/√(N+2*t*D+t^2) - (A+t*B)*(D+t)/√(N+2*t*D+t^2)^3) t := by
  have h1 : HasDerivAt (fun s => N+2*s*D+s^2) (2*D+2*t) t := by
    have := (((hasDerivAt_id' t).const_mul 2).mul_const D).const_add N |>.add (hasDerivAt_pow 2 t)
    exact this.congr_deriv (by norm_num)
  have h2 := h1.sqrt h.ne'
  have h3 : HasDerivAt (fun s => A+s*B) B t := by
    simpa using ((hasDerivAt_id' t).mul_const B).const_add A
  have hs := sqrt_pos.mpr h
  refine (h3.div h2 hs.ne').congr_deriv ?_
  field_simp

theorem line_second (h : 0 < N) :
    HasDerivAt (fun t => B/√(N+2*t*D+t^2) - (A+t*B)*(D+t)/√(N+2*t*D+t^2)^3)
      (-2*B*D/√N^3 - A/√N^3 + 3*A*D^2/√N^5) 0 := by
  have h1 : HasDerivAt (fun s => N+2*s*D+s^2) (2*D) 0 := by
    have := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const D).const_add N |>.add
      (hasDerivAt_pow 2 0)
    exact this.congr_deriv (by norm_num)
  have h0 : N+2*(0:ℝ)*D+0^2 = N := by ring
  have h2 := h1.sqrt (by rw [h0]; exact h.ne')
  have h3 : HasDerivAt (fun s => A+s*B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A
  have h4 : HasDerivAt (fun s => D+s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add D
  have hs := sqrt_pos.mpr h
  have hp : √(N+2*(0:ℝ)*D+0^2) ≠ 0 := by rw [h0]; exact hs.ne'
  refine (((hasDerivAt_const (0:ℝ) B).div h2 hp).sub ((h3.mul h4).div (h2.pow 3)
    (pow_ne_zero 3 hp))).congr_deriv ?_
  simp only [h0, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- The Laplacian of a zonal function is the Legendre operator over |x|². -/
theorem zonal_laplacian {e : V} (he : ‖e‖ = 1) (p : ℝ[X]) {x : V} (hx : x ≠ 0) :
    Laplacian.laplacian (zonal e p) x = (legendre p).eval (height e x) / ‖x‖^2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let r := ‖x‖
  let c := height e x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hN : 0 < ‖x‖^2 := by positivity
  have hrs : √(‖x‖^2) = r := sqrt_sq hr.le
  let d1 (i : Fin 3) := ⟪e,b i⟫/r - ⟪e,x⟫*⟪x,b i⟫/r^3
  let d2 (i : Fin 3) := -2*⟪e,b i⟫*⟪x,b i⟫/r^3 - ⟪e,x⟫/r^3 + 3*⟪e,x⟫*⟪x,b i⟫^2/r^5
  have term (i : Fin 3) : iteratedFDeriv ℝ 2 (zonal e p) x ![b i,b i] =
      (derivative (derivative p)).eval c * d1 i^2 + (derivative p).eval c * d2 i := by
    have hb : ‖b i‖ = 1 := b.orthonormal.1 i
    let φ (s : ℝ) := (⟪e,x⟫+s*⟪e,b i⟫)/√(‖x‖^2+2*s*⟪x,b i⟫+s^2)
    let φ' (t : ℝ) := ⟪e,b i⟫/√(‖x‖^2+2*t*⟪x,b i⟫+t^2) -
      (⟪e,x⟫+t*⟪e,b i⟫)*(⟪x,b i⟫+t)/√(‖x‖^2+2*t*⟪x,b i⟫+t^2)^3
    have hφ (s : ℝ) : zonal e p (x + s • b i) = p.eval (φ s) := by
      have h1 : ‖x + s • b i‖ = √(‖x‖^2+2*s*⟪x,b i⟫+s^2) := by
        rw [← sqrt_sq (norm_nonneg (x + s • b i)), norm_add_sq_real, real_inner_smul_right,
          norm_smul, hb, mul_one, Real.norm_eq_abs, sq_abs]
        ring_nf
      unfold zonal height
      rw [h1, inner_add_right, real_inner_smul_right]
    have h0 : φ 0 = c := by
      simp only [φ, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, hrs]
      rfl
    have h1 : φ' 0 = d1 i := by
      simp only [φ', zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, hrs]
      rfl
    have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < ‖x‖^2+2*t*⟪x,b i⟫+t^2 := by
      have : Continuous fun t : ℝ => ‖x‖^2+2*t*⟪x,b i⟫+t^2 := by fun_prop
      exact this.continuousAt.eventually (lt_mem_nhds (by simpa using hN))
    have hz := (line_first (A := ⟪e,x⟫) (B := ⟪e,b i⟫) (N := ‖x‖^2) (D := ⟪x,b i⟫) 0
      (by simpa using hN))
    refine second_line (zonal_smooth e p hx) (g := fun t => (derivative p).eval (φ t) * φ' t) ?_ ?_
    · filter_upwards [hpos] with t ht
      have h2 := (p.hasDerivAt (φ t)).comp t (line_first t ht)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall hφ)
    · have h2 := ((derivative p).hasDerivAt (φ 0)).comp 0 hz
      have h3 := h2.mul (line_second (A := ⟪e,x⟫) (B := ⟪e,b i⟫) (D := ⟪x,b i⟫) hN)
      refine h3.congr_deriv ?_
      change (derivative (derivative p)).eval (φ 0) * φ' 0 * φ' 0 +
        (derivative p).eval (φ 0) * _ = _
      rw [h0, h1, hrs]
      ring
  have s1 : ∑ i, ⟪e,b i⟫^2 = 1 := by
    have := b.sum_sq_inner_left e
    rw [he, one_pow] at this
    exact this
  have s2 : ∑ i, ⟪e,b i⟫*⟪x,b i⟫ = ⟪e,x⟫ := by
    rw [← b.sum_inner_mul_inner e x]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) x]
  have s3 : ∑ i, ⟪x,b i⟫^2 = r^2 := b.sum_sq_inner_left x
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (zonal e p) b) x]
  simp only [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, legendre_eval]
  have hcr : ⟪e,x⟫ = c * r := (div_mul_cancel₀ _ hr.ne').symm
  have e1 : ∑ i, d1 i^2 = (1-c^2)/r^2 := by
    have : ∀ i, d1 i^2 = ⟪e,b i⟫^2/r^2 - 2*⟪e,x⟫/r^4*(⟪e,b i⟫*⟪x,b i⟫) +
        ⟪e,x⟫^2/r^6*⟪x,b i⟫^2 := fun i => by
      simp only [d1]
      field_simp
      ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum, s1, s2, s3, hcr]
    field_simp
    ring
  have e2 : ∑ i, d2 i = -2*c/r^2 := by
    have : ∀ i, d2 i = -2/r^3*(⟪e,b i⟫*⟪x,b i⟫) - ⟪e,x⟫/r^3 +
        3*⟪e,x⟫/r^5*⟪x,b i⟫^2 := fun i => by
      simp only [d2]
      ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, s2, s3, hcr]
    simp
    field_simp
    ring
  rw [e1, e2]
  change _ = ((1-c^2) * _ - 2*c*_)/r^2
  ring

end Ordered.Charts.Zonal
end
