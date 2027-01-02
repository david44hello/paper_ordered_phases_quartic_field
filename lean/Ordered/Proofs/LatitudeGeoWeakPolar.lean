-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakZonal

/-! Derivatives of polynomials of a height function in polar coordinates, and the Legendre equation there. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter
open scoped Topology
namespace Ordered.Charts.Zonal

/-- Height over the axis (A,B,C) at polar angle s and longitude θ. -/
def arcHeight (A B C s θ : ℝ) := A*cos s + sin s*(B*cos θ + C*sin θ)

section Derivatives
variable (A B C : ℝ) (p : ℝ[X])

def side (θ : ℝ) := B*cos θ + C*sin θ
def turn (θ : ℝ) := C*cos θ - B*sin θ
def tilt (s θ : ℝ) := cos s*side B C θ - A*sin s

def first (y : ℝ × ℝ) := (derivative p).eval (arcHeight A B C y.1 y.2) * tilt A B C y.1 y.2
def second (y : ℝ × ℝ) :=
  (derivative (derivative p)).eval (arcHeight A B C y.1 y.2) * tilt A B C y.1 y.2^2 -
    (derivative p).eval (arcHeight A B C y.1 y.2) * arcHeight A B C y.1 y.2
/-- The second longitude derivative divided by sin s. -/
def around (y : ℝ × ℝ) :=
  (derivative (derivative p)).eval (arcHeight A B C y.1 y.2) * sin y.1 * turn B C y.2^2 -
    (derivative p).eval (arcHeight A B C y.1 y.2) * side B C y.2

theorem side_deriv (θ : ℝ) : HasDerivAt (side B C) (turn B C θ) θ :=
  (((hasDerivAt_cos θ).const_mul B).add ((hasDerivAt_sin θ).const_mul C)).congr_deriv
    (by unfold turn; ring)

theorem turn_deriv (θ : ℝ) : HasDerivAt (turn B C) (-side B C θ) θ :=
  (((hasDerivAt_cos θ).const_mul C).sub ((hasDerivAt_sin θ).const_mul B)).congr_deriv
    (by unfold side; ring)

theorem height_polar (s θ : ℝ) :
    HasDerivAt (fun x => arcHeight A B C x θ) (tilt A B C s θ) s :=
  (((hasDerivAt_cos s).const_mul A).add ((hasDerivAt_sin s).mul_const _)).congr_deriv
    (by unfold tilt side; ring)

theorem tilt_polar (s θ : ℝ) :
    HasDerivAt (fun x => tilt A B C x θ) (-arcHeight A B C s θ) s :=
  (((hasDerivAt_cos s).mul_const _).sub ((hasDerivAt_sin s).const_mul A)).congr_deriv
    (by unfold arcHeight side; ring)

theorem height_around (s θ : ℝ) :
    HasDerivAt (fun x => arcHeight A B C s x) (sin s * turn B C θ) θ :=
  ((side_deriv B C θ).const_mul (sin s)).const_add (A*cos s)

theorem eval_first (s θ : ℝ) :
    HasDerivAt (fun x => p.eval (arcHeight A B C x θ)) (first A B C p (s,θ)) s :=
  (Polynomial.hasDerivAt p _).comp s (height_polar A B C s θ)

theorem eval_second (s θ : ℝ) :
    HasDerivAt (fun x => first A B C p (x,θ)) (second A B C p (s,θ)) s := by
  have h := ((Polynomial.hasDerivAt (derivative p) _).comp s (height_polar A B C s θ)).mul
    (tilt_polar A B C s θ)
  refine h.congr_deriv ?_
  simp only [second, Function.comp_apply]
  ring

theorem eval_around (s θ : ℝ) :
    HasDerivAt (fun x => p.eval (arcHeight A B C s x))
      ((derivative p).eval (arcHeight A B C s θ) * (sin s * turn B C θ)) θ :=
  (Polynomial.hasDerivAt p _).comp θ (height_around A B C s θ)

theorem eval_around2 (s θ : ℝ) :
    HasDerivAt (fun x => (derivative p).eval (arcHeight A B C s x) * (sin s * turn B C x))
      (sin s * around A B C p (s,θ)) θ := by
  have h := ((Polynomial.hasDerivAt (derivative p) _).comp θ (height_around A B C s θ)).mul
    ((turn_deriv B C θ).const_mul (sin s))
  refine h.congr_deriv ?_
  simp only [around, Function.comp_apply]
  ring

/-- The Legendre equation in polar coordinates. -/
theorem polar_equation (h1 : A^2 + B^2 + C^2 = 1) {s : ℝ} (hs : sin s ≠ 0) (θ : ℝ) :
    second A B C p (s,θ) + cos s/sin s * first A B C p (s,θ) + around A B C p (s,θ)/sin s =
      (legendre p).eval (arcHeight A B C s θ) := by
  rw [legendre_eval]
  have hc := sin_sq_add_cos_sq s
  have hd := sin_sq_add_cos_sq θ
  have e1 : tilt A B C s θ^2 + turn B C θ^2 = 1 - arcHeight A B C s θ^2 := by
    unfold tilt turn arcHeight side
    linear_combination (A^2 + (B*cos θ + C*sin θ)^2) * hc + (B^2 + C^2) * hd + h1
  have e2 : cos s * tilt A B C s θ - side B C θ = -sin s * arcHeight A B C s θ := by
    unfold tilt arcHeight side
    linear_combination (B*cos θ + C*sin θ) * hc
  unfold second first around
  dsimp only
  rw [← e1]
  field_simp
  linear_combination ((derivative p).eval (arcHeight A B C s θ)) * e2

theorem first_smooth : ContDiff ℝ 1 (first A B C p) := by
  have h := (eval_smooth (derivative p) (n := 1))
  have hh : ContDiff ℝ 1 fun y : ℝ × ℝ => arcHeight A B C y.1 y.2 := by unfold arcHeight; fun_prop
  have ht : ContDiff ℝ 1 fun y : ℝ × ℝ => tilt A B C y.1 y.2 := by unfold tilt side; fun_prop
  exact (h.comp hh).mul ht

theorem second_smooth : ContDiff ℝ 1 (second A B C p) := by
  have h := (eval_smooth (derivative p) (n := 1))
  have h2 := (eval_smooth (derivative (derivative p)) (n := 1))
  have hh : ContDiff ℝ 1 fun y : ℝ × ℝ => arcHeight A B C y.1 y.2 := by unfold arcHeight; fun_prop
  have ht : ContDiff ℝ 1 fun y : ℝ × ℝ => tilt A B C y.1 y.2 := by unfold tilt side; fun_prop
  exact ((h2.comp hh).mul (ht.pow 2)).sub ((h.comp hh).mul hh)

theorem around_smooth : ContDiff ℝ 1 (around A B C p) := by
  have h := (eval_smooth (derivative p) (n := 1))
  have h2 := (eval_smooth (derivative (derivative p)) (n := 1))
  have hh : ContDiff ℝ 1 fun y : ℝ × ℝ => arcHeight A B C y.1 y.2 := by unfold arcHeight; fun_prop
  have ht : ContDiff ℝ 1 fun y : ℝ × ℝ => turn B C y.2 := by unfold turn; fun_prop
  have hs : ContDiff ℝ 1 fun y : ℝ × ℝ => side B C y.2 := by unfold side; fun_prop
  have hr : ContDiff ℝ 1 fun y : ℝ × ℝ => sin y.1 := by fun_prop
  exact (((h2.comp hh).mul hr).mul (ht.pow 2)).sub ((h.comp hh).mul hs)

end Derivatives

end Ordered.Charts.Zonal
end
