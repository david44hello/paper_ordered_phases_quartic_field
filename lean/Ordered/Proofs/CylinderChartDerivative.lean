-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChart
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Derivatives in a chart off the polar axis. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

abbrev D := StrongDual ℝ E3
def proj (i : Fin 3) : D := PiLp.proj 2 _ i

theorem at_proj (i : Fin 3) (z : E3) :
    HasFDerivAt (fun x : E3 => x i) (proj i) z :=
  PiLp.hasFDerivAt_apply 2 z i

def rad (z : E3) : D :=
  (normalSphereRadius z)⁻¹ • (z 1 • proj 1 + z 2 • proj 2)

theorem at_rad (hz : 0 < normalSphereRadius z) :
    HasFDerivAt normalSphereRadius (rad z) z := by
  have h : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := by rw [← r_sq]; positivity
  have hc := (((at_proj 1 z).pow 2).fun_add ((at_proj 2 z).pow 2)).sqrt h
  convert! hc using 1
  ext v
  simp [rad,normalSphereRadius,smul_eq_mul,two_smul,pow_one]
  ring

theorem at_sinc {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sinc ((cos u - Real.sinc u) / u) u := by
  have h := (hasDerivAt_sin u).div (hasDerivAt_id' u) hu.ne'
  rw [sinc_of_ne_zero hu.ne',show (cos u - sin u / u) / u =
    (cos u * u - sin u * 1)/u^2 by field_simp]
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hu).mono fun w hw =>
    sinc_of_ne_zero (show 0 < w from hw).ne')

def factor (R : ℝ) (z : E3) := pFactor R (z 0)
def polar (R : ℝ) (z : E3) := normalSphereRadius z / R

theorem at_factor (R : ℝ) (z : E3) :
    HasFDerivAt (factor R) (factor R z • R⁻¹ • proj 0) z := by
  unfold factor pFactor
  simp only [div_eq_mul_inv]
  exact ((at_proj 0 z).mul_const R⁻¹).exp

theorem at_polar (R : ℝ) (hz : 0 < normalSphereRadius z) :
    HasFDerivAt (polar R) (R⁻¹ • rad z) z := by
  unfold polar
  simp only [div_eq_mul_inv]
  exact (at_rad hz).mul_const R⁻¹

def axisD (R : ℝ) (z : E3) : D :=
  factor R z • (cos (polar R z) • proj 0 - sin (polar R z) • rad z)

def planeD (R : ℝ) (z : E3) (i : Fin 3) : D :=
  factor R z • (J R z • proj i + z i •
    ((J R z / R) • proj 0 + ((cos (polar R z) - J R z) / normalSphereRadius z) • rad z))

theorem at_axis (hR : 0 < R) (hz : 0 < normalSphereRadius z) :
    HasFDerivAt (fun x => lift R x 0) (axisD R z) z := by
  have h := (at_factor R z).fun_mul ((at_polar R hz).cos.const_mul R)
  change HasFDerivAt (fun x => factor R x * (R * cos (polar R x))) _ _
  convert! h using 1
  ext v
  simp [axisD,smul_eq_mul]
  field_simp
  ring

theorem at_plane (hR : 0 < R) (hz : 0 < normalSphereRadius z) (i : Fin 3) (hi : i ≠ 0) :
    HasFDerivAt (fun x => lift R x i) (planeD R z i) z := by
  have hu : 0 < polar R z := div_pos hz hR
  have hj := (at_sinc hu).comp_hasFDerivAt z (at_polar R hz)
  have h := (at_factor R z).fun_mul (hj.fun_mul (at_proj i z))
  have he : (fun x => lift R x i) = fun x : E3 => factor R x * (Real.sinc (polar R x) * x i) := by
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · rfl
  rw [he]
  convert! h using 1
  ext v
  simp [planeD, J, polar, Function.comp_apply,smul_eq_mul]
  field_simp
  ring

theorem deriv (hR : 0 < R) (hz : 0 < normalSphereRadius z) :
    DifferentiableAt ℝ (lift R) z := by
  apply (differentiableAt_piLp 2).mpr
  intro i
  by_cases hi : i = 0
  · subst i
    exact (at_axis hR hz).differentiableAt
  exact (at_plane hR hz i hi).differentiableAt

end Ordered.FiniteParts.Flux.Chart
end
