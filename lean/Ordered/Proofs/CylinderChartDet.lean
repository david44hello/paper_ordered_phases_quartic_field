-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChartDerivative

/-! The determinant is the cube of the conformal factor times the spherical Jacobian. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

def frame (p c s l a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p*c, -p*s*a, -p*s*b;
     p*s*a, p*(l + (c-l)*a^2), p*((c-l)*a*b);
     p*s*b, p*((c-l)*b*a), p*(l + (c-l)*b^2)]

theorem determinant (p c s l a b : ℝ) (h : a^2 + b^2 = 1) (ht : s^2 + c^2 = 1) :
    (frame p c s l a b).det = p^3 * l := by
  calc
    _ = p^3 * l * (c*l + (c*(c-l) + s^2)*(a^2 + b^2)) := by
      simp [Matrix.det_fin_three,frame]
      ring
    _ = _ := by rw [h,show c*l + (c*(c-l) + s^2)*1 = 1 by linarith]; ring

theorem xdir (hR : 0 < R) (hz : 0 < normalSphereRadius z) (v : E3) :
    fderiv ℝ (lift R) z v 0 = axisD R z v := by
  have hp := (at_proj 0 (lift R z)).comp z (deriv hR hz).hasFDerivAt
  exact DFunLike.congr_fun (hp.unique (at_axis hR hz)) v

theorem ydir (hR : 0 < R) (hz : 0 < normalSphereRadius z) (i : Fin 3) (hi : i ≠ 0) (v : E3) :
    fderiv ℝ (lift R) z v i = planeD R z i v := by
  have hp := (at_proj i (lift R z)).comp z (deriv hR hz).hasFDerivAt
  exact DFunLike.congr_fun (hp.unique (at_plane hR hz i hi)) v

theorem mat (hR : 0 < R) (hz : 0 < normalSphereRadius z) :
    let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    LinearMap.toMatrix B B (fderiv ℝ (lift R) z).toLinearMap =
      frame (factor R z) (cos (polar R z)) (sin (polar R z)) (J R z)
        (z 1 / normalSphereRadius z) (z 2 / normalSphereRadius z) := by
  intro B
  have hs : J R z/R = sin (polar R z)/normalSphereRadius z := by
    have ht : 0 < normalSphereRadius z/R := div_pos hz hR
    unfold J polar
    rw [sinc_of_ne_zero ht.ne']
    field_simp
  ext i j
  rw [LinearMap.toMatrix_apply]
  dsimp only [B,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,ContinuousLinearMap.coe_coe]
  fin_cases i <;> fin_cases j <;>
    simp [frame,xdir hR hz,ydir hR hz 1 (by decide),ydir hR hz 2 (by decide),
      axisD,planeD,rad,proj,smul_eq_mul,hs,EuclideanSpace.single] <;> ring <;> simp

theorem lift_det (hR : 0 < R) (hz : 0 < normalSphereRadius z) :
    (fderiv ℝ (lift R) z).det = factor R z ^ 3 * J R z := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (fderiv ℝ (lift R) z).toLinearMap = _
  rw [← LinearMap.det_toMatrix B,mat hR hz]
  apply determinant _ _ _ _ _ _ _ (sin_sq_add_cos_sq _)
  rw [div_pow,div_pow,← add_div,← r_sq,div_self (by positivity)]

end Ordered.FiniteParts.Flux.Chart
end
