-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderRegion

/-! The normal chart and its composition with exponential rescaling of time. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

def cap (R : ℝ) := closedBall (0 : E3) (R/2)

def face (hR : 0 < R) := normal hR '' cap R

def J (R : ℝ) (z : E3) := Real.sinc (normalSphereRadius z / R)
def lift (R : ℝ) (z : E3) := pFactor R (z 0) • sphereExpMap R z

theorem r_sq (z : E3) :
    normalSphereRadius z ^ 2 = z 1 ^ 2 + z 2 ^ 2 := sq_sqrt (by positivity)

theorem norm_sq (z : E3) :
    ‖z‖^2 = z 0 ^ 2 + normalSphereRadius z ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three,r_sq,add_assoc]
  simp [Real.norm_eq_abs]

theorem angle (hR : 0 < R) (hz : z ∈ cap R) :
    normalSphereRadius z / R ∈ Icc (0:ℝ) (1/2) :=
  ⟨div_nonneg (normalSphereRadius_nonneg _) hR.le,(div_le_iff₀ hR).mpr
    ((normalSphereRadius_le_norm z).trans ((mem_closedBall_zero_iff.mp hz).trans_eq (by ring)))⟩

theorem jac_pos (hR : 0 < R) (hz : z ∈ cap R) : 0 < J R z := by
  apply sinc_pos
  rw [abs_of_nonneg (angle hR hz).1]
  linarith [(angle hR hz).2,pi_gt_three]

theorem radius_cont : Continuous normalSphereRadius := by
  unfold normalSphereRadius
  fun_prop

theorem jac_cont (R : ℝ) : Continuous (J R) :=
  continuous_sinc.comp (radius_cont.div_const R)

theorem normal_cont (hR : 0 < R) : Continuous (normal hR) := by
  apply Continuous.prodMk (by fun_prop : Continuous fun z : E3 => z 0)
  apply Continuous.subtype_mk
  change Continuous (fun z : E3 => sphereExpMap R z)
  unfold sphereExpMap
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const.mul (Real.continuous_cos.comp (radius_cont.div_const R))
  · exact (jac_cont R).mul (by fun_prop : Continuous fun z : E3 => z 1)
  · exact (jac_cont R).mul (by fun_prop : Continuous fun z : E3 => z 2)

theorem meas_face (hR : 0 < R) : MeasurableSet (face hR) :=
  ((isCompact_closedBall (0:E3) (R/2)).image (normal_cont hR)).measurableSet

theorem normal_inj (hR : 0 < R) : InjOn (normal hR) (cap R) := by
  intro z hz w hw he
  have hh (i : Fin 3) := congrArg (fun q : Cyl R => (q.2 : E3) i) he
  have aux {t : E3} (ht : t ∈ cap R) :
      normalSphereRadius t / R ∈ Icc (0:ℝ) π :=
    ⟨(angle hR ht).1,by linarith [(angle hR ht).2,pi_gt_three]⟩
  have hc : normalSphereRadius z / R = normalSphereRadius w / R :=
    injOn_cos (aux hz) (aux hw) (mul_left_cancel₀ hR.ne' (hh 0))
  have hj : J R z = J R w := congrArg Real.sinc hc
  ext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact mul_left_cancel₀ (jac_pos hR hz).ne'
      ((hh 1).trans (congrArg (· * w 1) hj.symm))
  · exact mul_left_cancel₀ (jac_pos hR hz).ne'
      ((hh 2).trans (congrArg (· * w 2) hj.symm))

theorem lift_inj (hR : 0 < R) : InjOn (lift R) (cap R) := by
  intro z hz w hw he
  apply normal_inj hR hz hw
  apply (cylToNonzero R hR).injective
  apply Subtype.ext
  rw [cylToNonzero_coe, cylToNonzero_coe]
  exact he

end Ordered.FiniteParts.Flux.Chart
end
