-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderModes

/-! The modal square distance between two rows of the resolvent. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Finset
namespace Ordered.FiniteParts.Flux
open Ordered.Curvature Ordered.Singular

def rowConstant := ((4+4)/(8*π)) * (2*(3+√3))

namespace Harmonics
variable {R : ℝ} (H : Harmonics R)

theorem mode_estimate (hR : 0 < R) (x : Sphere3 R) (p : Cyl R) (j : ℕ) :
    let ω := cylinderFreq R j
    (∫ t, H.value p (0,x) j t) ≤
      2 * intensity R j * (∫ t, (lineGreenKernel ω (t-p.1) - lineGreenKernel ω t)^2) +
      2 * intensity R j * (4 * min 1 ((j:ℝ)*(j+1)*‖(p.2:E3)-(x:E3)‖^2/R^2)) *
        (∫ t, lineGreenKernel ω t ^ 2) := by
  intro ω
  have hω : 0 < ω := cylinderFreq_pos _ _
  have hi := (lineGreenKernel_shift_L2_sq_bound hω p.1).1.const_mul (2*intensity R j)
  have hg := (integrable_and_integral_lineGreenKernel_sq hω).1
  let c := 2 * ∑ i, (H.Y j p.2 i - H.Y j x i)^2
  have he := integral_mono (H.difference p (0,x) j) (hi.add (hg.const_mul c))
    (H.separate x p j)
  simp only [Pi.add_apply] at he
  rw [integral_add hi (hg.const_mul c),integral_const_mul,integral_const_mul] at he
  refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun _ => sq_nonneg _)))
  unfold c
  rw [mul_assoc (2:ℝ) (intensity R j)]
  exact mul_le_mul_of_nonneg_left (H.angular hR p.2 x j) zero_le_two

theorem series (hR : 1 ≤ R) (x : Sphere3 R) (p : Cyl R) :
    Summable (fun j => ∫ t, H.value p (0,x) j t) ∧
    (∑' j, ∫ t, H.value p (0,x) j t) ≤ rowConstant * distance x p := by
  have hp := zero_lt_one.trans_le hR
  have hd := sq_add_norm_sub_sq_le_cylDistSq hp p.1 (p.2:E3) (x:E3)
  rw [show cylDistSq R p.1 (p.2:E3) (x:E3) = (distance x p)^2 by
    rw [distance,cylDist,Real.sq_sqrt (cylDistSq_nonneg ..)]
    unfold cylDistSq
    rw [norm_sub_rev]] at hd
  obtain ⟨hs,he⟩ := continuum_spectral_row_L2_diff_bound
    hR (show 0 ≤ distance x p from cylDist_nonneg ..) (by norm_num : (0:ℝ) ≤ 4)
    hd (fun j => ∫ t, H.value p (0,x) j t)
    (fun _ => integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (H.mode_estimate hp x p)
  exact ⟨hs,he.trans_eq (by unfold rowConstant; ring)⟩

end Harmonics
end Ordered.FiniteParts.Flux
end
