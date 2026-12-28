-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderHarmonics
public import Ordered.Proofs.CylinderFlux
public import Ordered.Proofs.Singular.FourthRowContinuum

/-! Time and spherical parts of a resolvent row in the Fourier
decomposition with real orthonormal spherical harmonics. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Finset
namespace Ordered.FiniteParts.Flux
open Ordered.Curvature Ordered.Singular

namespace Harmonics
variable {R : ℝ} (H : Harmonics R)

def wave (p : Cyl R) (j : ℕ) (t : ℝ) (i : Fin (2*j+1)) :=
  lineGreenKernel (cylinderFreq R j) (t-p.1) * H.Y j p.2 i

def value (p q : Cyl R) (j : ℕ) (t : ℝ) :=
  ∑ i, (H.wave p j t i - H.wave q j t i)^2

theorem energy (p : Cyl R) (j : ℕ) (t : ℝ) :
    ∑ i, H.wave p j t i ^ 2 =
      lineGreenKernel (cylinderFreq R j) (t-p.1)^2 * intensity R j := by
  simp only [wave,mul_pow,← mul_sum,H.norm]

theorem single (p : Cyl R) (j : ℕ) :
    Integrable (fun t => ∑ i, H.wave p j t i ^ 2) volume ∧
    (∫ t, ∑ i, H.wave p j t i ^ 2) = 1 / (16 * π * R ^ 2) *
      ((2 * (j:ℝ) + 1) / (1 + (j:ℝ) * (j+1) / R^2) ^ ((3:ℝ)/2)) := by
  simp_rw [H.energy]
  have h := integrable_and_integral_lineGreenKernel_sq (cylinderFreq_pos R j)
  refine ⟨(h.1.comp_sub_right p.1).mul_const _,?_⟩
  rw [integral_mul_const,integral_sub_right_eq_self
    (fun t => lineGreenKernel (cylinderFreq R j) t ^ 2) p.1,h.2]
  have he : (cylinderFreq R j)^3 = (cylinderFreqSq R j)^((3:ℝ)/2) := by
    rw [cylinderFreq,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast
      (zero_le_one.trans (one_le_cylinderFreqSq R j))]
    norm_num
  rw [he]
  unfold intensity cylinderFreqSq
  ring

theorem difference (p q : Cyl R) (j : ℕ) :
    Integrable (H.value p q j) volume := by
  have hv : Measurable (H.value p q j) := by
    unfold value wave lineGreenKernel
    fun_prop
  refine (((H.single p j).1.add (H.single q j).1).const_mul 2).mono'
    hv.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (show 0 ≤ H.value p q j t from sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [value,Pi.add_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (H.wave p j t i + H.wave q j t i)]

theorem separate (x : Sphere3 R) (p : Cyl R) (j : ℕ) (t : ℝ) :
    let G := lineGreenKernel (cylinderFreq R j)
    H.value p (0,x) j t ≤
      2 * intensity R j * (G (t-p.1)-G t)^2 +
      2 * (∑ i, (H.Y j p.2 i - H.Y j x i)^2) * (G t)^2 := by
  intro G
  rw [← H.norm j p.2]
  simp only [value,wave,sub_zero,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let a := H.Y j p.2 i
  let b := H.Y j x i
  change (G (t-p.1)*a - G t*b)^2 ≤ _
  linear_combination sq_nonneg ((G (t-p.1)-G t)*a - G t*(a-b))

end Harmonics
end Ordered.FiniteParts.Flux
end
