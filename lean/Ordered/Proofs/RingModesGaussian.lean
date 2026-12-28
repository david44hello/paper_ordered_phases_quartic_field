-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesAction

/-!
# Exact Gaussian projection laws under the normalized finite action
Complete the square
after the real change of basis. Translation is in physical coordinates.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Modes

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {w : I → ℝ} {L : I → I → ℝ} {d : K → ℝ} (A : Modes w L d)

include A in
theorem norm_pos : 0 < normalizer w L := by
  rw [normalizer, A.free_integral]
  exact mul_pos (volumeScale_pos A.hw)
    (prod_pos fun i _ => inv_pos.mpr (sqrt_pos.mpr (A.hd i)))

def test (a : K → ℝ) (x : I → ℝ) := ∑ k, a k * A.coeff x k

theorem test_cont (a : K → ℝ) : Continuous (A.test a) := by
  have hc : Continuous A.coeff := A.coeff.toContinuousLinearEquiv.continuous
  unfold test
  fun_prop

theorem shifted (a : K → ℝ) (t : ℝ) (x : I → ℝ) :
    freeDensity w L x * exp (t * A.test a x) =
    freeDensity w L (x - A.coeff.symm (fun k => t * a k / d k)) *
      exp ((∑ k, a k ^ 2 / d k) * t ^ 2 / 2) := by
  rw [A.diagonal, A.diagonal, map_sub, LinearEquiv.apply_symm_apply,
    gauss, gauss, ← exp_add, ← exp_add]
  congr 1
  simp only [test, ← sum_neg_distrib, sum_div, sum_mul, mul_sum, ← sum_add_distrib,
    Pi.sub_apply]
  apply sum_congr rfl
  intro k _
  have hk := A.hd k
  field_simp
  ring

theorem test_mgf (a : K → ℝ) (t : ℝ) :
    mgf (A.test a) (freeLaw w L) t = exp ((∑ k, a k ^ 2 / d k) * t ^ 2 / 2) := by
  apply mul_left_cancel₀ A.norm_pos.ne'
  rw [mgf, normalized_integral A.norm_pos]
  simp_rw [A.shifted a t]
  rw [integral_mul_const, integral_sub_right_eq_self]
  rfl

theorem test_law (a : K → ℝ) :
    ∃ q : ℝ≥0, (q : ℝ) = ∑ k, a k ^ 2 / d k ∧
      HasLaw (A.test a) (gaussianReal 0 q) (freeLaw w L) := by
  let q : ℝ≥0 := ⟨∑ k, a k ^ 2 / d k, sum_nonneg fun k _ =>
    div_nonneg (sq_nonneg _) (A.hd k).le⟩
  let _ := probability A.norm_pos
  have he : mgf id (gaussianReal 0 q) = mgf (A.test a) (freeLaw w L) := by
    funext t
    rw [mgf_id_gaussianReal, A.test_mgf]
    simp only [zero_mul, zero_add]
    rfl
  have ht : integrableExpSet id (gaussianReal 0 q) = Set.univ := by
    exact Set.eq_univ_of_forall fun t => integrable_exp_mul_gaussianReal t
  have hc := eqOn_complexMGF_of_mgf he
  rw [ht, interior_univ] at hc
  have hd : complexMGF id (gaussianReal 0 q) = complexMGF (A.test a) (freeLaw w L) :=
    funext fun z => hc (show z ∈ {z : ℂ | z.re ∈ Set.univ} from Set.mem_univ _)
  have hm := (A.test_cont a).aemeasurable (μ := freeLaw w L)
  exact ⟨q,rfl,hm,by simpa using (Measure.ext_of_complexMGF_eq aemeasurable_id hm hd).symm⟩

/-- A family of tests specified by its real mode coefficients. -/
theorem linear_forms {J : Type} [Fintype J] (a : J → K → ℝ) (u : J → ℝ) :
    ∃ q : ℝ≥0, (q : ℝ) =
      ∑ i, ∑ j, u i * u j * (∑ k, a i k * a j k / d k) ∧
      HasLaw (fun z => ∑ i, u i * A.test (a i) z) (gaussianReal 0 q) (freeLaw w L) := by
  obtain ⟨q,hq,h⟩ := A.test_law (fun k => ∑ i, u i * a i k)
  refine ⟨q,?_,?_⟩
  · rw [hq]
    simp only [sq, mul_sum, sum_mul, sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  · have hf : (fun z => ∑ i, u i * A.test (a i) z) =
        A.test (fun k => ∑ i, u i * a i k) := by
      funext x
      simp only [test, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hf]; exact h

theorem coordinates {J : Type} [Fintype J] (y : J → I) (u : J → ℝ) :
    ∃ q : ℝ≥0, (q : ℝ) =
      ∑ i, ∑ j, u i * u j * (∑ k, A.v k (y i) * A.v k (y j) / d k) ∧
      HasLaw (fun z => ∑ i, u i * z (y i)) (gaussianReal 0 q) (freeLaw w L) := by
  have he (i : J) (x : I → ℝ) : A.test (fun k => A.v k (y i)) x = x (y i) := by
    rw [test,← A.reconstruct x (y i)]
    exact sum_congr rfl fun _ _ => mul_comm ..
  simpa only [he] using A.linear_forms (fun i k => A.v k (y i)) u

end Modes

end Ordered.RingModes
