-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermiteRule

/-! Integration by parts lowers the first Hermite order and one of the other two orders. This calculates the three-vertex Wick contractions. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

def tri (μ : Measure (I → ℝ)) (a b c : I → ℝ) (l n m : ℕ) :=
  ∫ z, basis a l z * basis b n z * basis c m z ∂μ

omit [IsProbabilityMeasure μ] in
lemma tri_zero (a b c : I → ℝ) (n m : ℕ) : tri μ a b c 0 n m = pairing μ b c n m := by
  simp [tri,pairing,basis,pol]

lemma tri_step (h : Standard μ) (a b c : I → ℝ) (l n m : ℕ) :
    tri μ a b c (l+1) n m =
      (n:ℝ) * cov a b * tri μ a b c l (n-1) m +
      (m:ℝ) * cov a c * tri μ a b c l n (m-1) := by
  have hi (i j k) := h.moment _ (((basis_test a i).mul (basis_test b j)).mul (basis_test c k))
  let F := fun z => basis a l z * basis b n z * basis c m z
  have hf : Test F := ((basis_test a l).mul (basis_test b n)).mul (basis_test c m)
  have hd (i) : (∫ z, D (e i) F z ∂μ) =
      (n:ℝ)*b i * tri μ a b c l (n-1) m + (m:ℝ)*c i * tri μ a b c l n (m-1) +
      (l:ℝ)*a i * tri μ a b c (l-1) n m := by
    have he (z) : D (e i) F z =
        (n:ℝ)*b i * (basis a l z * basis b (n-1) z * basis c m z) +
        (m:ℝ)*c i * (basis a l z * basis b n z * basis c (m-1) z) +
        (l:ℝ)*a i * (basis a (l-1) z * basis b n z * basis c m z) := by
      unfold F
      simp only [Test.D_mul ((basis_test a l).mul (basis_test b n)) (basis_test c m),
        Test.D_mul (basis_test a l) (basis_test b n),basis_deriv]
      ring
    simp_rw [he]
    erw [integral_add (((hi l (n-1) m).const_mul _).add ((hi l n (m-1)).const_mul _))
      ((hi (l-1) n m).const_mul _),integral_add ((hi l (n-1) m).const_mul _)
        ((hi l n (m-1)).const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
    rfl
  have he (z) : basis a (l+1) z * basis b n z * basis c m z =
      read 0 a z * F z - l * cov a a * (basis a (l-1) z * basis b n z * basis c m z) := by
    rw [recurrence]
    unfold F
    ring
  rw [tri]
  simp_rw [he]
  rw [integral_sub (h.moment _ ((polynomial 0 a).mul hf)) ((hi (l-1) n m).const_mul _),
    integral_const_mul,step h 0 a F hf,zero_mul,zero_add]
  simp_rw [hd]
  simp only [cov,tri,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Site

end Ordered.ScaleEvolution
end
