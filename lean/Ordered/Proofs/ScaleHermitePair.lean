-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermiteRec

/-! Orthogonality for a pair of correlated linear readings from the Gaussian integration-by-parts rule. -/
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

def pairing (μ : Measure (I → ℝ)) (b c : I → ℝ) (n m : ℕ) :=
  ∫ z, basis b n z * basis c m z ∂μ

theorem pair_step (h : Standard μ) (b c : I → ℝ) (n m : ℕ) :
    pairing μ b c (n+1) m = (m:ℝ) * cov b c * pairing μ b c n (m-1) := by
  have hi (n m) := h.moment _ ((basis_test b n).mul (basis_test c m))
  let F := fun z => basis b n z * basis c m z
  have hf : Test F := (basis_test b n).mul (basis_test c m)
  have hd (i) :
      (∫ z, D (e i) F z ∂μ) =
        (m:ℝ)*c i * pairing μ b c n (m-1) + (n:ℝ)*b i * pairing μ b c (n-1) m := by
    have he (z) : D (e i) F z = (m:ℝ)*c i * (basis b n z * basis c (m-1) z) +
        (n:ℝ)*b i * (basis b (n-1) z * basis c m z) := by
      unfold F
      simp only [Test.D_mul (basis_test b n) (basis_test c m),basis_deriv]
      ring
    simp_rw [he]
    rw [integral_add ((hi n (m-1)).const_mul _) ((hi (n-1) m).const_mul _),
      integral_const_mul,integral_const_mul]
    rfl
  have he (z) : basis b (n+1) z * basis c m z =
      read 0 b z * F z - n * cov b b * (basis b (n-1) z * basis c m z) := by
    rw [recurrence]
    unfold F
    ring
  rw [pairing]
  simp_rw [he]
  rw [integral_sub (h.moment _ ((polynomial 0 b).mul hf)) ((hi (n-1) m).const_mul _),
    integral_const_mul,step h 0 b F hf,zero_mul,zero_add]
  simp_rw [hd]
  simp only [cov,pairing]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem zero_right (h : Standard μ) (b c : I → ℝ) (n : ℕ) :
    pairing μ b c (n+1) 0 = 0 := by rw [pair_step h];simp

theorem pair_value (h : Standard μ) (b c : I → ℝ) (n m : ℕ) :
    pairing μ b c n m = if n=m then (n.factorial:ℝ) * (cov b c)^n else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [pairing,basis,pol]
    | succ m =>
      rw [show pairing μ b c 0 (m+1) = pairing μ c b (m+1) 0 by
        unfold pairing; exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)]
      simp [zero_right h]
  | succ n ih =>
    cases m with
    | zero => simp [zero_right h]
    | succ m =>
      rw [pair_step h, Nat.add_sub_cancel,ih]
      by_cases he : n=m
      · subst m
        simp [Nat.factorial_succ,pow_succ]
        ring
      simp [he]

end Site

end Ordered.ScaleEvolution
end
