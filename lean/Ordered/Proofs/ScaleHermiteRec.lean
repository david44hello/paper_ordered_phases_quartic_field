-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientGaussian

/-! The first four Hermite polynomials and their derivatives along any coordinate of the Gaussian noise. -/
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

def pol (v x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => x * pol v x (n+1) - ((n:ℝ)+1) * v * pol v x n

theorem pol_step (v x : ℝ) (n : ℕ) :
    pol v x (n+1) = x * pol v x n - n * v * pol v x (n-1) := by
  cases n <;> simp [pol]

theorem pol_four (v x : ℝ) (n : Fin 4) :
    hermite v x n = pol v x (n.val+1) := by
  fin_cases n <;> norm_num [hermite,pol] <;> ring

theorem pol_deriv (v x : ℝ) (n : ℕ) :
    HasDerivAt (fun t => pol v t n) ((n:ℝ) * pol v x (n-1)) x := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [pol] using (hasDerivAt_const x (1:ℝ))
  | one => simpa [pol] using (hasDerivAt_id' x)
  | more n h₀ h₁ =>
    have hp := ((hasDerivAt_id' x).mul h₁).sub (h₀.const_mul (((n:ℝ)+1)*v))
    change HasDerivAt (fun y => y * pol v y (n+1) - (n+1:ℝ)*v * pol v y n) _ _
    convert! hp using 1
    rw [Nat.add_sub_assoc (by decide : 1 ≤ 2)]
    push_cast
    rw [pol_step v x n]
    ring

def cov (b c : I → ℝ) := ∑ i, b i * c i
def basis (b : I → ℝ) (n : ℕ) (z : I → ℝ) := pol (cov b b) (read 0 b z) n

theorem recurrence (b : I → ℝ) (n : ℕ) (z : I → ℝ) :
    basis b (n+1) z = read 0 b z * basis b n z - n * cov b b * basis b (n-1) z :=
  pol_step _ _ _

theorem basis_test (b : I → ℝ) (n : ℕ) : Test (basis b n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Test.const _
  | one => exact polynomial 0 b
  | more n h₀ h₁ =>
    exact ((polynomial 0 b).mul h₁).sub ((Test.const _).mul h₀)

theorem basis_deriv (b : I → ℝ) (n : ℕ) (z : I → ℝ) (i : I) :
    D (e i) (basis b n) z = (n:ℝ) * b i * basis b (n-1) z := by
  have hd := (pol_deriv (cov b b) (read 0 b z) n).comp_hasFDerivAt z
    ((polynomial 0 b).diff z).hasFDerivAt
  change fderiv ℝ ((fun t => pol (cov b b) t n) ∘ read 0 b) z (e i) = _
  rw [hd.fderiv]
  change (n:ℝ) * basis b (n-1) z * D (e i) (read 0 b) z = _
  rw [partial_read]
  ring

end Site

end Ordered.ScaleEvolution
end
