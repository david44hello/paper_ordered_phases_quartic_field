-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSiteRandom

/-! Convergence in mean of the regular contractions, including the weighted cubic mass difference. Both endpoints use the same noise sample. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

variable {P : ℝ → X × X → ℝ}

open Along
variable [IsProbabilityMeasure γ] {Y : ∀ n, Ω → (G n).I → ℝ}

def pairOne (hq : 1 ≤ q) (n : ℕ) (x : (G n).I → ℝ) :=
  let g := current G hq n
  Scale.pair g.w (fun i j => g.K i j * (g.deriv₁ i (x i) * g.deriv₁ j (x j) / 2))

def pairTwo (hq : 1 ≤ q) (n : ℕ) (x : (G n).I → ℝ) :=
  let g := current G hq n
  Scale.pair g.w (fun i j => g.K i j ^ 2 * (g.deriv₂ i (x i) * g.deriv₂ j (x j) / 4))

def pairMass (hq : 1 ≤ q) (n : ℕ) (x : (G n).I → ℝ) :=
  let g := current G hq n
  Scale.pair g.w (fun i j => (g.C i j ^ 3 - g.K i j ^ 3) * (48*g.lam i*g.lam j*x i^2))

def pairJump (hq : 1 ≤ q) (n : ℕ) (x : (G n).I → ℝ) :=
  let g := current G hq n
  Scale.pair g.w (fun i j => g.K i j ^ 3 * (48*g.lam i*g.lam j*x i*(x i-x j)))

theorem pair_one (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hY : Random γ ν (extension G Y)) :
    Mean γ (fun n z => pairOne G hq n (Y n z)) := by
  have h := deriv_one G hp hc hq hY
  exact pair_mean G (K := fun n => (G n).system.kernel q)
    (Z := fun n z i j =>
      (current G hq n).deriv₁ i (Y n z i) * (current G hq n).deriv₁ j (Y n z j) / 2)
    hp (kernels G hp hq).1 ((h.left.mul h.right).div 2)

theorem pair_two (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hY : Random γ ν (extension G Y)) :
    Mean γ (fun n z => pairTwo G hq n (Y n z)) := by
  have h := deriv_two G hp hc hq hY
  exact pair_mean G (K := fun n i j => (G n).system.kernel q i j ^ 2)
    (Z := fun n z i j =>
      (current G hq n).deriv₂ i (Y n z i) * (current G hq n).deriv₂ j (Y n z j) / 4)
    hp (kernels G hp hq).2.1 ((h.left.mul h.right).div 4)

theorem pair_mass (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hY : Random γ ν (extension G Y)) :
    Mean γ (fun n z => pairMass G hq n (Y n z)) := by
  have hk := Random.spatial (γ := γ) (wick_data G hp hc hq).1
  have hu := (((Random.const γ (ν.prod ν) 48).mul hk.left).mul hk.right).mul (hY.left.pow 2)
  have hv := (kernels G hp hq).2.2
  unfold rawKernel at hv
  simp_rw [Grid.mass_one] at hv
  exact pair_mean G (K := fun n i j => (G n).mesh.valid.C i j^3-(G n).system.kernel q i j^3)
    (Z := fun n z i j => 48*(G n).mesh.k i*(G n).mesh.k j*(Y n z i)^2) hp hv hu

end Grid

end Ordered.ScaleEvolution
end
