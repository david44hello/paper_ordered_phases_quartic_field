-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAdmissible

/-! The derivative of R tested on a converging direction is a sum of four integrable pairs. The singular kernel multiplies a field increment. -/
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
variable (G : ℕ → Grid ν d a b)

open Along
variable [IsProbabilityMeasure γ]
    {P : ℝ → X × X → ℝ}
    {Y X' : ∀ n, Ω → (G n).I → ℝ}

def directionalPair (hs : 1 ≤ s) (n : ℕ) (y w : (G n).I → ℝ) :=
  let g := current G hs n
  TruePair.smear g.w (Site.derivativeRow g y) w

theorem derivative_limit (hp : HeatLimit G P) (hc : Coefficients G) (hs : 1 ≤ s)
    (hY : Admissible G γ s Y) (hW : Random γ ν (extension G X')) :
    Mean γ (fun n z => directionalPair G hs n (Y n z) (X' n z)) := by
  let g := current G hs
  let k := fun n => (G n).mesh.k
  let A := fun n (i j : (G n).I) (z : Ω) => 96*k n i*k n j*X' n z i
  let x := fun n z i => (g n).deriv₁ i (Y n z i)
  let y := fun n z i => (g n).deriv₂ i (Y n z i)
  have hk := Random.spatial (γ := γ) (wick_data G hp hc hs).1
  have hx := deriv_one G hp hc hs hY.random
  have hy := deriv_two G hp hc hs hY.random
  have hA : Random γ (ν.prod ν) (pairField G A) :=
    (((Random.const γ (ν.prod ν) 96).mul hk.left).mul hk.right).mul hW.left
  have hJ := increment_mean G hp hs hY hA
  obtain ⟨h1,h2,h3⟩ := kernels G hp hs
  unfold rawKernel at h3
  simp_rw [Grid.mass_one] at h3
  have hM := pair_mean G
    (K := fun n i j => (G n).mesh.valid.C i j^3-(G n).system.kernel s i j^3)
    (Z := fun n z i j => A n i j z * Y n z i) hp h3 (hA.mul hY.random.left)
  have hP := pair_mean G (K := fun n => (G n).system.kernel s)
    (Z := fun n z i j => y n z i*x n z j*X' n z i) hp h1 ((hy.left.mul hx.right).mul hW.left)
  have hQ := pair_mean G (K := fun n i j => (G n).system.kernel s i j^2)
    (Z := fun n z i j => 12*k n i*Y n z i*y n z j*X' n z i) hp h2
    ((((Random.const γ (ν.prod ν) 12).mul hk.left).mul hY.random.left).mul hy.right |>.mul hW.left)
  refine (((hM.add hJ).sub hP).sub hQ).congr fun n z => ?_
  simp only [directionalPair,Scale.pair,TruePair.smear,Site.derivativeRow,Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw (i) : (current G hs n).w i = (G n).mesh.G.w i := rfl
  have hl (i) : (current G hs n).lam i = (G n).mesh.k i := rfl
  have hC (i j) : (current G hs n).C i j = (G n).mesh.valid.C i j := rfl
  have hK (i j) : (current G hs n).K i j = (G n).system.kernel s i j := rfl
  simp only [Site.edgeGrad,x,y,g,A,k,hw,hl,hC,hK]
  ring

end Grid

end Ordered.ScaleEvolution
end
