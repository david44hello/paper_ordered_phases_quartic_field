-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicFlow
public import Ordered.Proofs.ScaleSiteRandom

/-! At fixed time the integrated finite-graph expression equals its representation on the common cells. This also identifies the signed integral of the time density. -/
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

variable {P : ℝ → X × X → ℝ}

variable [IsProbabilityMeasure γ]
variable (W : ∀ n, (G n).I → (G n).I → Ω → ℝ)

def pairField (n : ℕ) (p : Ω × X × X) :=
  W n ((G n).cells.site p.2.1) ((G n).cells.site p.2.2) p.1

def derivativeKernel (hq : 1 ≤ q) (n : ℕ) (t : ℝ) (i j : (G n).I) :=
  let B := (G n).mesh.concrete hq
  ResolventTail.density B.path B.heat q i j t

def tested (hq : 1 ≤ q) (n : ℕ) (z : Ω × ℝ) :=
  Scale.pair (G n).mesh.G.w (fun i j => derivativeKernel G hq n z.2 i j * W n i j z.1)

def integratedTest (hq : 1 ≤ q) (n : ℕ) (z : Ω) :=
  ∫ t in Ioc 0 q⁻¹, tested G W hq n (z,t)

theorem tested_eq (hq : 1 ≤ q) (n : ℕ) (z : Ω) (t : ℝ) :
    tested G W hq n (z,t) =
      ∫ p, kernelRate G n hq t p * pairField G W n (z,p) ∂ν.prod ν := by
  let f := fun i j => derivativeKernel G hq n t i j * W n i j z
  refine (integrate_pair G n f).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  let i := (G n).cells.site p.1
  let j := (G n).cells.site p.2
  let v := heatTail G n hq t i j
  let e := exp (-(1+q)*t)
  let p₀ := (G n).mesh.G.kernel t i j
  change densityPair G n p * (3*v^2*(e*p₀)*W n i j z) =
    3*v^2*(e*(densityPair G n p*p₀))*W n i j z
  ring

theorem tested_meas (hq : 1 ≤ q) (n : ℕ) (hm : Measurable (pairField G W n)) :
    Measurable (tested G W hq n) := by
  have hv : Measurable (fun z : (Ω × ℝ) × X × X =>
      kernelRate G n hq z.1.2 z.2 * pairField G W n (z.1.1,z.2)) :=
    ((kernelRate_meas G n hq).comp
      (show Measurable (fun z : (Ω × ℝ) × X × X => (z.2,z.1.2)) by fun_prop)).mul
        (hm.comp (show Measurable (fun z : (Ω × ℝ) × X × X => (z.1.1,z.2)) by fun_prop))
  have he : tested G W hq n = fun z =>
      ∫ p, kernelRate G n hq z.2 p * pairField G W n (z.1,p) ∂ν.prod ν :=
    funext fun z => tested_eq G W hq n z.1 z.2
  rw [he]
  exact hv.stronglyMeasurable.integral_prod_right'.measurable

theorem integrated_eq (hq : 1 ≤ q) (n : ℕ) (z : Ω) :
    integratedTest G W hq n z =
      Scale.pair (G n).mesh.G.w (fun i j =>
        ((G n).system.kernel q i j ^ 3 - heatTail G n hq q⁻¹ i j ^ 3) * W n i j z) := by
  let D := (G n).mesh.concrete hq
  let w := (G n).mesh.G.w
  have he := ((G n).mesh.actual hq).equation
  have hi (i j : (G n).I) := ResolventTail.integral_drop D.path he hq i j
  have hj (i j : (G n).I) := ((hi i j).1.mul_const (W n i j z)).const_mul (w i*w j)
  dsimp only [w,D] at hj
  simp only [integratedTest,tested,Scale.pair,derivativeKernel]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hj i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hj i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_mul_const]
  exact congrArg (fun x => w i*w j*(x*W n i j z)) (hi i j).2

end Grid

end Ordered.ScaleEvolution
end
