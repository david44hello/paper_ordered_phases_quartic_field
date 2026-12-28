-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermiteSecond

/-! Differentiation of the ordered pair term. The reversed derivative supplies the second endpoint, including the diagonal pair. -/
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
variable (g : Scale.Graph I) (i j : I)

def firstEdge (x y : ℝ) :=
  48*g.lam i*g.lam j*(2*g.C i j^3*x-g.K i j^3*y) -
    (g.K i j*g.deriv₂ i x*g.deriv₁ j y +
      g.K i j^2/2*(24*g.lam i*x)*g.deriv₂ j y)/2

def secondEdge (x y : ℝ) :=
  -48*g.lam i*g.lam j*g.K i j^3*x -
    (g.K i j*g.deriv₁ i x*g.deriv₂ j y +
      g.K i j^2/2*g.deriv₂ i x*(24*g.lam j*y))/2

def edgeGrad (x y : ℝ) :=
  96*g.lam i*g.lam j*((g.C i j^3 - g.K i j^3)*x + g.K i j^3*(x-y)) -
    g.deriv₂ i x * (g.K i j * g.deriv₁ j y) -
    12*g.lam i*x*(g.K i j^2*g.deriv₂ j y)

theorem combine (x y : ℝ) :
    firstEdge g i j x y + secondEdge g j i y x = edgeGrad g i j x y := by
  unfold firstEdge secondEdge edgeGrad
  rw [g.symK i j]
  ring

theorem third_deriv (x : ℝ) :
    HasDerivAt (g.deriv₂ i) (24*g.lam i*x) x := by
  unfold Scale.Graph.deriv₂
  convert! ((((hasDerivAt_id' x).pow 2).sub_const (g.D i)).const_mul
    (12*g.lam i)).add_const (2*g.b i) using 1
  ring

theorem local_derivative {a b : ℝ → ℝ} {u v t : ℝ} (ha : HasDerivAt a u t)
    (hb : HasDerivAt b v t) :
    HasDerivAt (fun y => g.localR i j (a y) (b y))
      (firstEdge g i j (a t) (b t) * u + secondEdge g i j (a t) (b t) * v) t := by
  have d1 := (((ha.pow 2).sub_const (g.D i)).const_mul (g.C i j^3)).sub
    ((ha.const_mul (g.K i j^3)).mul hb)
  have d2 := (((g.deriv₁_deriv i _).comp t ha).const_mul (g.K i j)).mul
    ((g.deriv₁_deriv j _).comp t hb)
  have d3 := (((third_deriv g i _).comp t ha).const_mul (g.K i j^2/2)).mul
    ((third_deriv g j _).comp t hb)
  have h := (((d1.const_mul (48*g.lam i*g.lam j)).sub ((d2.add d3).div_const 2)).sub_const
    (12*g.lam i*g.lam j*g.K i j^4))
  convert! h using 1
  simp only [firstEdge,secondEdge,Function.comp_apply]
  ring

end Site

end Ordered.ScaleEvolution
end
