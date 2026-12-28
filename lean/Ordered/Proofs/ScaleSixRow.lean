-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSixPoint
public import Ordered.Proofs.ScaleHessian

/-! All line restrictions have degree at most five, even at a self-edge. The resulting formula gives the Hessian applied to a direction. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace SixPoint
variable (g : Scale.Graph I) (i j : I)

theorem first (x u : ℝ) : Cubic (fun t => g.deriv₁ i (x+t*u)) := by
  refine ⟨g.deriv₁ i x,g.deriv₂ i x*u,12*g.lam i*x*u^2,4*g.lam i*u^3,fun t => ?_⟩
  unfold Scale.Graph.deriv₁ Scale.Graph.deriv₂
  ring

theorem second (x u : ℝ) : Quad (fun t => g.deriv₂ i (x+t*u)) := by
  refine ⟨g.deriv₂ i x,24*g.lam i*x*u,12*g.lam i*u^2,fun t => ?_⟩
  unfold Scale.Graph.deriv₂
  ring

theorem edge (x y u v : ℝ) :
    Exact (fun t => Site.edgeGrad g i j (x+t*u) (y+t*v)) := by
  have h : Exact (fun t => (g.C i j ^ 3 - g.K i j ^ 3) * (x+t*u) +
      g.K i j ^ 3 * ((x+t*u)-(y+t*v))) := by
    have he : (fun t => (g.C i j ^ 3 - g.K i j ^ 3) * (x+t*u) +
      g.K i j ^ 3 * ((x+t*u)-(y+t*v))) =
        (fun t => (g.C i j ^ 3*x-g.K i j ^ 3*y) + (g.C i j ^ 3*u-g.K i j ^ 3*v)*t) :=
      funext fun _ => by ring
    rw [he]
    exact linear
  exact ((h.scale _).sub ((second g i x u).mul ((first g j y v).scale _))).sub
    (((affine x u).scale _).mul ((second g j y v).cubic.scale _))

theorem row (x w : I → ℝ) : Exact (fun t : ℝ => Site.derivativeRow g (x+t • w) i) :=
  Exact.sum (F := fun j t => g.w j * Site.edgeGrad g i j (x i+t*w i) (x j+t*w j))
    fun j => (edge g i j (x i) (x j) (w i) (w j)).scale _

end SixPoint

namespace Site
variable (B : Concrete I d q) {s : ℝ}

abbrev P := (Action.sites B.a.ref).P B.M (white I)
abbrev R := (Action.sites B.a.ref).R B.M (white I)
abbrev S := (Action.sites B.a.ref).S B.M (white I)
abbrev rField (s : ℝ) := derivativeRow (current B s)

theorem interpolated (hs : 1 ≤ s) (x w : I → ℝ) (t : ℝ) (i : I) :
    60*t*B.M.second (R B) s x w i =
      SixPoint.stencil (fun a : ℝ => rField B s (x + a • w) i) t := by
  have h : Test (R B) := (Action.sites B.a.ref).testR B.M (white_standard I)
  have hd := hasDerivAt_pi.mp (B.M.along h s x w) i
  have he : B.M.siteGrad (R B) s = rField B s :=
    funext fun z => gradient_row B.a.ref B.M (zero_le_one.trans hs) z B.a.volume B.ortho
  rw [he] at hd
  obtain ⟨v,hv,ht⟩ := SixPoint.row (current B s) i x w
  rw [hd.unique hv]
  exact ht t

end Site

end Ordered.ScaleEvolution
end
