-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond
public import Ordered.Proofs.PhysicalSpinHigh
public import Ordered.Proofs.TruePairLaplacian
public import Ordered.Proofs.SkeletonInputs

/-! Identify the reference Gibbs pair of Section 13 with the endpoint
of the high-mass skeleton family in graph volume coordinates. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {d q : ℝ} {L : I → I → ℝ}

namespace ReferenceGamma

theorem mass_eq (g : Scale.Graph I) (K : I → I → ℝ) (τ : ℝ) :
    TruePair.Reference.mass g K τ =
      Thermal.refBareMass g.w K (1+τ) g.lam (fun _ => 0) := by
  funext i
  simp only [TruePair.Reference.mass,Scale.single,Thermal.refBareMass,add_zero,mul_assoc]

theorem quad_eq (a : TruePair.Reference.Data I d)
    (hk : a.J = PhysicalSpin.bond a.ref.w L) (K : I → I → ℝ) (τ : ℝ) :
    TruePair.Reference.quad a.J a.ref K τ =
      PhysicalSpin.quad a.ref.w
        (Thermal.refBareMass a.ref.w K (1+τ) a.ref.lam (fun _ => 0)) L := by
  funext i
  rw [TruePair.Reference.quad,PhysicalSpin.quad,hk,mass_eq a.ref K τ]

theorem pair_eq (a : TruePair.Reference.Data I d)
    (hk : a.J = PhysicalSpin.bond a.ref.w L)
    (hL : Thermal.GraphLaplacian a.ref.w L) (r : I → ℝ) :
    a.model.refPair (PhysicalSpin.quad a.ref.w r L) =
      Skeleton.pair a.ref.w L r a.ref.lam := by
  have hl : a.l = PhysicalSpin.quart a.ref.w a.ref.lam := funext a.quartic
  change TruePair.Field.e a.J (PhysicalSpin.quad a.ref.w r L) a.l 0 = _
  rw [hk,hl]
  change PhysicalSpin.pair a.ref.w a.ref.lam r L = _
  funext i j
  rw [Skeleton.pair_gas a.ref.w L r a.ref.lam a.volume hL a.coupling]
  exact PhysicalSpin.pair_eq (M := Thermal.Kinetic.gas a.volume hL a.coupling) hL rfl r i j

variable [DecidableEq I] {τ A : ℝ} (B : Concrete I d q)

/-- The endpoint has zero site shift and the full reference coupling. -/
theorem gamma_eq (hk : B.a.J = PhysicalSpin.bond B.a.ref.w L)
    (hp : Thermal.MarkovHeatSemigroup B.a.ref.w L B.heat.H A)
    (_hτ : 1 ≤ τ) (hc : B.path.C τ = Thermal.freeResolvent B.heat.H (1+τ)) :
    TruePair.Reference.gamma B.a B.path τ =
      Skeleton.family B.a.ref.w L (Thermal.freeResolvent B.heat.H (1+τ))
        (1+τ) B.a.ref.lam (fun _ => 0) 1 := by
  have hs (f : I → ℝ) : Skeleton.scale f 1 = f := by
    funext i
    exact one_mul (f i)
  rw [TruePair.Reference.gamma,TruePair.Reference.highMass,hc,quad_eq B.a hk,
    pair_eq B.a hk hp.hL]
  simp only [Skeleton.family,Skeleton.path,hs]

end ReferenceGamma

end Ordered.ScaleEvolution
end
