-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinDirect

/-! The numerical conclusions of Thermal.Varying.Spin on a physical
model. The comparison uses the positive-field row estimate directly.
In particular the diagonal and pressure estimates have no arbitrary
signed-source hypothesis. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open Ordered.Thermal Ordered.Thermal.Varying Ordered.FiniteParts MeasureTheory Set

variable {I : Type} [Fintype I] [DecidableEq I] {A K k₀ c D F : ℝ}
    {p : ℝ → I → I → ℝ} {L : I → I → ℝ} {M : QuarticGibbsModel I}
    {r r₁ r₂ : I → ℝ}

/-- Standard high-mass family, with the identification at coupling
one and the Laplacian kinetic energy of the fixed Gibbs gas. -/
structure VaryingFamily (M : QuarticGibbsModel I) (L : I → I → ℝ) (p : ℝ → I → I → ℝ)
    (A K k₀ c D F : ℝ) where
  heat : MarkovHeatSemigroup M.ω L p A
  positive : 0 < k₀
  lower : ∀ i, k₀ ≤ M.k i
  upper : ∀ i, M.k i ≤ K
  coeff : 0 ≤ c
  center : ∀ i, |freeResolvent p 1 i i - M.γ i| ≤ F
  Γ : ℝ → I → I → ℝ
  init : ∀ i j, Γ 0 i j = freeResolvent p (mass A K c D) i j
  cont : ∀ i j, ContinuousOn (fun t => Γ t i j) (Icc 0 1)
  skeleton : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation M.ω L
    (refBareMass M.ω (freeResolvent p (mass A K c D)) (mass A K c D)
      (fun z => t * M.k z) (fun _ => 0)) (fun z => t * M.k z) c (Γ t)
  kinetic : M.E_kin = Kinetic.energy M.ω L
  endpoint : Γ 1 = pair M.ω M.k (bare M.ω M.k p (mass A K c D)) L

namespace VaryingFamily
variable (S : VaryingFamily M L p A K k₀ c D F)

/-- The same family yields the literal record when a Gaussian
posterior comparison is wanted. -/
def spin (d : DSS M.ω M.k (bare M.ω M.k p (mass A K c D)) L) :
    Spin M L p A K k₀ c D F :=
  DSS.varying S.heat S.kinetic S.positive S.lower S.upper S.coeff S.center
    S.Γ S.init S.cont S.skeleton S.endpoint d

def pairCost (A K k₀ c D : ℝ) :=
  let v := mass A K c D
  lowMassDiagConst k₀ ((28*A+4)*(Real.sqrt v)⁻¹) (span A K c D) +
    1 + A * (1+4*Real.sqrt v)

include S in
theorem close (h : ∀ i, |r i - bare M.ω M.k p 1 i| ≤ D) (x y : I) :
    |pair M.ω M.k r L x y - freeResolvent p 1 x y| ≤ pairCost A K k₀ c D := by
  have hk (i) := (M.hk_pos i).le
  have hK := (hk x).trans (S.upper x)
  have hD := (abs_nonneg _).trans (h x)
  have hv := choose (c := c) S.heat.hA₀.le hK hD
  have hs := location (c := c) S.heat hk S.upper h
  exact (Flow.pair_reference S.heat S.positive S.lower S.upper S.coeff hv.2.1
    S.init S.cont S.skeleton hs S.endpoint x y).2

include S in
/-- Entrywise comparison for the actual target Gibbs density at mass r. -/
theorem full (h : ∀ i, |r i - bare M.ω M.k p 1 i| ≤ D) (x y : I) :
    |(∫ z, z x * z y * M.weight r z) / M.partitionZ r - freeResolvent p 1 x y| ≤
      pairCost A K k₀ c D := by
  rw [← pair_eq S.heat.hL S.kinetic]
  exact S.close h x y

include S in
theorem diagonal (h : ∀ i, |r i - bare M.ω M.k p 1 i| ≤ D) (x : I) :
    |M.secondMoment r x - M.γ x| ≤ diagCost A K k₀ c D F := by
  rw [← secondMoment_eq S.heat.hL S.kinetic]
  exact (abs_sub_le _ (freeResolvent p 1 x x) _).trans (add_le_add (S.close h x x) (S.center x))

include S in
theorem segment (h₁ : ∀ i, |r₁ i - bare M.ω M.k p 1 i| ≤ D)
    (h₂ : ∀ i, |r₂ i - bare M.ω M.k p 1 i| ≤ D)
    (s : ℝ) (hs : s ∈ Icc 0 1) (x : I) :
    |M.secondMoment (fun i => (1-s)*r₁ i + s*r₂ i) x - M.γ x| ≤ diagCost A K k₀ c D F := by
  apply S.diagonal _ x
  intro i
  let b := bare M.ω M.k p 1 i
  rw [show (1-s)*r₁ i + s*r₂ i - bare M.ω M.k p 1 i = (1-s)*(r₁ i-b) + s*(r₂ i-b) by
    unfold b; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h₁ i) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (h₂ i) hs.1)).trans_eq (by ring)

include S in
/-- Centering must use the same variance as the diagonal comparison. -/
theorem pressure (h₁ : ∀ i, |r₁ i - bare M.ω M.k p 1 i| ≤ D)
    (h₂ : ∀ i, |r₂ i - bare M.ω M.k p 1 i| ≤ D) :
    |M.centeredPressure r₂ - M.centeredPressure r₁| ≤
      (max 0 (diagCost A K k₀ c D F) / 2) * ∑ x, M.ω x * |r₂ x - r₁ x| :=
  M.abs_centeredPressure_sub_le _ _ (le_max_left _ _) fun s hs x =>
    (S.segment h₁ h₂ s hs x).trans (le_max_right _ _)

end VaryingFamily
end Ordered.PhysicalSpin
end
