-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalMass
public import Ordered.Proofs.FinitePartsPressure
public import Ordered.Proofs.ThermalField

/-! Section 11, the diagonal comparison (M) on general finite graphs.
Only the central mass and variance at unit mass enter the tolerances.
The site coupling may vary in both space and time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal.Varying
open Ordered.FiniteParts

variable {I : Type} [Fintype I] [DecidableEq I] {A K k₀ c D F : ℝ}
    {p : ℝ → I → I → ℝ} {L : I → I → ℝ} {M : QuarticGibbsModel I}
    {r r₁ r₂ : I → ℝ}

def diagCost (A K k₀ c D F : ℝ) :=
  let v := mass A K c D
  lowMassDiagConst k₀ ((28*A+4)*(Real.sqrt v)⁻¹) (span A K c D) +
    1 + A * (1+4*Real.sqrt v) + F

/-- One set of reference and comparison data for an entire family
of masses. The positive-field argument applies to each law with a
pointwise mass between the two indicated limits. -/
structure Spin (M : QuarticGibbsModel I) (L : I → I → ℝ) (p : ℝ → I → I → ℝ)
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
  field : ∀ u : I → ℝ, (∀ i, bare M.ω M.k p (mass A K c D) i - u i ∈
      Icc 0 (span A K c D)) →
    PositiveField M.ω M.k (bare M.ω M.k p (mass A K c D)) L (Γ 1)
      (fun x _ => M.secondMoment u x) k₀ K (span A K c D)

namespace Spin
variable (S : Spin M L p A K k₀ c D F)

include S in
theorem diagonal (h : ∀ i, |r i - bare M.ω M.k p 1 i| ≤ D) (x : I) :
    |M.secondMoment r x - M.γ x| ≤ diagCost A K k₀ c D F := by
  have hk (i) := (M.hk_pos i).le
  have hK := (hk x).trans (S.upper x)
  have hD := (abs_nonneg _).trans (h x)
  have hv := choose (c := c) S.heat.hA₀.le hK hD
  have hs := location (c := c) S.heat hk S.upper h
  have ha := (hs x).1.trans (hs x).2
  let v := mass A K c D
  have hf := S.field r hs
  have hd : |M.secondMoment r x - S.Γ 1 x x| ≤
      lowMassDiagConst k₀ ((28*A+4)*(Real.sqrt v)⁻¹) (span A K c D) :=
    PositiveField.reference (G := fun x _ => M.secondMoment r x)
      S.heat S.positive S.lower S.upper S.coeff hv.2.1 S.init S.cont S.skeleton ha hf x
  have htk : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 0 ≤ t*M.k i ∧ t*M.k i ≤ K := by
    intro t ht i
    exact ⟨mul_nonneg ht.1 (hk i),(mul_le_of_le_one_left (hk i) ht.2).trans (S.upper i)⟩
  have hb := hm_pair_bootstrap S.heat htk hK (d_fam := fun _ _ => 0)
    (fun _ _ _ => by simp) le_rfl S.coeff ((le_max_left _ _).trans hv.2.1)
    S.init S.cont S.skeleton
  have h₁ := hb.2.1 x x
  have h₂ := freeResolvent_mass_diff S.heat le_rfl hv.1 x x
  have h₃ := S.center x
  calc
    _ ≤ |M.secondMoment r x - freeResolvent p 1 x x| +
        |freeResolvent p 1 x x - M.γ x| := abs_sub_le _ _ _
    _ ≤ (|M.secondMoment r x - freeResolvent p v x x| +
        |freeResolvent p v x x - freeResolvent p 1 x x|) + F :=
          add_le_add (abs_sub_le _ _ _) h₃
    _ ≤ ((|M.secondMoment r x - S.Γ 1 x x| + |S.Γ 1 x x - freeResolvent p v x x|) +
        A * (1+4*Real.sqrt v)) + F := by
          rw [abs_sub_comm (freeResolvent p v x x),abs_of_nonneg h₂.1]
          exact add_le_add_left (add_le_add (abs_sub_le _ _ _) h₂.2) _
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add hd h₁) _) _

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

end Spin
end Ordered.Thermal.Varying
end
