-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalObservation
public import Ordered.Proofs.Thermal.MassInterpolation

/-! Section 8. A positive-field interpolation is used for comparison
only. The thermal trace itself still concerns the zero-field integrals. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Thermal

variable {I : Type} [Fintype I] {w k r : I → ℝ} {L Γ G : I → I → ℝ}
    {k₀ k₁ a₀ B : ℝ}

/-- Input at a reference mass r. The third moment lower bound at a
maximum is the inequality from [J], with the maximum substituted in
the two negative contributions. No bound for the maximum is assumed. -/
structure PositiveField (w k r : I → ℝ) (L Γ G : I → I → ℝ) (k₀ k₁ a₀ : ℝ) where
  m : ℝ → I → ℝ
  dm : ℝ → I → ℝ
  C : ℝ → I → I → ℝ
  E : ℝ → I → ℝ
  dE : ℝ → I → ℝ
  third : I → ℝ
  eom : ∀ x, matAct L (m 0) x + r x * m 0 x + 4 * k x * third x = lowMassField k₀ a₀
  third_lower : ∀ x, (∀ y, m 0 y ≤ m 0 x) →
    3 * Γ x x * m 0 x - 24 * (∑ y, w y * k y * Γ x y ^ 3) * m 0 x +
      (1 - 36 * k₁ * wL2Sq w (Γ x)) * (m 0 x) ^ 3 ≤ third x
  mean_pos : ∀ a ∈ Icc (0:ℝ) a₀, ∀ x, 0 ≤ m a x
  mean_cont : ∀ x, ContinuousOn (fun a => m a x) (Icc 0 a₀)
  mean_deriv : ∀ a ∈ Ioo (0:ℝ) a₀, ∀ x, HasDerivAt (fun t => m t x) (dm a x) a
  cov_pos : ∀ a ∈ Icc (0:ℝ) a₀, ∀ x y, 0 ≤ C a x y
  cov_symm : ∀ a ∈ Icc (0:ℝ) a₀, ∀ x y, C a x y = C a y x
  ghs : ∀ a ∈ Ioo (0:ℝ) a₀, ∀ x, dm a x ≤ ∑ y, w y * C a x y * m a y
  concavity : ∀ a ∈ Icc (0:ℝ) a₀, ∀ x, ∑ y, w y * C a x y ≤ m a x / lowMassField k₀ a₀
  observation : ∀ a ∈ Icc (0:ℝ) a₀, Observation w a Γ (C a)
  sq_cont : ∀ x, ContinuousOn (fun a => E a x) (Icc 0 a₀)
  sq_deriv : ∀ a ∈ Ioo (0:ℝ) a₀, ∀ x, HasDerivAt (fun t => E t x) (dE a x) a
  lebowitz : ∀ a ∈ Ioo (0:ℝ) a₀, ∀ x,
    dE a x ≤ ∑ y, w y * ((C a x y) ^ 2 + 2 * m a x * m a y * C a x y)
  ghs_zero : ∀ x, E 0 x ≤ Γ x x + (m 0 x)^2
  lower : ∀ x, Γ x x ≤ G x x
  upper : ∀ x, G x x ≤ E a₀ x

namespace PositiveField
variable (P : PositiveField w k r L Γ G k₀ k₁ a₀)

theorem maximum (hL : GraphLaplacian w L) (hk : ∀ x, 0 ≤ k x) (hk₁ : 0 ≤ k₁)
    (ha₀ : 0 ≤ a₀) (hrow : ∀ x, wL2Sq w (Γ x) ≤ B) (x : I)
    (hx : ∀ y, P.m 0 y ≤ P.m 0 x) :
    (r x + 12 * k x * Γ x x - 96 * k x * ∑ y, w y * k y * Γ x y ^ 3) * P.m 0 x +
      4 * k x * (1 - 36 * k₁ * B) * P.m 0 x ^ 3 ≤ lowMassField k₀ a₀ := by
  have h₀ := P.mean_pos 0 ⟨le_rfl,ha₀⟩ x
  have h₁ := hL.nonneg_at_max (P.m 0) hx
  have h₂ := mul_le_mul_of_nonneg_left (P.third_lower x hx)
    (show 0 ≤ 4 * k x from mul_nonneg (by norm_num) (hk x))
  have h₃ := mul_nonneg (show 0 ≤ 144 * k x * k₁ * P.m 0 x ^ 3 by
    have := hk x; positivity) (sub_nonneg.mpr (hrow x))
  linear_combination h₂ + h₃ + h₁ + P.eom x

include P in
theorem bound (hω : ∀ x, 0 ≤ w x) (hL : GraphLaplacian w L)
    (hk₀ : 0 < k₀) (hk : ∀ x, k₀ ≤ k x) (hk₁ : 0 ≤ k₁)
    (ha₀ : 0 ≤ a₀) (hΓ : ∀ x y, 0 ≤ Γ x y)
    (hB : 0 ≤ B) (hrow : ∀ x, wL2Sq w (Γ x) ≤ B) (hsmall : 1/2 ≤ 1 - 36*k₁*B)
    (hpot : ∀ x, 0 ≤ r x + 12 * k x * Γ x x - 96 * k x * ∑ y, w y * k y * Γ x y ^ 3)
    (i : I) : |G i i - Γ i i| ≤ lowMassDiagConst k₀ B a₀ := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (P.m 0) ⟨i,Finset.mem_univ i⟩
  have hmax : ∀ y, P.m 0 y ≤ P.m 0 x := fun y => hx y (Finset.mem_univ y)
  have hm := P.maximum hL (fun y => hk₀.le.trans (hk y)) hk₁ ha₀ hrow x hmax
  have hb := fr_low_diagonal_bound hω hk₀ ha₀ hB hsmall hΓ hrow
    (P.mean_pos 0 ⟨le_rfl,ha₀⟩ x) (hpot x) (hk x) hm
    P.mean_pos hmax P.mean_cont P.mean_deriv P.cov_pos P.cov_symm P.ghs P.concavity
    (fun a ha => (P.observation a ha).total hω ha.1)
    P.sq_cont P.sq_deriv P.lebowitz
    (fun y => (P.ghs_zero y).trans (by gcongr; exact P.mean_pos 0 ⟨le_rfl,ha₀⟩ y; exact hmax y))
    (G_tilde := G) P.lower P.upper i
  rw [abs_of_nonneg hb.1]
  exact hb.2

theorem reference [DecidableEq I] {p : ℝ → I → I → ℝ} {A v c : ℝ}
    {U : ℝ → I → I → ℝ} (hp : MarkovHeatSemigroup w L p A)
    (hk₀ : 0 < k₀) (hk : ∀ x, k₀ ≤ k x) (hk₁ : ∀ x, k x ≤ k₁) (hc : 0 ≤ c)
    (hv : max (hmThreshold A k₁ 0 c) (lowMassRefThreshold A k₁) ≤ v)
    (hu : ∀ x y, U 0 x y = freeResolvent p v x y)
    (ht : ∀ x y, ContinuousOn (fun t => U t x y) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun z => t*k z) (fun _ => 0))
      (fun z => t*k z) c (U t))
    (ha : 0 ≤ a₀)
    (f : PositiveField w k (refBareMass w (freeResolvent p v) v k (fun _ => 0))
      L (U 1) G k₀ k₁ a₀)
    (i : I) :
    |G i i - U 1 i i| ≤ lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀ := by
  have hk' (x) := hk₀.le.trans (hk x)
  have h₁ := (hk' i).trans (hk₁ i)
  have htk : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 ≤ t*k x ∧ t*k x ≤ k₁ := by
    intro t ht x
    exact ⟨mul_nonneg ht.1 (hk' x),
      (mul_le_of_le_one_left (hk' x) ht.2).trans (hk₁ x)⟩
  have hb := hm_pair_bootstrap hp htk h₁ (d_fam := fun _ _ => 0)
    (fun _ _ _ => by simp) le_rfl hc ((le_max_left _ _).trans hv) hu ht hs
  have hnn := (hs 1 ⟨zero_le_one,le_rfl⟩).nonneg
  obtain ⟨hB,hr,hsm,hV⟩ := fr_low_reference_setup hp hk' hk₁ h₁ hnn
    hb.2.1 hb.2.2.1 ((le_max_right _ _).trans hv)
  exact f.bound (fun x => (hp.hω x).le) hp.hL hk₀ hk h₁ ha hnn hB hr hsm hV i

end PositiveField
end Ordered.Thermal
end
