-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinIdentities
public import Ordered.Proofs.ThermalField
public import Ordered.Proofs.TruePairFKG

/-! The Section 8 input on one finite graph. All targets in the
mass interval use the same reference, positive-field interpolation
and observation family. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair

variable {I : Type} [Fintype I] (w k r : I → ℝ) (L : I → I → ℝ)

/-- The specialization of [J, Theorem 3.1] at a site attaining the
maximum. The field is the actual field density used for fr:low. -/
def Third (k₁ h : ℝ) : Prop :=
  ∀ i, (∀ j, mean w k r L h 0 j ≤ mean w k r L h 0 i) →
    let Γ := pair w k r L
    let M := mean w k r L h 0 i
    3 * Γ i i * M - 24 * (∑ j, w j * k j * Γ i j ^ 3) * M +
      (1 - 36 * k₁ * wL2Sq w (Γ i)) * M ^ 3 ≤ third w k r L h i

structure Inputs (k₀ k₁ a₀ : ℝ) where
  third : Third w k r L k₁ (lowMassField k₀ a₀)
  observation : ∀ a ∈ Icc (0:ℝ) a₀,
    Observation w a (pair w k r L) (connected w k r L (lowMassField k₀ a₀) a)

variable {w k r L} {u : I → ℝ} {Γ G : I → I → ℝ} {k₀ k₁ a₀ : ℝ}

theorem field_positive (k₀ a₀ : ℝ) : 0 < lowMassField k₀ a₀ :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem lower (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (i j : I) :
    pair w k r L i j ≤ pair w k u L i j := by
  have ht (l : I) : quad w u L l ≤ quad w r L l :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_nonneg.mp (hr l).1) (hw l).le)
  exact monotone_pair (bond_nonneg hw hL) (quart_pos hw hk) ht
    (h := 0) (fun _ => le_rfl) i j

theorem upper (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) {h : ℝ} (hh : 0 ≤ h) (i j : I) :
    pair w k u L i j ≤ ∫ x, x i * x j ∂gas w k r L h a₀ := by
  have ht (l : I) : Interpolate.coeff (quad w r L) w a₀ l ≤ quad w u L l := by
    rw [quad_decrement]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [(hr l).2]) (hw l).le)
  exact monotone_pair (bond_nonneg hw hL) (quart_pos hw hk) ht (field_pos hw hh) i j

/-- The physical PositiveField structure. The high and target pair
identifications need only involve the coordinates the interface reads. -/
def make (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (hΓ : Γ = pair w k r L)
    (hG : ∀ i, G i i = pair w k u L i i) (data : Inputs w k r L k₀ k₁ a₀) :
    PositiveField w k r L Γ G k₀ k₁ a₀ := by
  let h := lowMassField k₀ a₀
  have hh : 0 < h := field_positive _ _
  have hj := bond_nonneg hw hL
  have hl := quart_pos hw hk
  have hp := field_pos hw hh.le
  subst Γ
  exact {
    m := mean w k r L h
    dm := dmean w k r L h
    C := connected w k r L h
    E := second w k r L h
    dE := dsecond w k r L h
    third := third w k r L h
    eom := eom hw hL hk r h
    third_lower := data.third
    mean_pos := fun a _ => Tilt.mean_nonneg _ _ _ _ hj hl hp
    mean_cont := fun i a _ => (derivative_mean hw hk i a).continuousAt.continuousWithinAt
    mean_deriv := fun a _ i => derivative_mean hw hk i a
    cov_pos := fun a _ => fkg hj hl hp _
    cov_symm := fun _ _ => symm
    ghs := fun _ _ => mean_ghs hw hL hk hh.le
    concavity := fun _ _ => Field.susceptibility _ _ _ _ hj hl (fun i => (hw i).le) hh
    observation := data.observation
    sq_cont := fun i a _ => (derivative_second hw hk i a).continuousAt.continuousWithinAt
    sq_deriv := fun a _ i => derivative_second hw hk i a
    lebowitz := fun _ _ => lebowitz hw hL hk hh.le
    ghs_zero := ghs_zero hw hL hk hh.le
    lower := fun i => (lower hw hL hk hr i i).trans_eq (hG i).symm
    upper := fun i => (hG i).trans_le (upper hw hL hk hr hh.le i i) }

/-- A direct version with both pairs evaluated from the model. -/
def physical (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (data : Inputs w k r L k₀ k₁ a₀) :
    PositiveField w k r L (pair w k r L) (pair w k u L) k₀ k₁ a₀ :=
  make hw hL hk hr rfl (fun _ => rfl) data

/-- Reuse the existing high-mass skeleton family at its given reference.
Only identification at coupling one is needed. -/
theorem reference [DecidableEq I] {p : ℝ → I → I → ℝ} {A v c : ℝ}
    {U : ℝ → I → I → ℝ} (hp : MarkovHeatSemigroup w L p A)
    (hk₀ : 0 < k₀) (hk : ∀ x, k₀ ≤ k x) (hk₁ : ∀ x, k x ≤ k₁) (hc : 0 ≤ c)
    (hv : max (hmThreshold A k₁ 0 c) (lowMassRefThreshold A k₁) ≤ v)
    (hu : ∀ x y, U 0 x y = freeResolvent p v x y)
    (ht : ∀ x y, ContinuousOn (fun t => U t x y) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun z => t*k z) (fun _ => 0))
      (fun z => t*k z) c (U t))
    (hr : ∀ i, refBareMass w (freeResolvent p v) v k (fun _ => 0) i - u i ∈ Icc 0 a₀)
    (hΓ : U 1 = pair w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L)
    (data : Inputs w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L k₀ k₁ a₀)
    (i : I) : |pair w k u L i i - U 1 i i| ≤
      lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀ := by
  have h := physical hp.hω hp.hL (fun j => hk₀.trans_le (hk j)) hr data
  rw [← hΓ] at h
  exact PositiveField.reference hp hk₀ hk hk₁ hc hv hu ht hs ((hr i).1.trans (hr i).2) h i

end Ordered.PhysicalSpin
end
