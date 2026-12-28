-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinCommon
public import Ordered.Proofs.PhysicalSpinHigh

/-! Reading the comparison on the actual physical probability space.
All s-dependent one-site quantities are given by normalized integrals.
No assumption on cutoffs, pinning, or a conditional version of the
observation is needed. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair Ordered.FiniteParts

variable {I : Type} [Fintype I] {w k r u : I → ℝ} {L : I → I → ℝ}
  {k₀ k₁ a₀ : ℝ}

/-- In graph-volume coordinates the decrement is uniform and so is
the linear field. The kinetic term and the quartic do not change. -/
def physicalWeight (w k r : I → ℝ) (L : I → I → ℝ) (h a : ℝ) (x : I → ℝ) :=
  Real.exp (-Kinetic.energy w L x -
    ∑ i, w i * (k i * (x i)^4 + (r i-a)*(x i)^2/2 - h*x i))

theorem physical_eq (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (k r : I → ℝ) (h a : ℝ) :
    weight (bond w L) (Field.field w h) (Interpolate.coeff (quad w r L) w a) (quart w k) =
      physicalWeight w k r L h a := by
  funext x
  let q := quad w (fun i => r i - a) L
  let l := quart w k
  have he : logWeight (bond w L) (Field.field w h) q l x =
      (∑ i, w i * h * x i) + logWeight (bond w L) 0 q l x := by
    rw [logWeight,logWeight,← add_assoc,add_left_inj,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Field.field,Pi.zero_apply]
    ring
  rw [weight,quad_decrement,he]
  unfold l q
  rw [log_eq hw hL,physicalWeight]
  apply congrArg Real.exp
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ i, w i * h * x i) = (∑ i, w i * (h * x i)) by simp only [mul_assoc]]
  ring

theorem physical_pos (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (r : I → ℝ) (h a : ℝ) : 0 < ∫ x, physicalWeight w k r L h a x := by
  rw [← physical_eq hw hL]
  exact partitionFn_pos _ _ _ _ (quart_pos hw hk)

theorem gas_integral (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (r : I → ℝ) (h a : ℝ) (F : (I → ℝ) → ℝ) :
    (∫ x, F x ∂gas w k r L h a) =
      (∫ x, F x * physicalWeight w k r L h a x) / (∫ x, physicalWeight w k r L h a x) := by
  rw [gas,integral_gibbsMeasure _ _ _ _ (quart_pos hw hk),gibbsMean,partitionFn,physical_eq hw hL]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

section Record
variable (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
  (hu : ∀ i, k i ≤ k₁) (hr : ∀ i, r i - u i ∈ Icc 0 a₀)
  (k₀ : ℝ) (d : DSS w k r L)

theorem positive_mean (a : ℝ) (i : I) :
    (positiveField hw hL hk hu hr k₀ d).m a i =
      ∫ x, x i ∂gas w k r L (lowMassField k₀ a₀) a := rfl

theorem positive_pair (a : ℝ) (i j : I) :
    let P := positiveField hw hL hk hu hr k₀ d
    P.C a i j = (∫ x, x i * x j ∂gas w k r L (lowMassField k₀ a₀) a) - P.m a i * P.m a j := by
  rfl

theorem positive_second (a : ℝ) (i : I) :
    (positiveField hw hL hk hu hr k₀ d).E a i =
      ∫ x, (x i)^2 ∂gas w k r L (lowMassField k₀ a₀) a := by
  simp only [sq]
  rfl

theorem positive_third (i : I) :
    (positiveField hw hL hk hu hr k₀ d).third i =
      ∫ x, (x i)^3 ∂gas w k r L (lowMassField k₀ a₀) 0 := by
  rw [gas,coeff_zero]
  rfl

end Record

/-- This is the only part of the signed-source input not supplied by
the nonnegative-field comparison and spin reversal. -/
def Mixed (w k r : I → ℝ) (L : I → I → ℝ) : Prop :=
  ∀ h : I → ℝ, (∃ i, h i < 0) → (∃ j, 0 < h j) →
    ∀ i j, Field.c (bond w L) (quad w r L) (quart w k) h i j ≤ pair w k r L i j

theorem dss_of_mixed (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hd : Mixed w k r L) : DSS w k r L := by
  let g : Mass.System I :=
    ⟨bond w L,quart w k,bond_nonneg hw hL,bond_symm hL,quart_pos hw hk⟩
  intro h i j
  by_cases hneg : ∃ i, h i < 0
  · by_cases hpos : ∃ j, 0 < h j
    · exact hd h hneg hpos i j
    push Not at hpos
    have he : Field.c g.J (quad w r L) g.l (-h) i j = Field.c g.J (quad w r L) g.l h i j := by
      simp only [Field.c,Field.m_neg _ _ _ g.pos,Field.e_neg _ _ _ g.pos,neg_mul_neg]
    exact he.symm.le.trans (Mass.System.cov_le
      (g := g) (q := quad w r L) (h := -h)
      (fun j => by simp [hpos j]) j i).2
  · push Not at hneg
    exact (Mass.System.cov_le (g := g) (q := quad w r L) hneg j i).2

end Ordered.PhysicalSpin
end
