-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinComparison
public import Ordered.Proofs.PhysicalSpinPublished
public import Ordered.Proofs.PhysicalSpinField

/-! The two inequalities of [J, Theorem 3.1] for an arbitrary finite
ferromagnetic quartic system in nonnegative external fields. No
positive-field moment inequality is assumed. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
open Ordered.TruePair
namespace Mass

variable {I : Type} [Fintype I]
open Ordered.TruePair.Field Bulk.Pair

namespace System
variable (g : System I)

def linearLoss (h r : I → ℝ) (i : I) :=
  ∑ j, g.l j * (g.green i r j)^3 * g.mean h r j

def quadraticLoss (h r : I → ℝ) (i : I) :=
  ∑ j, g.l j * (g.green i r j)^2 * (g.mean h r j)^2

lemma pc_diag (h r : I → ℝ) (i : I) :
    g.corr (g.pc h r i) r i = 12 * g.quadraticLoss h r i := by
  rw [quadraticLoss,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pc,g.green_sym j r i]
  ring

lemma mc_diag (h r : I → ℝ) (i : I) :
    g.corr (g.mc h r i) r i =
      24 * g.linearLoss h r i + 24 * g.mean h r i * g.quadraticLoss h r i := by
  rw [linearLoss,quadraticLoss,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mc,g.green_sym j r i]
  ring

variable {g} {h : I → ℝ}

theorem pair_gap (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (i j : I) :
    0 ≤ g.green j r i - c g.J r g.l h i j ∧
      g.green j r i - c g.J r g.l h i j ≤
        12 * ∑ k, g.l k * (g.mean h r k)^2 * g.green k r i * g.green j r k := by
  refine ⟨sub_nonneg.mpr (cov_le hh j i).2,?_⟩
  have hx : g.corr (g.pc h r j) r i =
      12 * ∑ k, g.l k * (g.mean h r k)^2 * g.green k r i * g.green j r k := by
    rw [corr,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold pc; ring
  have he := pair_lower (g := g) hh r j i
  rw [hx] at he
  change g.green j r i - (g.pair h j r i - g.mean h r i * g.mean h r j) ≤ _
  linarith only [he]

/-- The sharp 24 and 36 coefficients come from the two insertion equations.
The diagonal pair correction contributes the additional 12. -/
theorem third_moment (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (i : I) :
    g.mean h r i ^ 3 + 3 * g.green i r i * g.mean h r i -
      24 * g.linearLoss h r i - 36 * g.mean h r i * g.quadraticLoss h r i ≤
      TruePair.Motion.third g.J r g.l h i := by
  have h₁ := pair_lower (g := g) hh r i i
  have h₂ := mix_lower (g := g) hh r i i
  have he : g.mix h i r i = TruePair.Motion.third g.J r g.l h i :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [g.pc_diag,show g.pair h i r i = g.diag h r i from rfl] at h₁
  rw [g.mc_diag,he] at h₂
  linarith only [h₂,mul_nonneg (mean_pos (g := g) hh r i) h₁]

/-- Local specialization at a site with maximal mean, in the
unscaled, counting-measure convention. -/
theorem maximum (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (i : I)
    (hm : ∀ j, g.mean h r j ≤ g.mean h r i) :
    let M := g.mean h r i
    let Γ := g.green i r
    3*Γ i*M - 24*(∑ j, g.l j * Γ j ^ 3)*M +
      (1 - 36*(∑ j, g.l j * Γ j ^ 2))*M^3 ≤
        TruePair.Motion.third g.J r g.l h i := by
  have hp := mean_pos (g := g) hh r i
  have hx : g.linearLoss h r i ≤ (∑ j, g.l j * g.green i r j ^ 3)*g.mean h r i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j)
      (mul_nonneg (g.pos j).le (pow_nonneg (g.green_pos i r j) 3))
  have hy : g.quadraticLoss h r i ≤
      (∑ j, g.l j * g.green i r j ^ 2)*g.mean h r i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mean_pos hh r j) (hm j) 2)
        (mul_nonneg (g.pos j).le (sq_nonneg _))
  dsimp only
  linarith only [third_moment (g := g) hh r i,hx,mul_le_mul_of_nonneg_left hy hp]

end System
end Mass

open Ordered.Thermal

variable {I : Type} [Fintype I] {w k : I → ℝ} {L : I → I → ℝ} {k₁ h : ℝ}

theorem third_lower (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, k i ≤ k₁) (hh : 0 ≤ h) (r : I → ℝ) :
    Third w k r L k₁ h := by
  let g : Mass.System I :=
    ⟨bond w L,quart w k,bond_nonneg hw hL,bond_symm hL,quart_pos hw hk⟩
  let H := Field.field w h
  let R := quad w r L
  intro i hi
  have he (j) : mean w k r L h 0 j = g.mean H R j := by rw [mean,coeff_zero]; rfl
  have hg (j) : pair w k r L i j = g.green i R j := g.green_sym j R i
  have hp := Mass.System.mean_pos (g := g) (field_pos hw hh) R i
  have hmax := Mass.System.maximum (g := g) (field_pos hw hh) R i
    (fun j => (he j).symm.le.trans ((hi j).trans_eq (he i)))
  have hb : (∑ j, g.l j * (g.green i R j)^2) ≤ k₁ * wL2Sq w (pair w k r L i) := by
    rw [wL2Sq,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hg]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu j) (hw j).le)
      (sq_nonneg (g.green i R j))).trans_eq (by ring)
  dsimp only at hmax ⊢
  rw [he, hg i]
  have hc : (∑ j, w j * k j * pair w k r L i j ^ 3) =
      ∑ j, g.l j * g.green i R j ^ 3 :=
    Finset.sum_congr rfl fun j _ => by rw [hg]; rfl
  rw [hc]
  change _ ≤ TruePair.Motion.third g.J R g.l H i
  unfold H
  linarith only [hmax,mul_le_mul_of_nonneg_right hb (pow_nonneg hp 3)]

end Ordered.PhysicalSpin
end
