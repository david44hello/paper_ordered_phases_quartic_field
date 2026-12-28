-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderControl
public import Ordered.Proofs.CylinderDominated
public import Ordered.Proofs.Singular.FourthRowContinuum

/-! The L² and L^(8/3) estimates on the physical cylinder. Both
the full-rate and half-rate rows are bounded by constants independent
of the base point and radius. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.FiniteParts.Flux
open Ordered.Curvature Ordered.Singular

variable {R : ℝ}

theorem yuk_pos {r : ℝ} (hr : 0 ≤ r) : 0 ≤ yukawaG r := by
  unfold yukawaG
  positivity

theorem yuk_sq (hR : 0 < R) (a : Cyl R) :
    Integrable (fun b => (yukawaG (chord a b)) ^ 2) (cylMeasure R) ∧
    (∫ b, (yukawaG (chord a b))^2 ∂cylMeasure R) ≤ (1:ℝ)^2 := by
  have h := ukernel_sq_integrable_and_le hR a.2
  simp_rw [centered]
  refine ⟨(preserves a).integrable_comp_of_integrable h.1,
    ((preserves a).integral_comp' (fun b => yukawaG (distance a.2 b) ^ 2)).trans_le
      (h.2.trans ?_)⟩
  rw [one_pow,div_le_iff₀ (by positivity)]
  linarith [pi_gt_three]

def p83 : ℝ := 8/3
def c83 := max 1 (max (radialCost 1 p83)
  ((2:ℝ)^p83 * (radialCost 1 p83 + 4)))
def c2h := max 1 (radialCost (1/2) 2)
def c83h := max 1 (radialCost (1/2) p83)

theorem enlarged {s A : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ A) : A ≤ A^s := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha hs

theorem base_p (hR : 0 < R) (a : Cyl R) :
    Integrable (fun b => (yukawaG (chord a b))^p83) (cylMeasure R) ∧
    (∫ b, (yukawaG (chord a b))^p83 ∂cylMeasure R) ≤ radialCost 1 p83 := by
  simpa only [yuk,neg_one_mul,yukawaG] using radial_moment hR a one_pos
    (show 2 ≤ p83 by unfold p83; norm_num) (by unfold p83; norm_num)

theorem yuk_p (hR : 0 < R) (a : Cyl R) :
    Integrable (fun b => (yukawaG (chord a b))^p83) (cylMeasure R) ∧
    (∫ b, (yukawaG (chord a b))^p83 ∂cylMeasure R) ≤ c83^p83 := by
  obtain ⟨hi,hv⟩ := base_p hR a
  refine ⟨hi,hv.trans (le_trans ?_ (enlarged (by unfold p83; norm_num) (le_max_left _ _)))⟩
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem Homogeneous.cut_p (K : Homogeneous R) (a : Cyl R) :
    Integrable (fun b => (K.cut a b)^p83) (cylMeasure R) ∧
    (∫ b, (K.cut a b)^p83 ∂cylMeasure R) ≤ c83^p83 := by
  obtain ⟨hi,hv⟩ := yuk_sq K.pos a
  obtain ⟨hg,hu⟩ := base_p K.pos a
  obtain ⟨hf,hc⟩ := K.cut_sq a
  have hs : 2 ≤ p83 := by unfold p83; norm_num
  obtain ⟨hi',hv'⟩ := Lp_row_bound_from_L2_and_sup (cylMeasure R) hs zero_le_one
    (K.cut_nn a) (fun b => yuk_pos (show 0 ≤ chord a b from cylDist_nonneg ..))
    (K.cut_meas a).aestronglyMeasurable (K.cut_diff a) hf hi hg hc hv hu
  simp only [one_pow,Real.one_rpow,mul_one] at hv'
  exact ⟨hi',hv'.trans (((le_max_right _ _).trans (le_max_right _ _)).trans
    (enlarged (one_le_two.trans hs) (le_max_left _ _)))⟩

def halfYuk (r : ℝ) := exp (-r/2)/(4*π*r)

theorem halfBound (hR : 0 < R) (a : Cyl R) {s : ℝ} (hs : 2 ≤ s) (hs' : s < 3) :
    Integrable (fun b => (halfYuk (chord a b))^s) (cylMeasure R) ∧
    (∫ b, (halfYuk (chord a b))^s ∂cylMeasure R) ≤ (max 1 (radialCost (1/2) s))^s := by
  have he : halfYuk = yuk (1/2) := by
    funext r; unfold halfYuk yuk; rw [show -r/2 = -(1/2:ℝ)*r by ring]
  rw [he]
  obtain ⟨hi,hv⟩ := radial_moment hR a (by norm_num : 0 < (1/2:ℝ)) hs hs'
  exact ⟨hi,hv.trans ((le_max_right _ _).trans
    (enlarged (one_le_two.trans hs) (le_max_left _ _)))⟩

theorem half_sq (hR : 0 < R) (a : Cyl R) :
    Integrable (fun b => (halfYuk (chord a b))^2) (cylMeasure R) ∧
    (∫ b, (halfYuk (chord a b))^2 ∂cylMeasure R) ≤ c2h^2 := by
  simpa only [Real.rpow_two,c2h] using halfBound hR a (le_refl 2) (by norm_num)

end Ordered.FiniteParts.Flux
end
