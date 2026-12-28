-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderRow
public import Ordered.Proofs.CylinderSource

/-! The actual chord kernel compared with the resolvent. Time
stationarity transports a pole to zero. The spatial isometries
and the resolvent identity are those of the finite-part calculation. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.FiniteParts.Flux
open Ordered.Curvature Ordered.Singular

variable {R : ℝ}

structure Homogeneous (R : ℝ) extends Green R where
  radius : 1 ≤ R
  stationary : ∀ a b, C a b = C (0,a.2) (recenter a b)
  positive : ∀ a b, 0 ≤ C a b
  joint : Measurable (Function.uncurry C)

namespace Homogeneous
variable (K : Homogeneous R)

include K in
theorem pos : 0 < R := zero_lt_one.trans_le K.radius

def green := K.toGreen.kernel K.pos
def diagonal (x : Sphere3 R) := cylDiagFinitePart R K.green x 1
def cubic (x : Sphere3 R) := cylCubicFinitePart R K.green x 1

def fp : ℝ := 1/(2*π) + 37/(128*π^2)

theorem parts (x : Sphere3 R) : |K.diagonal x| + |K.cubic x| ≤ fp*R⁻¹^2 := by
  rw [inv_pow,← div_eq_mul_inv]
  exact fp_main_curvature_bound K.radius K.green x

theorem sup (a b : Cyl R) (h : 0 < chord a b) :
    |K.C a b - yukawaG (chord a b)| ≤ 1/(2*π)*R⁻¹^2 := by
  have hn : recenter a b ≠ (0,a.2) := by
    intro e
    rw [centered,e] at h
    simp [distance,cylDist,cylDistSq] at h
  rw [K.stationary a b,abs_sub_comm,centered,show 1/(2*π)*R⁻¹^2 = 1/(2*π*R^2) by ring]
  exact abs_ukernel_sub_green_le K.radius K.green _ _ hn

def cut (a b : Cyl R) := if chord a b = 0 then 0 else K.C a b
theorem cut_nn (a b : Cyl R) : 0 ≤ K.cut a b := by
  unfold cut; split
  · exact le_rfl
  exact K.positive _ _

theorem cut_meas (a : Cyl R) : Measurable (K.cut a) := by
  have hm : Measurable (chord a) := chord_at a
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const (K.meas _)

theorem cut_sq (a : Cyl R) :
    Integrable (fun b => K.cut a b ^ 2) (cylMeasure R) ∧
    (∫ b, K.cut a b ^ 2 ∂cylMeasure R) ≤ (1:ℝ)^2 := by
  have he (b) : K.cut a b ^ 2 ≤ K.C a b ^ 2 := by
    unfold cut; split
    · simpa using sq_nonneg (K.C a b)
    exact le_rfl
  have hi : Integrable (fun b => K.cut a b ^ 2) (cylMeasure R) :=
    (K.sq a).mono' ((K.cut_meas a).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun b => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he b))
  refine ⟨hi,(integral_mono hi (K.sq a) he).trans
    (((K.harmonics a).trans (resolvent_row_spectral_tsum_le K.radius)).trans ?_)⟩
  rw [one_pow,div_le_iff₀ (by positivity)]
  linarith [pi_gt_three]

theorem cut_diff (a b : Cyl R) : |K.cut a b - yukawaG (chord a b)| ≤ 1 := by
  have hp := K.pos
  unfold cut
  split
  next h => simp [h,yukawaG]
  next h =>
    have h1 : 1/(2*π) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_three]
    have h2 : R⁻¹^2 ≤ 1 :=
      (pow_le_pow_left₀ (by positivity) (inv_le_one_of_one_le₀ K.radius) 2).trans_eq (one_pow _)
    exact (K.sup a b (lt_of_le_of_ne (cylDist_nonneg ..) (Ne.symm h))).trans
      (mul_le_one₀ h1 (by positivity) h2)

end Homogeneous
end Ordered.FiniteParts.Flux
end
