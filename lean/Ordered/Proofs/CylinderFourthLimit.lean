-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderPhysical
public import Ordered.Proofs.CylinderRemoval

/-! Absolute integrability after subtraction, including the punctured region at zero cutoff. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Resolution
open Curvature Singular

variable {R η : ℝ}

variable (K : Resolution R)

def weight (R : ℝ) (z : E3) :=
  yukawaG ‖z‖ ^ 4 - cylPullbackDensity R z * yukawaG ‖z‖ ^ 4

theorem weight_limit (hR : 0 < R) :
    Tendsto (fun η => (∫ z in {z : E3 | η < ‖z‖}, yukawaG ‖z‖ ^ 4) -
      (∫ z in {z : E3 | η < ‖z‖}, cylPullbackDensity R z * yukawaG ‖z‖ ^ 4))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z in {z : E3 | 0 < ‖z‖}, weight R z)) := by
  have he (η : ℝ) (hη : 0 < η) := q_rho_fourth_row_continuum_integral_bound_R3 hR hη
  have h (η : ℝ) (hη : 0 < η) : IntegrableOn (weight R) {z | η < ‖z‖} ∧
      (∫ z in {z : E3 | η < ‖z‖}, |weight R z|) ≤ (1 / (1024 * π ^ 3)) * R⁻¹ ^ 2 := by
    obtain ⟨hf,hg,hb⟩ := he η hη
    have hn (z : E3) : 0 ≤ weight R z := sub_nonneg.mpr
      (mul_le_of_le_one_left (by positivity) (cylPullbackDensity_bounds R z).2)
    refine ⟨hf.sub hg,?_⟩
    simp_rw [abs_of_nonneg (hn _)]
    unfold weight
    rw [integral_sub hf hg]
    exact (le_abs_self _).trans hb
  refine (removed continuous_norm.measurable _ h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact integral_sub (he η hη).1 (he η hη).2.1

def rest (y : Cyl R) :=
  yukawaG (chord K.base y) ^ 4 - K.C K.base y ^ 4 - 4*K.B*K.C K.base y ^ 3

theorem rest_int : IntegrableOn K.rest {y | 0 < chord K.base y} (cylMeasure R) := by
  let D := chord K.base
  have hv := K.physical.harmonics K.base
  have hV : (∫ b, K.C K.base b ^ 2 ∂cylMeasure R) ≤ (1:ℝ)^2 := by
    refine (hv.trans (resolvent_row_spectral_tsum_le K.radius)).trans ?_
    rw [one_pow,div_le_iff₀ (by positivity)]
    linarith [pi_gt_three]
  have hb : |K.B| ≤ Homogeneous.fp * R⁻¹^2 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (K.physical.parts K.north)
  have hU := yuk_sq K.physical.pos K.base
  have hm := annulus_bound K.physical.pos K.base (le_refl (0:ℝ))
  exact (continuum_fourth_row_UF_integral_bound (cylMeasure R) K.radius (le_refl (0:ℝ))
    (show 0 ≤ 1/(2*π) by positivity) (sqrt_nonneg rowConstant)
    (show 0 ≤ Homogeneous.fp by unfold Homogeneous.fp; positivity)
    zero_le_one (by positivity : 0 ≤ 1/(8*π^2)) (chord_at K.base)
    (K.meas K.base).aestronglyMeasurable (fun b _ => K.positive _ b) hb
    (fun b h => by rw [abs_sub_comm]; exact K.physical.sup K.base b h)
    (fun b h _ => K.near K.north b h) (K.norm K.base).1.integrableOn hU.1.integrableOn
    ((setIntegral_le_integral (K.norm K.base).1 (ae_of_all _ (fun _ => sq_nonneg _))).trans hV)
    ((setIntegral_le_integral hU.1 (ae_of_all _ (fun _ => sq_nonneg _))).trans hU.2)
    hm.1 hm.2).1

def fourthRow :=
  (∫ z in {z : E3 | 0 < ‖z‖}, weight R z) +
  ∫ b in {b | 0 < chord K.base b}, K.rest b ∂cylMeasure R

theorem four_limit : Tendsto K.four (𝓝[>] 0) (𝓝 K.fourthRow) :=
  (weight_limit K.physical.pos).add (removal (chord_at K.base) K.rest_int)

end Ordered.FiniteParts.Flux.Resolution
end
