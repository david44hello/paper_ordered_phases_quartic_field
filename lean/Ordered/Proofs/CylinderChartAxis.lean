-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChart

/-! The polar axis and its image under the rescaling have zero volume. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

def axis := {z : E3 | normalSphereRadius z = 0}

theorem axis_null : (volume : Measure E3) axis = 0 := by
  have h : axis = splitE3 ⁻¹' (univ ×ˢ ({0} : Set E2)) := by
    ext x
    have e : normalSphereRadius x = ‖(splitE3 x).2‖ := by
      apply (sq_eq_sq₀ (normalSphereRadius_nonneg _) (norm_nonneg _)).mp
      have hh := norm_sq_eq_splitE3 x
      rw [norm_sq,splitE3_fst] at hh
      exact add_left_cancel hh
    simp [axis,e]
  rw [h, measurePreserving_splitE3.measure_preimage_emb splitE3.measurableEmbedding,
    Measure.prod_prod,measure_singleton,mul_zero]

theorem lift_axis (R : ℝ) : MapsTo (lift R) axis axis := by
  intro x hx
  change normalSphereRadius (lift R x) = 0
  change normalSphereRadius x = 0 at hx
  have h := r_sq x
  rw [hx,zero_pow (by decide : 2 ≠ 0)] at h
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1)]
  have u : lift R x 1 = 0 := by change pFactor R (x 0) * (J R x * x 1) = _; rw [h1,mul_zero,mul_zero]
  have v : lift R x 2 = 0 := by change pFactor R (x 0) * (J R x * x 2) = _; rw [h2,mul_zero,mul_zero]
  simp [normalSphereRadius,u,v]

theorem cap_ae (R : ℝ) : cap R \ axis =ᵐ[volume] cap R :=
  sdiff_null_ae_eq_self axis_null

theorem image_ae (R : ℝ) : lift R '' (cap R \ axis) =ᵐ[volume] lift R '' cap R := by
  have h : ∀ᵐ z ∂(volume : Measure E3), z ∉ axis := by
    rw [ae_iff]
    simpa using axis_null
  filter_upwards [h] with z hz
  change z ∈ lift R '' (cap R \ axis) ↔ z ∈ lift R '' cap R
  refine ⟨fun he => image_mono sdiff_subset he,?_⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx,fun h => hz (lift_axis R h)⟩,rfl⟩

end Ordered.FiniteParts.Flux.Chart
end
