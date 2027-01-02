-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderTriangleBound

/-! Removing the three simultaneous exclusions in the difference between the physical and chord triangles. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux
open Curvature Singular

variable {R η : ℝ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem removed_indicator {d f : X → ℝ} (hd : Measurable d) (B : ℝ)
    (h : ∀ η : ℝ, 0 < η →
      let g := {x | η < d x}.indicator f
      Integrable g μ ∧ (∫ x, |g x| ∂μ) ≤ B) :
    Tendsto (fun η => ∫ x in {x | η < d x}, f x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in {x | 0 < d x}, f x ∂μ)) := by
  refine removed hd B fun η hη => ?_
  have hm : MeasurableSet {x | η < d x} := measurableSet_lt measurable_const hd
  obtain ⟨hi,hb⟩ := h η hη
  refine ⟨(integrable_indicator_iff hm).mp hi,?_⟩
  rw [← integral_indicator hm]
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ (fun x => ?_)))) hb
  by_cases hx : η < d x <;> simp [indicator,hx]

namespace Homogeneous
variable (K : Homogeneous R) (a : Cyl R)

def loss (η : ℝ) := (∫ p, K.triple a η p ∂(cylMeasure R).prod (cylMeasure R)) -
  (∫ p, triangle η a p ∂(cylMeasure R).prod (cylMeasure R))

def finiteLoss := ∫ p in {p | 0 < least a p}, K.residual a p ∂(cylMeasure R).prod (cylMeasure R)

theorem loss_limit : Tendsto (K.loss a) (𝓝[>] 0) (𝓝 (K.finiteLoss a)) := by
  let ν := (cylMeasure R).prod (cylMeasure R)
  have h (η : ℝ) (hη : 0 < η) := K.sq_error a hη
  refine (removed_indicator (μ := ν) (f := K.residual a) (least_meas a)
    (6 * (1/(2*π)) * 1 * c83^4 * R⁻¹^2) ?_).congr' ?_
  · intro η hη
    rw [residual_eq]
    exact h η hη
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hu := triangle_int K.pos hη a
  have ht : Integrable (K.triple a η) ν := by
    exact ((h η hη).1.add hu).congr (ae_of_all _ (fun _ => sub_add_cancel _ _))
  rw [← integral_indicator (measurableSet_lt measurable_const (least_meas a)),residual_eq,
    integral_sub ht hu]
  rfl

end Homogeneous

end Ordered.FiniteParts.Flux
end
