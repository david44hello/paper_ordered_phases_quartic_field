-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderTriangleOuter
public import Ordered.Proofs.CylinderTriangleFlat
public import Ordered.Proofs.CylinderFourthLimit

/-! A common vanishing exclusion on all three edges defines the finite triangle difference. Only relative row data enter. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Resolution
open Curvature Singular

variable {R η : ℝ}

variable (K : Resolution R)

def triangleRow :=
  K.physical.finiteLoss K.base + Chart.rem K.physical.pos 0 + (Chart.core R 0 - Chart.tail R 0)

theorem tri_identity (hη : 0 < η) :
    K.tri η = K.physical.loss K.base η + Chart.rem K.physical.pos η + Chart.contrast R η := by
  have hs := integral_add_compl (Chart.square_meas K.physical.pos)
    (triangle_int K.physical.pos hη K.base)
  have eq : (∫ p in Chart.square K.physical.pos, triangle η K.base p
      ∂(cylMeasure R).prod (cylMeasure R)) =
      ∫ p in Chart.inside R η, normalWeight R p := Chart.local_eq K.physical.pos η
  rw [eq] at hs
  change (∫ p, K.physical.triple K.base η p ∂(cylMeasure R).prod (cylMeasure R)) -
    (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p) = _
  unfold Homogeneous.loss Chart.rem Chart.contrast
  rw [← hs]
  unfold base
  ring

theorem tri_limit : Tendsto K.tri (𝓝[>] 0) (𝓝 K.triangleRow) := by
  have h := ((K.physical.loss_limit K.base).add (Chart.rem_limit K.physical.pos)).add
    (Chart.contrast_limit K.radius)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (K.tri_identity hη).symm

def shifted (F : LocalRows) : LocalRows :=
  ⟨F.γ + K.B,F.j + K.J,F.h + 4*K.B*F.j + K.fourthRow,F.t - K.triangleRow⟩

theorem limits (F : LocalRows) : K.Limits F (K.shifted F) where
  diag := by simp [shifted]
  cube := by simp [shifted]
  fourth := by
    rw [show (K.shifted F).h - F.h - 4*K.B*F.j = K.fourthRow by unfold shifted; dsimp; ring]
    exact K.four_limit
  triangle := by
    rw [show F.t - (K.shifted F).t = K.triangleRow by simp [shifted]]
    exact K.tri_limit

end Ordered.FiniteParts.Flux.Resolution
end
