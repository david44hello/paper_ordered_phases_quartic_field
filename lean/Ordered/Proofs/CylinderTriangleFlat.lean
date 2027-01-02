-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderTriangleChart

/-! Subtract the normal and Euclidean triangle integrals on the inner region, then take the integrable Euclidean tail. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R η : ℝ}

def contrast (R η : ℝ) := (∫ p in inside R η, normalWeight R p) -
  (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p)

def core (R η : ℝ) :=
  ∫ p in inside R η, normalWeight R p - euclideanTriangleIntegrand p

def tail (R η : ℝ) :=
  ∫ p in outer R η, euclideanTriangleIntegrand p

theorem decomposition (hR : 1 ≤ R) (hη : 0 < η) :
    contrast R η = core R η + shift R η - tail R η := by
  have hc := smoothChartEdgeCutoffs_cylNormalDist hR
  have hA := inside_int hR hη
  have hB := (diff_int (zero_lt_one.trans_le hR)).mono_set
    (show inside R η ⊆ region R from inter_subset_right)
  have hC : IntegrableOn (normalWeight R) (inside R η) :=
    (hB.add hA).congr_fun (fun _ _ => sub_add_cancel _ _)
      ((admissible_meas _ _).inter hc.hΩ_meas)
  have he : (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p) =
      (∫ p in inner R η, euclideanTriangleIntegrand p) + tail R η := by
    have hm : MeasurableSet (region R) := hc.hΩ_meas
    have h := integral_add_compl hm (flat_int hη)
    rw [Measure.restrict_restrict hm,Measure.restrict_restrict hm.compl,
      inter_comm (region R), inter_comm (region R)ᶜ] at h
    exact h.symm
  unfold contrast core shift
  rw [integral_sub hC hA,he]
  ring

theorem tail_limit (hR : 0 < R) : Tendsto (tail R) (𝓝[>] 0) (𝓝 (tail R 0)) := by
  have hi : IntegrableOn euclideanTriangleIntegrand (region R)ᶜ :=
    (integrableOn_and_euclidean_triangle_exponential_tail_R3 (half_pos hR)).1.mono_set
      (fun p h => lt_of_not_ge (show ¬ max ‖p.1‖ ‖p.2‖ ≤ R/2 from h))
  have ht := restricted_limit flat_meas hi
  simp_rw [flat_set] at ht
  exact ht

theorem core_limit (hR : 0 < R) : Tendsto (core R) (𝓝[>] 0) (𝓝 (core R 0)) := by
  have ht := restricted_limit (distance_meas R) (diff_int hR)
  simp_rw [normal_set] at ht
  exact ht

theorem contrast_limit (hR : 1 ≤ R) :
    Tendsto (contrast R) (𝓝[>] 0) (𝓝 (core R 0 - tail R 0)) := by
  have hr := zero_lt_one.trans_le hR
  have h := ((core_limit hr).add (shift_limit hR)).sub (tail_limit hr)
  rw [add_zero] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ hη => (decomposition hR hη).symm)

end Ordered.FiniteParts.Flux.Chart
end
