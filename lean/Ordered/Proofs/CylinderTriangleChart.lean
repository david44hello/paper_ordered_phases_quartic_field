-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChart
public import Ordered.Proofs.CylinderRemoval

/-! The region under two different exclusions. The mismatched part vanishes, and the difference of integrands is absolutely integrable. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R η : ℝ}

open scoped symmDiff

theorem restricted_limit {X : Type} [MeasurableSpace X] {μ : Measure X} {d f : X → ℝ}
    {S : Set X} (hd : Measurable d) (hi : IntegrableOn f S μ) :
    Tendsto (fun η => ∫ x in {x | η < d x} ∩ S, f x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in {x | 0 < d x} ∩ S, f x ∂μ)) := by
  have h := removal (μ := μ.restrict S) hd hi.integrableOn
  simp_rw [Measure.restrict_restrict (measurableSet_lt measurable_const hd)] at h
  exact h

def distance (R : ℝ) (p : E3 × E3) := min (cylNormalDist R p.1 0)
  (min (cylNormalDist R p.2 0) (cylNormalDist R p.1 p.2))

def flat (p : E3 × E3) := min ‖p.1‖ (min ‖p.2‖ ‖p.1-p.2‖)

theorem distance_meas (R : ℝ) : Measurable (distance R) :=
  (cylNormalDist_fst_zero_measurable R).min
    ((cylNormalDist_snd_zero_measurable R).min (cylNormalDist_measurable R))

theorem flat_meas : Measurable flat :=
  measurable_fst.norm.min (measurable_snd.norm.min (measurable_fst.sub measurable_snd).norm)

theorem normal_set (R η : ℝ) : {p | η < distance R p} = admissible R η := by
  ext p
  simp [distance,lt_min_iff,admissible,chartTriCutoff]

theorem flat_set (η : ℝ) : {p | η < flat p} = eucTriCutoff η := by
  ext p
  simp [flat,lt_min_iff,eucTriCutoff]

def inside (R η : ℝ) := admissible R η ∩ region R
def inner (R η : ℝ) := eucTriCutoff η ∩ region R
def outer (R η : ℝ) := eucTriCutoff η ∩ (region R)ᶜ

theorem flat_int (hη : 0 < η) : IntegrableOn euclideanTriangleIntegrand (eucTriCutoff η) :=
  (integrableOn_and_euclidean_triangle_exponential_tail_R3 hη).1.mono_set
    fun _ hp => lt_of_lt_of_le hp.1 (le_max_left _ _)

theorem inside_int (hR : 1 ≤ R) (hη : 0 < η) :
    IntegrableOn euclideanTriangleIntegrand (inside R η) := by
  have h := smoothChartEdgeCutoffs_cylNormalDist hR
  refine (integrableOn_and_euclidean_triangle_exponential_tail_R3 (half_pos hη)).1.mono_set ?_
  rintro p ⟨hp,hq⟩
  have he : η / 2 < ‖p.1‖ := (div_lt_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
    (lt_of_lt_of_le hp.1 (h.hcomp1 p hq).2)
  exact he.trans_le (le_max_left _ _)

theorem diff_int (hR : 0 < R) :
    IntegrableOn (fun p => normalWeight R p - euclideanTriangleIntegrand p) (region R) := by
  have h := (normal_region_triangle_integral_comparison_R3 hR (half_pos one_pos)
    le_rfl univ MeasurableSet.univ).1
  rw [univ_inter,show (1:ℝ)/2 * R = R/2 by ring] at h
  exact h

def shift (R η : ℝ) := (∫ p in inside R η, euclideanTriangleIntegrand p) -
  ∫ p in inner R η, euclideanTriangleIntegrand p

theorem shift_limit (hR : 1 ≤ R) : Tendsto (shift R) (𝓝[>] 0) (𝓝 0) := by
  have hc := smoothChartEdgeCutoffs_cylNormalDist hR
  have h := mismatched_cutoff_full_tendsto_zero hc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with η hη
  have he : inside R η ∆ inner R η = (admissible R η ∆ eucTriCutoff η) ∩ region R := by
    ext p
    simp only [inside,inner,mem_symmDiff,mem_inter_iff]
    tauto
  rw [sub_zero,Real.norm_eq_abs,shift]
  have hb := abs_setIntegral_sub_le_symmDiff euclideanTriangleIntegrand_nonneg
    ((admissible_meas R η).inter hc.hΩ_meas) ((eucTriCutoff_measurable η).inter hc.hΩ_meas)
    (inside_int hR hη) ((flat_int hη).mono_set inter_subset_left)
  exact hb.trans_eq (congrArg (fun A => ∫ p in A, euclideanTriangleIntegrand p) he)

end Ordered.FiniteParts.Flux.Chart
end
