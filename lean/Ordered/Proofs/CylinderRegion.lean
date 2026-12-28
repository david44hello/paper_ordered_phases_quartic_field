-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderNormal

/-! Reduce the triangle chart comparison to a single normal-coordinate
change of variables for nonnegative integrable functions. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
namespace Ordered.FiniteParts.Flux
open Curvature Singular

variable {R η : ℝ}

def outside (hR : 0 < R) :=
  {p : Cyl R × Cyl R | R/5 ≤ max (chord (origin hR) p.1) (chord p.2 (origin hR))}

structure NormalChart (hR : 0 < R) where
  S : Set (Cyl R × Cyl R)
  meas : MeasurableSet S
  far : Sᶜ ⊆ outside hR
  formula : ∀ f : Cyl R × Cyl R → ℝ, Measurable f → (∀ p, 0 ≤ f p) →
    Integrable f ((cylMeasure R).prod (cylMeasure R)) →
    (∫ p in S, f p ∂(cylMeasure R).prod (cylMeasure R)) =
      ∫ p in region R, normalProductJacobian R p.1 p.2 * f (normal hR p.1,normal hR p.2)

theorem admissible_meas (R η : ℝ) : MeasurableSet (admissible R η) :=
  chartTriCutoff_measurable (cylNormalDist_fst_zero_measurable R)
    (cylNormalDist_snd_zero_measurable R) (cylNormalDist_measurable R) η

theorem NormalChart.decompose {hR : 0 < R} (Y : NormalChart hR) (hη : 0 < η) :
    let ν := (cylMeasure R).prod (cylMeasure R)
    let f := triangle η (origin hR)
    |(∫ p, f p ∂ν) - (∫ p in admissible R η ∩ region R, normalWeight R p)| ≤
      ∫ p in outside hR, f p ∂ν := by
  intro ν f
  have h0 (p) : 0 ≤ f p := by unfold f triangle; positivity
  have hi : Integrable f ν := triangle_int hR hη _
  have he : (∫ p in Y.S, f p ∂ν) =
      ∫ p in admissible R η ∩ region R, normalWeight R p := by
    rw [Y.formula f (triangle_meas _ _) h0 hi]
    simp_rw [f,pull_triangle]
    rw [setIntegral_indicator (admissible_meas R η),inter_comm]
  rw [← he,← integral_add_compl Y.meas hi,add_sub_cancel_left]
  rw [abs_of_nonneg (setIntegral_nonneg Y.meas.compl (fun p _ => h0 p))]
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ h0) (Eventually.of_forall Y.far)

end Ordered.FiniteParts.Flux
end
