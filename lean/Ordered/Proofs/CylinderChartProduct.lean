-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChartMap
public import Ordered.Proofs.CylinderChartCover
public import Mathlib.Tactic.Linter.HaveILetI

/-! The product area formula and coverage of the short edges used in Section 19. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

theorem cap_meas (R : ℝ) : MeasurableSet (cap R) := measurableSet_closedBall

theorem region_eq (R : ℝ) : region R = cap R ×ˢ cap R := by
  ext p
  simp [region,cap,max_le_iff,mem_closedBall_zero_iff]

theorem product (hR : 0 < R) (f : Cyl R × Cyl R → ℝ) (hf : Measurable f) :
    (∫ p in face hR ×ˢ face hR, f p ∂(cylMeasure R).prod (cylMeasure R)) =
      ∫ p in region R, normalProductJacobian R p.1 p.2 * f (normal hR p.1,normal hR p.2) := by
  have hm : Measurable (jac R) := (jac_cont R).measurable.ennreal_ofReal
  haveI : SFinite (dom R) := by unfold dom; infer_instance
  have hn := (normal_cont hR).measurable
  rw [← Measure.prod_restrict,← mapped hR,Measure.map_prod_map _ _ hn hn,
    integral_map (hn.prodMap hn).aemeasurable hf.aestronglyMeasurable,
    dom,prod_withDensity hm hm, Measure.prod_restrict,
    integral_withDensity_eq_integral_toReal_smul (f := fun z : E3 × E3 => jac R z.1 * jac R z.2)
      ((hm.comp measurable_fst).mul (hm.comp measurable_snd)) (ae_of_all _ fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),region_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((cap_meas R).prod (cap_meas R))] with p hp
  simp only [jac,ENNReal.toReal_mul,ENNReal.toReal_ofReal (jac_pos hR hp.1).le,
    ENNReal.toReal_ofReal (jac_pos hR hp.2).le,smul_eq_mul]
  rfl

theorem far (hR : 0 < R) : (face hR ×ˢ face hR)ᶜ ⊆ outside hR := by
  intro p hp
  by_contra h
  have ht := not_le.mp (show ¬ R/5 ≤ max (chord (origin hR) p.1)
      (chord p.2 (origin hR)) from h)
  rw [chord_symm p.2,max_lt_iff] at ht
  exact hp ⟨cover hR p.1 ht.1,cover hR p.2 ht.2⟩

def chart (hR : 0 < R) : NormalChart hR where
  S := face hR ×ˢ face hR
  meas := (meas_face hR).prod (meas_face hR)
  far := far hR
  formula f hf _ _ := product hR f hf

end Ordered.FiniteParts.Flux.Chart
end
