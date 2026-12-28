-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChartDet
public import Ordered.Proofs.CylinderChartAxis

/-! Compare the two Jacobians on one cap, then cancel the positive conformal factor. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R : ℝ} {z w : E3}

def density (R : ℝ) (p : Cyl R) := ENNReal.ofReal (pFactor R p.1 ^ 3)
def scale (R : ℝ) (p : Cyl R) := pFactor R p.1 • (p.2:E3)

theorem embed (hR : 0 < R) : MeasurableEmbedding (scale R) := by
  have he : scale R = Subtype.val ∘ cylToNonzero R hR :=
    funext fun p => (cylToNonzero_coe hR p).symm
  rw [he]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:E3)).compl).comp
    (cylToNonzero R hR).measurableEmbedding

theorem rescaled (hR : 0 < R) :
    Measure.map (scale R) ((cylMeasure R).withDensity (density R)) = volume := by
  have he : scale R = Subtype.val ∘ cylToNonzero R hR :=
    funext fun p => (cylToNonzero_coe hR p).symm
  rw [he, ← Measure.map_map measurable_subtypeVal (cylToNonzero R hR).measurable]
  unfold density
  rw [(measurePreserving_cylToNonzero hR).map_eq,
    map_comap_subtypeVal (measurableSet_singleton (0:E3)).compl,
    restrict_compl_singleton]

theorem transport (hR : 0 < R) :
    Measure.map (scale R) (((cylMeasure R).restrict (face hR)).withDensity (density R)) =
      volume.restrict (lift R '' cap R) := by
  have he : lift R '' cap R = scale R '' face hR := (image_comp (scale R) (normal hR) _)
  conv_rhs => rw [he,← rescaled hR, (embed hR).restrict_map,
    preimage_image_eq _ (embed hR).injective,restrict_withDensity (meas_face hR)]

def jac (R : ℝ) (z : E3) := ENNReal.ofReal (J R z)
def dom (R : ℝ) : Measure E3 := (volume.restrict (cap R)).withDensity (jac R)

theorem density_meas (R : ℝ) : Measurable (density R) := by
  unfold density pFactor
  fun_prop

theorem map_density {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (μ : Measure X) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext1 s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    Measure.restrict_map hf hs,lintegral_map hg hf]
  rfl

theorem ae_axis : ∀ᵐ z ∂(volume : Measure E3), 0 < normalSphereRadius z := by
  have h : ∀ᵐ z ∂(volume : Measure E3), z ∉ axis := by
    rw [ae_iff]
    simpa using axis_null
  exact h.mono fun z hz => lt_of_le_of_ne (normalSphereRadius_nonneg _) (Ne.symm hz)

theorem lifted (hR : 0 < R) :
    Measure.map (lift R) ((dom R).withDensity (density R ∘ normal hR)) =
      volume.restrict (lift R '' cap R) := by
  have hm : MeasurableSet (cap R) := measurableSet_closedBall
  have h0 : MeasurableSet axis := measurableSet_eq_fun radius_cont.measurable measurable_const
  have h := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (hm.diff h0).nullMeasurableSet (f' := fderiv ℝ (lift R))
    (fun x hx => (deriv hR (lt_of_le_of_ne (normalSphereRadius_nonneg x)
      (Ne.symm hx.2))).hasFDerivAt.hasFDerivWithinAt) ((lift_inj hR).mono sdiff_subset)
  rw [Measure.restrict_congr_set (cap_ae R),Measure.restrict_congr_set (image_ae R)] at h
  rw [← h,dom,← withDensity_mul _ (show Measurable (jac R) from
    (jac_cont R).measurable.ennreal_ofReal) ((density_meas R).comp (normal_cont hR).measurable)]
  apply congrArg (Measure.map _)
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae ae_axis] with z hz hh
  have hj := jac_pos hR hz
  have hp : 0 < factor R z := exp_pos _
  change ENNReal.ofReal (J R z) * ENNReal.ofReal (factor R z ^ 3) = _
  rw [lift_det hR hh,abs_of_pos (by positivity),← ENNReal.ofReal_mul hj.le,mul_comm]

theorem mapped (hR : 0 < R) :
    Measure.map (normal hR) (dom R) = (cylMeasure R).restrict (face hR) := by
  have h : (Measure.map (normal hR) (dom R)).withDensity (density R) =
      ((cylMeasure R).restrict (face hR)).withDensity (density R) := by
    apply (embed hR).map_injective
    rw [transport hR,map_density (normal_cont hR).measurable (density_meas R),
      Measure.map_map (embed hR).measurable (normal_cont hR).measurable]
    exact lifted hR
  have undo (μ : Measure (Cyl R)) :
      (μ.withDensity (density R)).withDensity (fun x => (density R x)⁻¹) = μ :=
    withDensity_inv_same (density_meas R)
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (pow_pos (exp_pos _) 3)).ne')
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  exact (undo _).symm.trans ((congrArg (fun μ : Measure (Cyl R) =>
    μ.withDensity (fun x => (density R x)⁻¹)) h).trans (undo _))

end Ordered.FiniteParts.Flux.Chart
end
