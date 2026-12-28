-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Ordered.Proofs.FinitePartsLog
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Pointwise

/-- Two-dimensional Euclidean space used for axis slicing of `ℝ^3`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Unit sphere `S_1^2` in `ℝ^3`. -/
abbrev UnitSphere3 := Metric.sphere (0 : E3) 1

/-- Sphere `S_R^2` of radius `R` in `ℝ^3`. -/
abbrev Sphere3 (R : ℝ) := Metric.sphere (0 : E3) R

/-- Standard surface area measure `σ_1` on `S_1^2` induced by Lebesgue measure on `ℝ^3`. -/
def unitSphereMeasure : Measure UnitSphere3 :=
  (volume : Measure E3).toSphere

instance : IsFiniteMeasure unitSphereMeasure := by
  unfold unitSphereMeasure
  infer_instance

theorem unitSphereMeasure_real_univ : unitSphereMeasure.real univ = 4 * Real.pi := by
  unfold unitSphereMeasure
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_unitBall_E3]
  norm_num
  ring

theorem unitSphereMeasure_univ : unitSphereMeasure univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top unitSphereMeasure univ)]
  congr 1
  exact unitSphereMeasure_real_univ

/-- Radial scaling homeomorphism `S_1^2 ≃ₜ S_R^2`, `ω ↦ R • ω` (`R > 0`). -/
def unitSphereToSphere (R : ℝ) (hR : 0 < R) : UnitSphere3 ≃ₜ Sphere3 R where
  toFun ω := ⟨R • (ω : E3), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp ω.2, mul_one]⟩
  invFun y := ⟨R⁻¹ • (y : E3), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      mem_sphere_zero_iff_norm.mp y.2, inv_mul_cancel₀ hR.ne']⟩
  left_inv ω := by
    ext
    simp [smul_smul, inv_mul_cancel₀ hR.ne']
  right_inv y := by
    ext
    simp [smul_smul, mul_inv_cancel₀ hR.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Surface area measure `σ_R` on `S_R^2` with total area `4 π R^2` for `R > 0`. -/
def sphereMeasure (R : ℝ) : Measure (Sphere3 R) :=
  if hR : 0 < R then
    (ENNReal.ofReal (R ^ 2)) • (unitSphereMeasure.map (unitSphereToSphere R hR))
  else 0

/-- Product measure `dτ dσ_R(y)` on the physical cylinder `ℝ × S_R^2`. -/
def cylMeasure (R : ℝ) : Measure (ℝ × Sphere3 R) :=
  volume.prod (sphereMeasure R)

instance sphereMeasure_isFiniteMeasure (R : ℝ) : IsFiniteMeasure (sphereMeasure R) := by
  unfold sphereMeasure
  split_ifs with hR
  · refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (unitSphereToSphere R hR).measurable MeasurableSet.univ, preimage_univ,
      unitSphereMeasure_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · infer_instance

instance cylMeasure_sigmaFinite (R : ℝ) : SigmaFinite (cylMeasure R) := by
  unfold cylMeasure
  infer_instance

/-- Homeomorphism of `S_R^2` induced by an orthogonal transformation `L : E3 ≃ₗᵢ[ℝ] E3`. -/
def linearIsometrySphereEquiv (R : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) : Sphere3 R ≃ₜ Sphere3 R where
  toFun y := ⟨L (y : E3), by
    rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
  invFun y := ⟨L.symm (y : E3), by
    rw [mem_sphere_zero_iff_norm, L.symm.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
  left_inv y := by ext; simp
  right_inv y := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `O(3)` rotation invariance of the unit sphere surface measure `σ_1`. -/
theorem measurePreserving_unitSphereEquiv (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (linearIsometrySphereEquiv 1 L) unitSphereMeasure unitSphereMeasure := by
  refine ⟨(linearIsometrySphereEquiv 1 L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (linearIsometrySphereEquiv 1 L).measurable hs]
  unfold unitSphereMeasure
  rw [Measure.toSphere_apply' _ ((linearIsometrySphereEquiv 1 L).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have himg : ((↑) '' (linearIsometrySphereEquiv 1 L ⁻¹' s) : Set E3) =
      L ⁻¹' ((↑) '' s) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, hws, rfl⟩
      exact ⟨⟨L w, by rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp hw]⟩,
        hws, rfl⟩
    · rintro ⟨⟨u, hu⟩, hus, hLu⟩
      dsimp at hLu
      have hz : ‖z‖ = 1 := by
        rw [← L.norm_map z, ← hLu]
        exact mem_sphere_zero_iff_norm.mp hu
      refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, ?_, rfl⟩
      change (⟨L z, _⟩ : UnitSphere3) ∈ s
      have heq : (⟨L z, by rw [mem_sphere_zero_iff_norm, L.norm_map, hz]⟩ : UnitSphere3) =
          ⟨u, hu⟩ :=
        Subtype.ext hLu.symm
      rwa [heq]
  have hsmul : Ioo (0 : ℝ) 1 • (L ⁻¹' ((↑) '' s)) = L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext z
    constructor
    · rintro ⟨r, hr, v, hv, rfl⟩
      refine ⟨r, hr, L v, hv, ?_⟩
      simp [map_smul]
    · rintro ⟨r, hr, w, hw, hLw⟩
      refine ⟨r, hr, L.symm w, ?_, ?_⟩
      · simpa using hw
      · apply L.injective
        simp [map_smul, ← hLw]
  rw [himg, hsmul,
    L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]

/-- `O(3)` rotation invariance of `σ_R` on `S_R^2`. -/
theorem measurePreserving_sphereEquiv {R : ℝ} (hR : 0 < R) (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (linearIsometrySphereEquiv R L) (sphereMeasure R) (sphereMeasure R) := by
  refine ⟨(linearIsometrySphereEquiv R L).measurable, ?_⟩
  simp only [sphereMeasure, hR, ↓reduceDIte]
  rw [Measure.map_smul,
    Measure.map_map (linearIsometrySphereEquiv R L).measurable (unitSphereToSphere R hR).measurable]
  · have hcomm :
        (linearIsometrySphereEquiv R L) ∘ (unitSphereToSphere R hR) =
          (unitSphereToSphere R hR) ∘ (linearIsometrySphereEquiv 1 L) := by
      ext ω : 1
      apply Subtype.ext
      simp [linearIsometrySphereEquiv, unitSphereToSphere, map_smul]
    rw [hcomm,
      ← Measure.map_map (unitSphereToSphere R hR).measurable (linearIsometrySphereEquiv 1 L).measurable,
      (measurePreserving_unitSphereEquiv L).map_eq]
  · exact (linearIsometrySphereEquiv R L).measurable.aemeasurable

/-- Exponential radial homeomorphism `ℝ ≃ₜ (0, ∞)`, `τ ↦ R exp(τ / R)` (`R > 0`). -/
def expScaleHomeomorph (R : ℝ) (hR : 0 < R) : ℝ ≃ₜ Ioi (0 : ℝ) where
  toFun τ := ⟨R * pFactor R τ, mem_Ioi.mpr (by unfold pFactor; positivity)⟩
  invFun r := R * Real.log (r.1 / R)
  left_inv τ := by
    dsimp [pFactor]
    rw [mul_div_cancel_left₀ _ hR.ne', Real.log_exp]
    field_simp [hR.ne']
  right_inv r := by
    ext
    dsimp [pFactor]
    have hr : 0 < r.1 := r.2
    rw [mul_div_cancel_left₀ _ hR.ne', Real.exp_log (div_pos hr hR)]
    field_simp [hR.ne']
  continuous_toFun := by
    have hc : Continuous fun τ : ℝ => R * pFactor R τ := by
      unfold pFactor; fun_prop
    exact hc.subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun r : Ioi (0 : ℝ) => r.1 / R :=
      continuous_subtypeVal.div_const R
    exact continuous_const.mul (Real.continuousOn_log.comp_continuous hc fun r =>
      (div_pos r.2 hR).ne')

theorem measurePreserving_expScaleHomeomorph {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (expScaleHomeomorph R hR)
      (volume.withDensity fun τ : ℝ => ENNReal.ofReal (R ^ 2 * (pFactor R τ) ^ 3))
      (Measure.volumeIoiPow 2) := by
  refine ⟨(expScaleHomeomorph R hR).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (expScaleHomeomorph R hR).measurable hs,
    withDensity_apply _ ((expScaleHomeomorph R hR).measurable hs),
    Measure.volumeIoiPow, withDensity_apply _ hs,
    setLIntegral_subtype measurableSet_Ioi s (fun a : ℝ => ENNReal.ofReal (a ^ 2))]
  let φ : ℝ → ℝ := fun τ => R * pFactor R τ
  have himg : φ '' ((expScaleHomeomorph R hR) ⁻¹' s) = Subtype.val '' s := by
    ext r
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨expScaleHomeomorph R hR τ, hτ, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(expScaleHomeomorph R hR).symm y, ?_, ?_⟩
      · simpa using hy
      · exact congrArg Subtype.val ((expScaleHomeomorph R hR).apply_symm_apply y)
  rw [← himg]
  have hderiv : ∀ τ ∈ (expScaleHomeomorph R hR) ⁻¹' s,
      HasDerivWithinAt φ (pFactor R τ) ((expScaleHomeomorph R hR) ⁻¹' s) τ := by
    intro τ _
    dsimp [φ, pFactor]
    have h1 : HasDerivAt (fun t : ℝ => t / R) (1 / R) τ := by
      simpa using (hasDerivAt_id' τ).div_const R
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t / R)) (Real.exp (τ / R) * (1 / R)) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (τ / R)).comp τ h1
    have h3 : HasDerivAt (fun t : ℝ => R * Real.exp (t / R)) (Real.exp (τ / R)) τ := by
      convert h2.const_mul R using 1
      field_simp [hR.ne']
    exact h3.hasDerivWithinAt
  have hinj : InjOn φ ((expScaleHomeomorph R hR) ⁻¹' s) := by
    intro τ₁ _ τ₂ _ h12
    have heq : expScaleHomeomorph R hR τ₁ = expScaleHomeomorph R hR τ₂ := Subtype.ext h12
    exact (expScaleHomeomorph R hR).injective heq
  rw [lintegral_image_eq_lintegral_abs_deriv_mul ((expScaleHomeomorph R hR).measurable hs)
    hderiv hinj (fun r => ENNReal.ofReal (r ^ 2))]
  refine setLIntegral_congr_fun ((expScaleHomeomorph R hR).measurable hs) fun τ _ => ?_
  have hp : 0 < pFactor R τ := Real.exp_pos _
  rw [abs_of_pos hp, ← ENNReal.ofReal_mul hp.le]
  congr 1
  dsimp [φ, pFactor]
  ring

/-- Cylinder-to-Euclidean homeomorphism `ℝ × S_R^2 ≃ₜ ℝ^3 \ {0}`, `(τ, y) ↦ p(τ) • y`. -/
def cylToNonzero (R : ℝ) (hR : 0 < R) : (ℝ × Sphere3 R) ≃ₜ ({(0 : E3)}ᶜ : Set E3) :=
  ((Homeomorph.prodComm ℝ (Sphere3 R)).trans
    (Homeomorph.prodCongr (unitSphereToSphere R hR).symm (expScaleHomeomorph R hR))).trans
    (homeomorphUnitSphereProd E3).symm

theorem cylToNonzero_coe {R : ℝ} (hR : 0 < R) (q : ℝ × Sphere3 R) :
    ((cylToNonzero R hR q) : E3) = pFactor R q.1 • (q.2 : E3) := by
  dsimp [cylToNonzero, unitSphereToSphere, expScaleHomeomorph]
  rw [homeomorphUnitSphereProd_symm_apply_coe]
  dsimp
  rw [smul_smul]
  congr 1
  field_simp [hR.ne']

/-- Exact Jacobian `dz = p(τ)^3 dτ dσ_R(y)` between `(ℝ × S_R^2, p^3 dτ dσ_R)` and `(ℝ^3 \ {0}, dz)`. -/
theorem measurePreserving_cylToNonzero {R : ℝ} (hR : 0 < R) :
    MeasurePreserving (cylToNonzero R hR)
      ((cylMeasure R).withDensity fun q => ENNReal.ofReal ((pFactor R q.1) ^ 3))
      ((volume : Measure E3).comap Subtype.val) := by
  have hmp_sphere :
      MeasurePreserving (unitSphereToSphere R hR).symm
        (unitSphereMeasure.map (unitSphereToSphere R hR)) unitSphereMeasure := by
    refine ⟨(unitSphereToSphere R hR).symm.measurable, ?_⟩
    rw [Measure.map_map (unitSphereToSphere R hR).symm.measurable (unitSphereToSphere R hR).measurable]
    have hcomp : (unitSphereToSphere R hR).symm ∘ (unitSphereToSphere R hR) = id := by
      ext ω; simp
    rw [hcomp, Measure.map_id]
  have hmeas_eq :
      (cylMeasure R).withDensity (fun q => ENNReal.ofReal ((pFactor R q.1) ^ 3)) =
        (volume.withDensity fun τ : ℝ => ENNReal.ofReal (R ^ 2 * (pFactor R τ) ^ 3)).prod
          (unitSphereMeasure.map (unitSphereToSphere R hR)) := by
    simp only [cylMeasure, sphereMeasure, hR, ↓reduceDIte]
    have hsmul_wd :
        (ENNReal.ofReal (R ^ 2)) • (unitSphereMeasure.map (unitSphereToSphere R hR)) =
          (unitSphereMeasure.map (unitSphereToSphere R hR)).withDensity
            (fun _ => ENNReal.ofReal (R ^ 2)) :=
      (withDensity_const (ENNReal.ofReal (R ^ 2))).symm
    have hmeas_p : Measurable fun q : ℝ × Sphere3 R => ENNReal.ofReal ((pFactor R q.1) ^ 3) := by
      unfold pFactor; fun_prop
    have hmeas_p1 : Measurable fun τ : ℝ => ENNReal.ofReal (R ^ 2 * (pFactor R τ) ^ 3) := by
      unfold pFactor; fun_prop
    rw [hsmul_wd,
      prod_withDensity_right (measurable_const : Measurable fun _ : Sphere3 R => ENNReal.ofReal (R ^ 2)),
      ← withDensity_mul _ measurable_const hmeas_p,
      prod_withDensity_left hmeas_p1]
    congr 1
    ext ⟨τ, _⟩
    dsimp [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity)]
  rw [hmeas_eq]
  have h1 :
      MeasurePreserving (Homeomorph.prodComm ℝ (Sphere3 R))
        ((volume.withDensity fun τ : ℝ => ENNReal.ofReal (R ^ 2 * (pFactor R τ) ^ 3)).prod
          (unitSphereMeasure.map (unitSphereToSphere R hR)))
        ((unitSphereMeasure.map (unitSphereToSphere R hR)).prod
          (volume.withDensity fun τ : ℝ => ENNReal.ofReal (R ^ 2 * (pFactor R τ) ^ 3))) :=
    Measure.measurePreserving_swap
  have h2 :
      MeasurePreserving
        (Homeomorph.prodCongr (unitSphereToSphere R hR).symm (expScaleHomeomorph R hR))
        ((unitSphereMeasure.map (unitSphereToSphere R hR)).prod
          (volume.withDensity fun τ : ℝ => ENNReal.ofReal (R ^ 2 * (pFactor R τ) ^ 3)))
        (unitSphereMeasure.prod (Measure.volumeIoiPow 2)) :=
    hmp_sphere.prod (measurePreserving_expScaleHomeomorph hR)
  have h3 :
      MeasurePreserving (homeomorphUnitSphereProd E3).symm
        (unitSphereMeasure.prod (Measure.volumeIoiPow 2))
        ((volume : Measure E3).comap Subtype.val) := by
    have hdim : Module.finrank ℝ E3 - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hmp
    exact hmp.symm (homeomorphUnitSphereProd E3).toMeasurableEquiv
  exact (h3.comp h2).comp h1

theorem integrable_cylinder_to_euclidean_iff {R : ℝ} (hR : 0 < R) (f : E3 → ℝ) :
    Integrable (fun q : ℝ × Sphere3 R =>
        (pFactor R q.1) ^ 3 * f (pFactor R q.1 • (q.2 : E3))) (cylMeasure R) ↔
      Integrable f (volume : Measure E3) := by
  have hmp := measurePreserving_cylToNonzero hR
  have h1 :
      Integrable f (volume : Measure E3) ↔
        Integrable (fun z : ({(0 : E3)}ᶜ : Set E3) => f z.1)
          ((volume : Measure E3).comap Subtype.val) :=
    calc
      Integrable f (volume : Measure E3) ↔
          IntegrableOn f ({(0 : E3)}ᶜ) (volume : Measure E3) := by
        rw [IntegrableOn, restrict_compl_singleton]
      _ ↔ Integrable (fun z : ({(0 : E3)}ᶜ : Set E3) => f z.1)
            ((volume : Measure E3).comap Subtype.val) :=
        integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E3)).compl
  rw [h1, ← hmp.integrable_comp_emb (cylToNonzero R hR).measurableEmbedding]
  have hmeas : Measurable (fun q : ℝ × Sphere3 R => ENNReal.ofReal ((pFactor R q.1) ^ 3)) := by
    unfold pFactor; fun_prop
  have hlt : ∀ᵐ q ∂cylMeasure R, ENNReal.ofReal ((pFactor R q.1) ^ 3) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hmeas hlt]
  refine integrable_congr (Filter.Eventually.of_forall fun q => ?_)
  have hp : 0 ≤ (pFactor R q.1) ^ 3 := by unfold pFactor; positivity
  dsimp only [Function.comp_def]
  rw [cylToNonzero_coe hR, ENNReal.toReal_ofReal hp]
  exact mul_comm _ _

theorem integral_cylinder_to_euclidean {R : ℝ} (hR : 0 < R) (f : E3 → ℝ) :
    (∫ q : ℝ × Sphere3 R,
        (pFactor R q.1) ^ 3 * f (pFactor R q.1 • (q.2 : E3)) ∂cylMeasure R) =
      ∫ z : E3, f z := by
  have hmp := measurePreserving_cylToNonzero hR
  have hmeas : Measurable (fun q : ℝ × Sphere3 R => ENNReal.ofReal ((pFactor R q.1) ^ 3)) := by
    unfold pFactor; fun_prop
  have hlt : ∀ᵐ q ∂cylMeasure R, ENNReal.ofReal ((pFactor R q.1) ^ 3) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  calc
    (∫ q : ℝ × Sphere3 R,
        (pFactor R q.1) ^ 3 * f (pFactor R q.1 • (q.2 : E3)) ∂cylMeasure R)
      = ∫ q : ℝ × Sphere3 R,
          (ENNReal.ofReal ((pFactor R q.1) ^ 3)).toReal • f ((cylToNonzero R hR q) : E3)
          ∂cylMeasure R := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        have hp : 0 ≤ (pFactor R q.1) ^ 3 := by unfold pFactor; positivity
        dsimp only
        rw [cylToNonzero_coe hR, ENNReal.toReal_ofReal hp, smul_eq_mul]
    _ = ∫ q : ℝ × Sphere3 R, f ((cylToNonzero R hR q) : E3)
          ∂((cylMeasure R).withDensity fun q => ENNReal.ofReal ((pFactor R q.1) ^ 3)) :=
        (integral_withDensity_eq_integral_toReal_smul hmeas hlt _).symm
    _ = ∫ z : ({(0 : E3)}ᶜ : Set E3), f z.1 ∂((volume : Measure E3).comap Subtype.val) :=
        hmp.integral_comp (cylToNonzero R hR).measurableEmbedding (fun z => f z.1)
    _ = ∫ z : E3, f z := by
        rw [integral_subtype_comap (measurableSet_singleton (0 : E3)).compl (fun z => f z),
          restrict_compl_singleton]

theorem setIntegral_cylinder_to_euclidean {R : ℝ} (hR : 0 < R) {S : Set (ℝ × Sphere3 R)}
    (hS : MeasurableSet S) (f : E3 → ℝ) :
    (∫ q in S, (pFactor R q.1) ^ 3 * f (pFactor R q.1 • (q.2 : E3)) ∂cylMeasure R) =
      ∫ z in (fun q => pFactor R q.1 • (q.2 : E3)) '' S, f z := by
  let T : Set E3 := (fun q : ℝ × Sphere3 R => pFactor R q.1 • (q.2 : E3)) '' S
  have hT_eq : T = Subtype.val '' ((cylToNonzero R hR) '' S) := by
    rw [← image_comp]
    exact image_congr fun q _ => (cylToNonzero_coe hR q).symm
  have hT_meas : MeasurableSet T := by
    rw [hT_eq]
    exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E3)).compl).measurableSet_image.mpr
      ((cylToNonzero R hR).measurableEmbedding.measurableSet_image.mpr hS)
  rw [← integral_indicator hS, ← integral_indicator hT_meas,
    ← integral_cylinder_to_euclidean hR (T.indicator f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hinj : Function.Injective (fun q' : ℝ × Sphere3 R => pFactor R q'.1 • (q'.2 : E3)) := by
    intro q₁ q₂ h12
    apply (cylToNonzero R hR).injective
    apply Subtype.ext
    simpa [cylToNonzero_coe hR] using h12
  by_cases hq : q ∈ S
  · have hmem : pFactor R q.1 • (q.2 : E3) ∈ T := ⟨q, hq, rfl⟩
    simp [hq, hmem]
  · have hnmem : pFactor R q.1 • (q.2 : E3) ∉ T := by
      rintro ⟨q', hq', heq⟩
      exact hq (hinj heq ▸ hq')
    simp [hq, hnmem]

end Ordered.FiniteParts
