-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature
public import Aesop.Main
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Tactic.BVDecide.Normalize.Prop

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section

noncomputable section

namespace Ordered.Singular

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

/-- Three-dimensional Euclidean space `ℝ³` with standard `L^2` inner-product norm and Lebesgue
volume. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

@[simp]
theorem finrank_R3 : Module.finrank ℝ R3 = 3 := by
  simp [R3]

@[simp]
theorem finrank_R3_prod : Module.finrank ℝ (R3 × R3) = 6 := by
  simp [Module.finrank_prod]

/-! ## 1. Exact 3D Volumes of Balls, Radial Shells, and Unit Sphere Surface Measure -/

/-- Exact 3D Lebesgue volume of an open ball `ball x₀ r` (`r ≥ 0`) in `ℝ³`: `(4π / 3) r^3`. -/
theorem volume_real_ball_R3 (x₀ : R3) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure R3).real (Metric.ball x₀ r) = (4 * Real.pi / 3) * r ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Exact 3D Lebesgue volume of a closed ball `closedBall x₀ r` (`r ≥ 0`) in `ℝ³`: `(4π / 3) r^3`. -/
theorem volume_real_closedBall_R3 (x₀ : R3) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure R3).real (closedBall x₀ r) = (4 * Real.pi / 3) * r ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Every sphere `{z ∈ ℝ³ | ‖z - x₀‖ = r}` in `ℝ³` has 3D Lebesgue measure zero. -/
theorem volume_sphere_R3_eq_zero (x₀ : R3) (r : ℝ) :
    (volume : Measure R3) (sphere x₀ r) = 0 := by
  rw [← closedBall_sdiff_ball,
    measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three, tsub_self]

/-- Open and closed balls in `ℝ³` agree almost everywhere under 3D Lebesgue measure. -/
theorem ball_ae_eq_closedBall_R3 (x₀ : R3) (r : ℝ) :
    (Metric.ball x₀ r : Set R3) =ᵐ[volume] (closedBall x₀ r : Set R3) := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  · rw [closedBall_sdiff_ball]
    exact volume_sphere_R3_eq_zero x₀ r

/-- Exact 3D Lebesgue volume of a closed radial band `{z ∈ ℝ³ | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂}`
for `0 ≤ r₁ ≤ r₂`. -/
theorem volume_real_radialBand_R3 (x₀ : R3) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    (volume : Measure R3).real {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} =
      (4 * Real.pi / 3) * (r₂ ^ 3 - r₁ ^ 3) := by
  have hset :
      {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} = closedBall x₀ r₂ \ Metric.ball x₀ r₁ := by
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm, not_lt]
    exact and_comm
  have hsub : Metric.ball x₀ r₁ ⊆ closedBall x₀ r₂ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
  rw [hset, measureReal_def,
    measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_closedBall_lt_top.ne,
    ← measureReal_def, ← measureReal_def,
    volume_real_closedBall_R3 x₀ (le_trans hr₁ hr), volume_real_ball_R3 x₀ hr₁]
  ring

/-- Total surface area of the unit sphere `S^2 ⊂ ℝ³` under `volume.toSphere` equals `4π`. -/
theorem toSphere_real_univ_R3 :
    (volume : Measure R3).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_R3, volume_real_ball_R3 0 zero_le_one]
  ring

/-- Antipodal invariance `ω ↦ -ω` of the unit-sphere surface measure `volume.toSphere` on `S^2 ⊂ ℝ³`
(discharging the measure hypothesis of `Ordered.Curvature.exclusion_leading_odd_cancellation`). -/
theorem toSphere_neg_invariant_R3 :
    Measure.map (fun ω : sphere (0 : R3) 1 => -ω) (volume : Measure R3).toSphere =
      (volume : Measure R3).toSphere := by
  have hneg_cont : Continuous (fun ω : sphere (0 : R3) 1 => -ω) :=
    continuous_subtypeVal.neg.subtype_mk _
  ext s hs
  rw [Measure.map_apply hneg_cont.measurable hs, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ (hs.preimage hneg_cont.measurable)]
  congr 1
  let A : Set R3 := Subtype.val '' s
  let A_neg : Set R3 := Subtype.val '' ((fun ω : sphere (0 : R3) 1 => -ω) ⁻¹' s)
  have hpre :
      Ioo (0 : ℝ) 1 • A_neg = (LinearIsometryEquiv.neg ℝ (E := R3)) ⁻¹' (Ioo (0 : ℝ) 1 • A) := by
    ext z
    simp only [A, A_neg, mem_preimage]
    constructor
    · rintro ⟨t, ht, y, ⟨ω, hω, rfl⟩, rfl⟩
      refine ⟨t, ht, -↑ω, ⟨-ω, hω, rfl⟩, ?_⟩
      change t • -(ω : R3) = - (t • (ω : R3))
      exact smul_neg t (ω : R3)
    · rintro ⟨t, ht, y, ⟨ω, hω, rfl⟩, hty⟩
      change t • (ω : R3) = -z at hty
      refine ⟨t, ht, -↑ω, ⟨-ω, by simpa using hω, rfl⟩, ?_⟩
      have : -(t • (ω : R3)) = z := by
        rw [hty, neg_neg]
      simpa [smul_neg] using this
  change (volume : Measure R3) (Ioo (0 : ℝ) 1 • A_neg) =
    (volume : Measure R3) (Ioo (0 : ℝ) 1 • A)
  rw [hpre, (LinearIsometryEquiv.neg ℝ (E := R3)).measurePreserving.measure_preimage_emb
    (LinearIsometryEquiv.neg ℝ (E := R3)).toHomeomorph.toMeasurableEquiv.measurableEmbedding]

/-! ## 2. 3D Radial Polar Integration Formulas on `ℝ³`, Balls, Shells, and Exteriors -/

/-- Polar integrability equivalence on `ℝ³`: `z ↦ f ‖z - x₀‖` is integrable on `ℝ³` iff
`r ↦ r^2 f(r)` is integrable on `(0, ∞)`. -/
theorem integrable_radial_R3_iff {f : ℝ → ℝ} (x₀ : R3) :
    Integrable (fun z : R3 => f ‖z - x₀‖) (volume : Measure R3) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioi (0 : ℝ)) := by
  have hshift :
      Integrable (fun z : R3 => f ‖z - x₀‖) (volume : Measure R3) ↔
        Integrable (fun z : R3 => f ‖z‖) (volume : Measure R3) := by
    constructor
    · intro h
      simpa using h.comp_add_right x₀
    · intro h
      simpa using h.comp_sub_right x₀
  rw [hshift, integrable_fun_norm_addHaar (volume : Measure R3)]
  simp [smul_eq_mul]

/-- Polar integral formula on `ℝ³`: `∫_{ℝ³} f(‖z - x₀‖) dz = 4π ∫_{r > 0} r^2 f(r) dr`. -/
theorem integral_radial_R3 (f : ℝ → ℝ) (x₀ : R3) :
    (∫ z : R3, f ‖z - x₀‖) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_sub_right_eq_self (fun z : R3 => f ‖z‖) x₀,
    integral_fun_norm_addHaar (volume : Measure R3) f, finrank_R3,
    volume_real_ball_R3 0 zero_le_one]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring_nf

/-- Polar integrability equivalence on an open ball `ball x₀ R₀` in `ℝ³`. -/
theorem integrableOn_radial_ball_R3_iff {f : ℝ → ℝ} (x₀ : R3) (R₀ : ℝ) :
    IntegrableOn (fun z : R3 => f ‖z - x₀‖) (Metric.ball x₀ R₀) (volume : Measure R3) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioo 0 R₀) := by
  rw [← integrable_indicator_iff measurableSet_ball]
  have hcongr :
      (Metric.ball x₀ R₀).indicator (fun z : R3 => f ‖z - x₀‖) =
        fun z : R3 => (Iio R₀).indicator f ‖z - x₀‖ := by
    ext z
    by_cases hz : ‖z - x₀‖ < R₀
    · simp [mem_ball, dist_eq_norm, hz]
    · simp [mem_ball, dist_eq_norm, hz]
  rw [hcongr, integrable_radial_R3_iff x₀]
  have hIoo :
      EqOn (fun r : ℝ => r ^ 2 * (Iio R₀).indicator f r)
        ((Ioo 0 R₀).indicator (fun r : ℝ => r ^ 2 * f r)) (Ioi 0) := by
    intro r hr
    by_cases hrR : r < R₀
    · simp [mem_Ioi.mp hr, hrR]
    · simp [hrR]
  have hinter : Ioo (0 : ℝ) R₀ ∩ Ioi 0 = Ioo 0 R₀ :=
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self
  rw [integrableOn_congr_fun hIoo measurableSet_Ioi,
    integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet, hinter]

private theorem Ioi_inter_Iio_eq (R₀ : ℝ) : Ioi (0 : ℝ) ∩ Iio R₀ = Ioo 0 R₀ := rfl

/-- Polar integral formula on an open ball `ball x₀ R₀` (`R₀ ≥ 0`) in `ℝ³`. -/
theorem setIntegral_radial_ball_R3 (f : ℝ → ℝ) (x₀ : R3) (R₀ : ℝ) :
    (∫ z in Metric.ball x₀ R₀, f ‖z - x₀‖) = 4 * Real.pi * ∫ r in Ioo 0 R₀, r ^ 2 * f r := by
  rw [← integral_indicator measurableSet_ball]
  have hcongr :
      (Metric.ball x₀ R₀).indicator (fun z : R3 => f ‖z - x₀‖) =
        fun z : R3 => (Iio R₀).indicator f ‖z - x₀‖ := by
    ext z
    by_cases hz : ‖z - x₀‖ < R₀
    · simp [mem_ball, dist_eq_norm, hz]
    · simp [mem_ball, dist_eq_norm, hz]
  rw [hcongr, integral_radial_R3]
  congr 1
  have hIoo :
      EqOn (fun r : ℝ => r ^ 2 * (Iio R₀).indicator f r)
        ((Iio R₀).indicator (fun r : ℝ => r ^ 2 * f r)) (Ioi 0) := by
    intro r _
    by_cases hrR : r < R₀ <;> simp [hrR]
  rw [setIntegral_congr_fun measurableSet_Ioi hIoo, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio_eq]

/-- Polar integral formula on a closed ball `closedBall x₀ R₀` in `ℝ³`. -/
theorem setIntegral_radial_closedBall_R3 (f : ℝ → ℝ) (x₀ : R3) (R₀ : ℝ) :
    (∫ z in closedBall x₀ R₀, f ‖z - x₀‖) = 4 * Real.pi * ∫ r in Ioo 0 R₀, r ^ 2 * f r := by
  rw [← setIntegral_congr_set (ball_ae_eq_closedBall_R3 x₀ R₀), setIntegral_radial_ball_R3]

/-- Polar integral formula on an exterior region `{z ∈ ℝ³ | η < ‖z - x₀‖}` (`η ≥ 0`). -/
theorem setIntegral_radial_Ioi_R3 (f : ℝ → ℝ) (x₀ : R3) {η : ℝ} (hη : 0 ≤ η) :
    (∫ z in {z : R3 | η < ‖z - x₀‖}, f ‖z - x₀‖) =
      4 * Real.pi * ∫ r in Ioi η, r ^ 2 * f r := by
  have hmeas : MeasurableSet {z : R3 | η < ‖z - x₀‖} :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
  rw [← integral_indicator hmeas]
  have hcongr :
      {z : R3 | η < ‖z - x₀‖}.indicator (fun z : R3 => f ‖z - x₀‖) =
        fun z : R3 => (Ioi η).indicator f ‖z - x₀‖ := by
    ext z
    by_cases hz : η < ‖z - x₀‖ <;> simp [hz]
  rw [hcongr, integral_radial_R3]
  congr 1
  have hIoi :
      EqOn (fun r : ℝ => r ^ 2 * (Ioi η).indicator f r)
        ((Ioi η).indicator (fun r : ℝ => r ^ 2 * f r)) (Ioi 0) := by
    intro r _
    by_cases hr : η < r <;> simp [hr]
  have hinter : Ioi (0 : ℝ) ∩ Ioi η = Ioi η :=
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hη)
  rw [setIntegral_congr_fun measurableSet_Ioi hIoi, setIntegral_indicator measurableSet_Ioi,
    hinter]

/-- Polar integrability and integral formula on a radial shell/band
`{z ∈ ℝ³ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂}` (`0 ≤ r₁ ≤ r₂`). -/
theorem setIntegral_radial_Ioc_R3 (f : ℝ → ℝ) (x₀ : R3) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    (IntegrableOn (fun z : R3 => f ‖z - x₀‖) {z : R3 | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} ↔
        IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioc r₁ r₂)) ∧
      (∫ z in {z : R3 | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂}, f ‖z - x₀‖) =
        4 * Real.pi * ∫ r in Ioc r₁ r₂, r ^ 2 * f r := by
  set S : Set R3 := {z : R3 | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂}
  have hnorm_meas : Measurable (fun z : R3 => ‖z - x₀‖) :=
    (continuous_id.sub continuous_const).norm.measurable
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const hnorm_meas).inter
      (measurableSet_le hnorm_meas measurable_const)
  have hcongr :
      S.indicator (fun z : R3 => f ‖z - x₀‖) =
        fun z : R3 => (Ioc r₁ r₂).indicator f ‖z - x₀‖ := by
    ext z
    by_cases hz : r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂ <;> simp [S, mem_Ioc, hz]
  have hIoc :
      EqOn (fun r : ℝ => r ^ 2 * (Ioc r₁ r₂).indicator f r)
        ((Ioc r₁ r₂).indicator (fun r : ℝ => r ^ 2 * f r)) (Ioi 0) := by
    intro r _
    by_cases hr : r ∈ Ioc r₁ r₂ <;> simp [hr]
  have hinter : Ioc r₁ r₂ ∩ Ioi (0 : ℝ) = Ioc r₁ r₂ := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt hr₁ h.1⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff hS_meas, hcongr, integrable_radial_R3_iff x₀,
      integrableOn_congr_fun hIoc measurableSet_Ioi,
      integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet, hinter]
  · rw [← integral_indicator hS_meas, hcongr, integral_radial_R3]
    congr 1
    have hinter' : Ioi (0 : ℝ) ∩ Ioc r₁ r₂ = Ioc r₁ r₂ := by rw [inter_comm, hinter]
    rw [setIntegral_congr_fun measurableSet_Ioi hIoc, setIntegral_indicator measurableSet_Ioc,
      hinter']

/-! ## 3. 3D Local Singular Integrals, Bathtub Bound, and Separated-Centers Bounds -/

/-- Exact 3D local singular integral of the inverse square `1 / ‖z - x₀‖^2` on `ball x₀ R₀`
(`R₀ ≥ 0`): integrable with value `4π R₀`. -/
theorem integrableOn_and_setIntegral_inv_sq_ball_R3 (x₀ : R3) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    IntegrableOn (fun z : R3 => 1 / ‖z - x₀‖ ^ 2) (Metric.ball x₀ R₀) ∧
      (∫ z in Metric.ball x₀ R₀, 1 / ‖z - x₀‖ ^ 2) = 4 * Real.pi * R₀ := by
  have hcongr_1d :
      EqOn (fun r : ℝ => r ^ 2 * (1 / r ^ 2)) (fun _ : ℝ => (1 : ℝ)) (Ioo 0 R₀) := by
    intro r hr
    dsimp only
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    field_simp [hr0]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_radial_ball_R3_iff (f := fun r => 1 / r ^ 2) x₀ R₀,
      integrableOn_congr_fun hcongr_1d measurableSet_Ioo]
    exact integrableOn_const measure_Ioo_lt_top.ne
  · rw [setIntegral_radial_ball_R3 (fun r => 1 / r ^ 2) x₀ R₀,
      setIntegral_congr_fun measurableSet_Ioo hcongr_1d, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo, sub_zero, max_eq_left hR₀]

/-- Exact 3D singular integral of `1 / ‖z - x₀‖^2` on `closedBall x₀ R₀` (`R₀ ≥ 0`): `4π R₀`. -/
theorem integrableOn_and_setIntegral_inv_sq_closedBall_R3 (x₀ : R3) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    IntegrableOn (fun z : R3 => 1 / ‖z - x₀‖ ^ 2) (closedBall x₀ R₀) ∧
      (∫ z in closedBall x₀ R₀, 1 / ‖z - x₀‖ ^ 2) = 4 * Real.pi * R₀ := by
  have hball := integrableOn_and_setIntegral_inv_sq_ball_R3 x₀ hR₀
  have hae := ball_ae_eq_closedBall_R3 x₀ R₀
  refine ⟨(integrableOn_congr_set_ae hae).mp hball.1, ?_⟩
  rw [← setIntegral_congr_set hae, hball.2]

theorem integrableOn_and_setIntegral_inv_sq_radialBand_R3
    (x₀ : R3) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    IntegrableOn (fun z : R3 => 1 / ‖z - x₀‖ ^ 2) {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} ∧
      (∫ z in {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂}, 1 / ‖z - x₀‖ ^ 2) =
        4 * Real.pi * (r₂ - r₁) := by
  have hsub :
      {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} ⊆ closedBall x₀ r₂ := by
    intro z hz
    simp [mem_closedBall, dist_eq_norm, hz.2]
  have hcb := integrableOn_and_setIntegral_inv_sq_closedBall_R3 x₀ (le_trans hr₁ hr)
  have hint :
      IntegrableOn (fun z : R3 => 1 / ‖z - x₀‖ ^ 2) {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} :=
    hcb.1.mono_set hsub
  refine ⟨hint, ?_⟩
  have hset :
      {z : R3 | r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} = closedBall x₀ r₂ \ Metric.ball x₀ r₁ := by
    ext z
    simp only [mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm, not_lt]
    exact and_comm
  have hsub_ball : Metric.ball x₀ r₁ ⊆ closedBall x₀ r₂ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
  have hb1 := integrableOn_and_setIntegral_inv_sq_ball_R3 x₀ hr₁
  rw [hset, setIntegral_sdiff measurableSet_ball hcb.1 hsub_ball, hcb.2, hb1.2]
  ring

/-- **3D Bathtub / Uniform Integrability Bound for `1 / ‖w - a‖^2`**:
for EVERY measurable set `E ⊆ ℝ³` of finite 3D Lebesgue measure (`volume E ≠ ⊤`) and EVERY center
`a ∈ ℝ³`, `w ↦ 1 / ‖w - a‖^2` is integrable on `E` and satisfies
`∫_{w ∈ E} 1 / ‖w - a‖^2 dw ≤ (4π + 1) (volume.real E)^{1/3}`. -/
theorem integrableOn_and_setIntegral_inv_sq_le_volume_cbrt_R3
    (a : R3) {E : Set R3} (hE_meas : MeasurableSet E) (hE_fin : (volume : Measure R3) E ≠ ⊤) :
    IntegrableOn (fun w : R3 => 1 / ‖w - a‖ ^ 2) E ∧
      (∫ w in E, 1 / ‖w - a‖ ^ 2) ≤
        (4 * Real.pi + 1) * ((volume : Measure R3).real E) ^ (1 / 3 : ℝ) := by
  set V := (volume : Measure R3).real E
  have hV_nn : 0 ≤ V := measureReal_nonneg
  set ρ := V ^ (1 / 3 : ℝ)
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hV_nn _
  have hf_meas : AEStronglyMeasurable (fun w : R3 => 1 / ‖w - a‖ ^ 2) volume :=
    (measurable_const.div
      ((continuous_id.sub continuous_const).norm.measurable.pow_const 2)).aestronglyMeasurable
  have hsplit : E = (E ∩ Metric.ball a ρ) ∪ (E \ Metric.ball a ρ) := (inter_union_sdiff E (Metric.ball a ρ)).symm
  have hdisj : Disjoint (E ∩ Metric.ball a ρ) (E \ Metric.ball a ρ) := disjoint_inf_sdiff
  have hint_in : IntegrableOn (fun w : R3 => 1 / ‖w - a‖ ^ 2) (E ∩ Metric.ball a ρ) :=
    (integrableOn_and_setIntegral_inv_sq_ball_R3 a hρ_nn).1.mono_set inter_subset_right
  by_cases hV0 : V = 0
  · have hvol0 : (volume : Measure R3) E = 0 :=
      (measureReal_eq_zero_iff hE_fin).mp hV0
    have hint0 : IntegrableOn (fun w : R3 => 1 / ‖w - a‖ ^ 2) E := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr hvol0]
      exact integrable_zero_measure
    refine ⟨hint0, ?_⟩
    rw [setIntegral_measure_zero _ hvol0]
    positivity
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hV_pos _
    have hρ3 : ρ ^ 3 = V := by
      dsimp [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV_nn]
      norm_num
    have hfin_out : (volume : Measure R3) (E \ Metric.ball a ρ) < ⊤ :=
      lt_of_le_of_lt (measure_mono sdiff_subset) (lt_top_iff_ne_top.mpr hE_fin)
    have hbdd_out :
        ∀ w ∈ E \ Metric.ball a ρ, ‖1 / ‖w - a‖ ^ 2‖ ≤ 1 / ρ ^ 2 := by
      intro w hw
      have hw_ge : ρ ≤ ‖w - a‖ := by
        have hnot : w ∉ Metric.ball a ρ := hw.2
        simpa [mem_ball, dist_eq_norm, not_lt] using hnot
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hρ_pos) (pow_le_pow_left₀ hρ_nn hw_ge 2)
    have hint_out : IntegrableOn (fun w : R3 => 1 / ‖w - a‖ ^ 2) (E \ Metric.ball a ρ) := by
      refine Integrable.mono' (integrableOn_const hfin_out.ne (C := 1 / ρ ^ 2))
        hf_meas.restrict ?_
      filter_upwards [ae_restrict_mem (hE_meas.diff measurableSet_ball)] with w hw
      exact hbdd_out w hw
    have hint_E : IntegrableOn (fun w : R3 => 1 / ‖w - a‖ ^ 2) E := by
      rw [hsplit]
      exact hint_in.union hint_out
    refine ⟨hint_E, ?_⟩
    have hin_le :
        (∫ w in E ∩ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2) ≤ 4 * Real.pi * ρ := by
      calc
        (∫ w in E ∩ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2)
            ≤ ∫ w in Metric.ball a ρ, 1 / ‖w - a‖ ^ 2 := by
              refine setIntegral_mono_set
                (integrableOn_and_setIntegral_inv_sq_ball_R3 a hρ_nn).1
                (Filter.Eventually.of_forall fun _ => by positivity)
                (Filter.Eventually.of_forall fun _ hw => hw.2)
        _ = 4 * Real.pi * ρ := (integrableOn_and_setIntegral_inv_sq_ball_R3 a hρ_nn).2
    have hout_le :
        (∫ w in E \ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2) ≤ ρ := by
      calc
        (∫ w in E \ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2)
            ≤ ∫ _ in E \ Metric.ball a ρ, (1 / ρ ^ 2 : ℝ) := by
              refine setIntegral_mono_on hint_out (integrableOn_const hfin_out.ne)
                (hE_meas.diff measurableSet_ball) fun w hw => ?_
              have h := hbdd_out w hw
              rwa [Real.norm_of_nonneg (by positivity)] at h
        _ = (volume : Measure R3).real (E \ Metric.ball a ρ) * (1 / ρ ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ V * (1 / ρ ^ 2) :=
            mul_le_mul_of_nonneg_right (measureReal_mono sdiff_subset hE_fin) (by positivity)
        _ = ρ := by
            rw [← hρ3]
            have hρ0 : ρ ≠ 0 := ne_of_gt hρ_pos
            field_simp [hρ0]
    have hunion :
        (∫ w in E, 1 / ‖w - a‖ ^ 2) =
          (∫ w in E ∩ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2) +
            (∫ w in E \ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2) := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj (hE_meas.diff measurableSet_ball) hint_in hint_out
    calc
      (∫ w in E, 1 / ‖w - a‖ ^ 2)
          = (∫ w in E ∩ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2) +
              (∫ w in E \ Metric.ball a ρ, 1 / ‖w - a‖ ^ 2) := hunion
      _ ≤ 4 * Real.pi * ρ + ρ := add_le_add hin_le hout_le
      _ = (4 * Real.pi + 1) * ρ := by ring

/-- **Pointwise Separated-Centers Two-Inverse-Squares Bound**:
for ALL `w, a, b ∈ ℝ³` and `0 < δ ≤ ‖a - b‖` (holding everywhere including `w = a` and `w = b`),
`1 / (‖w - a‖^2 * ‖w - b‖^2) ≤ (2 / δ^2) * (1 / ‖w - a‖^2 + 1 / ‖w - b‖^2)`. -/
theorem separated_centers_inv_sq_pointwise_le
    (w a b : R3) {δ : ℝ} (hδ : 0 < δ) (hab : δ ≤ ‖a - b‖) :
    1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2) ≤
      (2 / δ ^ 2) * (1 / ‖w - a‖ ^ 2 + 1 / ‖w - b‖ ^ 2) := by
  by_cases hwa : ‖w - a‖ = 0
  · simp only [hwa, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, div_zero]
    positivity
  · by_cases hwb : ‖w - b‖ = 0
    · simp only [hwb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero]
      positivity
    · have ha_pos : 0 < ‖w - a‖ ^ 2 := sq_pos_of_ne_zero hwa
      have hb_pos : 0 < ‖w - b‖ ^ 2 := sq_pos_of_ne_zero hwb
      have htri : δ ≤ ‖w - a‖ + ‖w - b‖ := by
        calc
          δ ≤ ‖a - b‖ := hab
          _ = ‖(a - w) + (w - b)‖ := by abel_nf
          _ ≤ ‖a - w‖ + ‖w - b‖ := norm_add_le _ _
          _ = ‖w - a‖ + ‖w - b‖ := by rw [norm_sub_rev]
      have hsq : δ ^ 2 ≤ 2 * (‖w - a‖ ^ 2 + ‖w - b‖ ^ 2) := by
        calc
          δ ^ 2 ≤ (‖w - a‖ + ‖w - b‖) ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) htri 2
          _ ≤ 2 * (‖w - a‖ ^ 2 + ‖w - b‖ ^ 2) := by nlinarith [sq_nonneg (‖w - a‖ - ‖w - b‖)]
      have hrew :
          (2 / δ ^ 2) * (1 / ‖w - a‖ ^ 2 + 1 / ‖w - b‖ ^ 2) =
            (2 * (‖w - a‖ ^ 2 + ‖w - b‖ ^ 2)) / (δ ^ 2 * (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) := by
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        field_simp [hδ0, hwa, hwb]
        ring
      rw [hrew]
      calc
        1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)
            = δ ^ 2 / (δ ^ 2 * (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) := by
              have hδ0 : δ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hδ)
              field_simp [hδ0]
        _ ≤ (2 * (‖w - a‖ ^ 2 + ‖w - b‖ ^ 2)) / (δ ^ 2 * (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) :=
            div_le_div_of_nonneg_right hsq (by positivity)

theorem integrableOn_and_setIntegral_two_inv_sq_le_volume_cbrt_R3
    (a b : R3) {δ : ℝ} (hδ : 0 < δ) (hab : δ ≤ ‖a - b‖)
    {E : Set R3} (hE_meas : MeasurableSet E) (hE_fin : (volume : Measure R3) E ≠ ⊤) :
    IntegrableOn (fun w : R3 => 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) E ∧
      (∫ w in E, 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) ≤
        (4 * (4 * Real.pi + 1) / δ ^ 2) * ((volume : Measure R3).real E) ^ (1 / 3 : ℝ) := by
  have ha := integrableOn_and_setIntegral_inv_sq_le_volume_cbrt_R3 a hE_meas hE_fin
  have hb := integrableOn_and_setIntegral_inv_sq_le_volume_cbrt_R3 b hE_meas hE_fin
  have hdom :
      IntegrableOn (fun w : R3 => (2 / δ ^ 2) * (1 / ‖w - a‖ ^ 2 + 1 / ‖w - b‖ ^ 2)) E :=
    (ha.1.add hb.1).const_mul (2 / δ ^ 2)
  have hf_meas :
      AEStronglyMeasurable (fun w : R3 => 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) volume := by
    have hna : Measurable (fun w : R3 => ‖w - a‖ ^ 2) :=
      ((continuous_id.sub continuous_const).norm.measurable).pow_const 2
    have hnb : Measurable (fun w : R3 => ‖w - b‖ ^ 2) :=
      ((continuous_id.sub continuous_const).norm.measurable).pow_const 2
    exact (measurable_const.div (hna.mul hnb)).aestronglyMeasurable
  have hint :
      IntegrableOn (fun w : R3 => 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) E := by
    refine Integrable.mono' hdom hf_meas.restrict (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact separated_centers_inv_sq_pointwise_le w a b hδ hab
  refine ⟨hint, ?_⟩
  calc
    (∫ w in E, 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2))
        ≤ ∫ w in E, (2 / δ ^ 2) * (1 / ‖w - a‖ ^ 2 + 1 / ‖w - b‖ ^ 2) := by
          refine setIntegral_mono hint hdom fun w =>
            separated_centers_inv_sq_pointwise_le w a b hδ hab
    _ = (2 / δ ^ 2) * ((∫ w in E, 1 / ‖w - a‖ ^ 2) + (∫ w in E, 1 / ‖w - b‖ ^ 2)) := by
        rw [integral_const_mul, integral_add ha.1 hb.1]
    _ ≤ (2 / δ ^ 2) *
          ((4 * Real.pi + 1) * ((volume : Measure R3).real E) ^ (1 / 3 : ℝ) +
            (4 * Real.pi + 1) * ((volume : Measure R3).real E) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2) (by positivity)
    _ = (4 * (4 * Real.pi + 1) / δ ^ 2) * ((volume : Measure R3).real E) ^ (1 / 3 : ℝ) := by
        ring

/-- Bounded-ball integral bound for two separated inverse squares on `closedBall 0 M` (`M ≥ 0`). -/
theorem integrableOn_and_setIntegral_two_inv_sq_closedBall_R3
    (a b : R3) {δ M : ℝ} (hδ : 0 < δ) (hab : δ ≤ ‖a - b‖) (hM : 0 ≤ M) :
    IntegrableOn (fun w : R3 => 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) (closedBall (0 : R3) M) ∧
      (∫ w in closedBall (0 : R3) M, 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2)) ≤
        (8 * Real.pi / δ ^ 2) * (2 * M + ‖a‖ + ‖b‖) := by
  have hsub_a : closedBall (0 : R3) M ⊆ closedBall a (M + ‖a‖) := by
    intro w hw
    simp only [mem_closedBall, dist_eq_norm, sub_zero] at hw ⊢
    calc
      ‖w - a‖ ≤ ‖w‖ + ‖a‖ := norm_sub_le w a
      _ ≤ M + ‖a‖ := by linarith
  have hsub_b : closedBall (0 : R3) M ⊆ closedBall b (M + ‖b‖) := by
    intro w hw
    simp only [mem_closedBall, dist_eq_norm, sub_zero] at hw ⊢
    calc
      ‖w - b‖ ≤ ‖w‖ + ‖b‖ := norm_sub_le w b
      _ ≤ M + ‖b‖ := by linarith
  have ha_cb := integrableOn_and_setIntegral_inv_sq_closedBall_R3 a (by positivity : 0 ≤ M + ‖a‖)
  have hb_cb := integrableOn_and_setIntegral_inv_sq_closedBall_R3 b (by positivity : 0 ≤ M + ‖b‖)
  have ha_M : IntegrableOn (fun w : R3 => 1 / ‖w - a‖ ^ 2) (closedBall 0 M) :=
    ha_cb.1.mono_set hsub_a
  have hb_M : IntegrableOn (fun w : R3 => 1 / ‖w - b‖ ^ 2) (closedBall 0 M) :=
    hb_cb.1.mono_set hsub_b
  have hfin : (volume : Measure R3) (closedBall (0 : R3) M) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hint := (integrableOn_and_setIntegral_two_inv_sq_le_volume_cbrt_R3 a b hδ hab
    measurableSet_closedBall hfin).1
  refine ⟨hint, ?_⟩
  have hdom :
      IntegrableOn (fun w : R3 => (2 / δ ^ 2) * (1 / ‖w - a‖ ^ 2 + 1 / ‖w - b‖ ^ 2))
        (closedBall 0 M) :=
    (ha_M.add hb_M).const_mul (2 / δ ^ 2)
  have ha_le : (∫ w in closedBall (0 : R3) M, 1 / ‖w - a‖ ^ 2) ≤ 4 * Real.pi * (M + ‖a‖) := by
    calc
      (∫ w in closedBall (0 : R3) M, 1 / ‖w - a‖ ^ 2)
          ≤ ∫ w in closedBall a (M + ‖a‖), 1 / ‖w - a‖ ^ 2 :=
            setIntegral_mono_set ha_cb.1 (Filter.Eventually.of_forall fun _ => by positivity)
              (Filter.Eventually.of_forall hsub_a)
      _ = 4 * Real.pi * (M + ‖a‖) := ha_cb.2
  have hb_le : (∫ w in closedBall (0 : R3) M, 1 / ‖w - b‖ ^ 2) ≤ 4 * Real.pi * (M + ‖b‖) := by
    calc
      (∫ w in closedBall (0 : R3) M, 1 / ‖w - b‖ ^ 2)
          ≤ ∫ w in closedBall b (M + ‖b‖), 1 / ‖w - b‖ ^ 2 :=
            setIntegral_mono_set hb_cb.1 (Filter.Eventually.of_forall fun _ => by positivity)
              (Filter.Eventually.of_forall hsub_b)
      _ = 4 * Real.pi * (M + ‖b‖) := hb_cb.2
  calc
    (∫ w in closedBall (0 : R3) M, 1 / (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2))
        ≤ ∫ w in closedBall (0 : R3) M, (2 / δ ^ 2) * (1 / ‖w - a‖ ^ 2 + 1 / ‖w - b‖ ^ 2) :=
          setIntegral_mono hint hdom fun w => separated_centers_inv_sq_pointwise_le w a b hδ hab
    _ = (2 / δ ^ 2) *
          ((∫ w in closedBall (0 : R3) M, 1 / ‖w - a‖ ^ 2) +
            (∫ w in closedBall (0 : R3) M, 1 / ‖w - b‖ ^ 2)) := by
        rw [integral_const_mul, integral_add ha_M hb_M]
    _ ≤ (2 / δ ^ 2) * (4 * Real.pi * (M + ‖a‖) + 4 * Real.pi * (M + ‖b‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add ha_le hb_le) (by positivity)
    _ = (8 * Real.pi / δ ^ 2) * (2 * M + ‖a‖ + ‖b‖) := by ring

theorem integrableOn_and_setIntegral_sqrt_div_cube_unitBall_R3 (x₀ : R3) :
    IntegrableOn (fun z : R3 => Real.sqrt ‖z - x₀‖ / ‖z - x₀‖ ^ 3) (Metric.ball x₀ 1) ∧
      (∫ z in Metric.ball x₀ 1, Real.sqrt ‖z - x₀‖ / ‖z - x₀‖ ^ 3) = 8 * Real.pi := by
  have hcongr :
      EqOn (fun r : ℝ => r ^ 2 * (Real.sqrt r / r ^ 3))
        (fun r : ℝ => r ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) 1) := by
    intro r hr
    dsimp only
    have hr_pos : 0 < r := hr.1
    rw [Real.sqrt_eq_rpow]
    have h1 : r ^ 2 * (r ^ (1 / 2 : ℝ) / r ^ 3) = r ^ (1 / 2 : ℝ) * (r ^ 2 / r ^ 3) := by ring
    have h2 : r ^ 2 / r ^ 3 = r ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      have hr0 : r ≠ 0 := ne_of_gt hr_pos
      field_simp [hr0]
    rw [h1, h2, ← Real.rpow_add hr_pos]
    congr 1
    norm_num
  have hint_1d : IntegrableOn (fun r : ℝ => r ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [integrableOn_radial_ball_R3_iff (f := fun r => Real.sqrt r / r ^ 3) x₀ 1,
      integrableOn_congr_fun hcongr measurableSet_Ioo]
    exact hint_1d
  · rw [setIntegral_radial_ball_R3 (fun r => Real.sqrt r / r ^ 3) x₀ 1,
      setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    norm_num
    ring

/-! ## 4. Exact 3D Yukawa `G` and Half-Decay Yukawa Moments (`L^2`, `L^s` for `2 ≤ s < 3`, `r^2 G^4`) -/

/-- Exact 3D `L^2(ℝ³)` integrability and integral of `(yukawaG ‖z - x₀‖)^2`:
`∫_{ℝ³} G(‖z - x₀‖)^2 dz = 1 / (8π)`. -/
theorem integrable_and_integral_yukawaG_sq_R3 (x₀ : R3) :
    Integrable (fun z : R3 => (Ordered.Curvature.yukawaG ‖z - x₀‖) ^ 2) (volume : Measure R3) ∧
      (∫ z : R3, (Ordered.Curvature.yukawaG ‖z - x₀‖) ^ 2) = 1 / (8 * Real.pi) := by
  have hcongr :
      EqOn (fun r : ℝ => r ^ 2 * (Ordered.Curvature.yukawaG r) ^ 2)
        (fun r : ℝ => (1 / (16 * Real.pi ^ 2)) * Real.exp ((-2 : ℝ) * r)) (Ioi (0 : ℝ)) := by
    intro r hr
    dsimp only
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold Ordered.Curvature.yukawaG
    rw [div_pow, ← Real.exp_natCast_mul]
    have hexp : ((2 : ℕ) : ℝ) * -r = (-2 : ℝ) * r := by push_cast; ring
    rw [hexp]
    field_simp [hr0, hpi0]
    ring
  have hint_exp : IntegrableOn (fun r : ℝ => Real.exp ((-2 : ℝ) * r)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  refine ⟨?_, ?_⟩
  · rw [integrable_radial_R3_iff (f := fun r => (Ordered.Curvature.yukawaG r) ^ 2) x₀,
      integrableOn_congr_fun hcongr measurableSet_Ioi]
    exact hint_exp.const_mul _
  · rw [integral_radial_R3 (fun r => (Ordered.Curvature.yukawaG r) ^ 2) x₀,
      setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [mul_zero, Real.exp_zero]
    field_simp [hpi0]
    ring

theorem integrable_and_integral_yukawaMass_rpow_R3
    (x₀ : R3) {κ s : ℝ} (hκ : 0 < κ) (hs2 : 2 ≤ s) (hs3 : s < 3) :
    let K : ℝ → ℝ := fun r => Real.exp (-κ * r) / (4 * Real.pi * r)
    Integrable (fun z : R3 => |K ‖z - x₀‖| ^ s) (volume : Measure R3) ∧
      (∫ z : R3, |K ‖z - x₀‖| ^ s) ≤
        4 * Real.pi * (4 * Real.pi) ^ (-s) * (1 / (3 - s) + 1 / (κ * s)) := by
  intro K
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_two hs2
  have h4pi_pos : 0 < 4 * Real.pi := by positivity
  let dom : ℝ → ℝ := fun r =>
    (4 * Real.pi) ^ (-s) *
      ((Ioc (0 : ℝ) 1).indicator (fun u => u ^ (2 - s)) r +
        (Ioi (1 : ℝ)).indicator (fun u => Real.exp (-(κ * s) * u)) r)
  have hnear_int : IntegrableOn (fun u : ℝ => u ^ (2 - s)) (Ioo (0 : ℝ) 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  have hnear_Ioc : IntegrableOn (fun u : ℝ => u ^ (2 - s)) (Ioc (0 : ℝ) 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hfar_Ioi : IntegrableOn (fun u : ℝ => Real.exp (-(κ * s) * u)) (Ioi (1 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by nlinarith : -(κ * s) < 0) 1
  have hi1 : IntegrableOn ((Ioc (0 : ℝ) 1).indicator (fun u => u ^ (2 - s))) (Ioi (0 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    exact hnear_Ioc
  have hi2 :
      IntegrableOn ((Ioi (1 : ℝ)).indicator (fun u => Real.exp (-(κ * s) * u))) (Ioi (0 : ℝ)) := by
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
    exact hfar_Ioi
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) := by
    dsimp [dom]
    exact (hi1.add hi2).const_mul _
  have hmeas_f :
      AEStronglyMeasurable (fun r : ℝ => r ^ 2 * |K r| ^ s) (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : Measurable (fun r : ℝ => r ^ 2 * |Real.exp (-κ * r) / (4 * Real.pi * r)| ^ s) :=
      (measurable_id.pow_const 2).mul
        ((((measurable_const.mul measurable_id).exp.div
          (measurable_const.mul measurable_id)).abs).pow_const s)
    exact hm.aestronglyMeasurable
  have hpt_le : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * |K r| ^ s ≤ dom r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hK_nn : 0 ≤ K r := by
      dsimp [K]
      positivity
    have hval :
        r ^ 2 * |K r| ^ s =
          (4 * Real.pi) ^ (-s) * (r ^ (2 - s) * Real.exp (-(κ * s) * r)) := by
      rw [abs_of_nonneg hK_nn]
      dsimp [K]
      rw [Real.div_rpow (le_of_lt (Real.exp_pos _)) (by positivity),
        Real.mul_rpow (le_of_lt h4pi_pos) (le_of_lt hr_pos),
        ← Real.exp_mul, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg (le_of_lt h4pi_pos), ← Real.rpow_neg (le_of_lt hr_pos)]
      have hr2 : r ^ (2 : ℕ) * r ^ (-s) = r ^ (2 - s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr_pos]
        congr 1
      have hexp_arg : -κ * r * s = -(κ * s) * r := by ring
      rw [hexp_arg]
      calc
        r ^ 2 * (Real.exp (-(κ * s) * r) * ((4 * Real.pi) ^ (-s) * r ^ (-s)))
            = (4 * Real.pi) ^ (-s) * ((r ^ 2 * r ^ (-s)) * Real.exp (-(κ * s) * r)) := by ring
        _ = (4 * Real.pi) ^ (-s) * (r ^ (2 - s) * Real.exp (-(κ * s) * r)) := by rw [hr2]
    rw [hval]
    dsimp [dom]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt h4pi_pos) _)
    by_cases hr1 : r ≤ 1
    · have hmem1 : r ∈ Ioc (0 : ℝ) 1 := ⟨hr_pos, hr1⟩
      have hmem2 : r ∉ Ioi (1 : ℝ) := not_lt.mpr hr1
      simp only [hmem1, indicator_of_mem, hmem2, not_false_eq_true, indicator_of_notMem, add_zero]
      have hexp_le : Real.exp (-(κ * s) * r) ≤ 1 := by
        rw [← Real.exp_zero]
        have hksr : 0 ≤ (κ * s) * r := mul_nonneg (mul_nonneg hκ.le hs_pos.le) hr_pos.le
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        r ^ (2 - s) * Real.exp (-(κ * s) * r)
            ≤ r ^ (2 - s) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (le_of_lt hr_pos) _)
        _ = r ^ (2 - s) := mul_one _
    · push Not at hr1
      have hmem1 : r ∉ Ioc (0 : ℝ) 1 := fun h => not_lt.mpr h.2 hr1
      have hmem2 : r ∈ Ioi (1 : ℝ) := hr1
      simp only [hmem1, not_false_eq_true, indicator_of_notMem, hmem2, indicator_of_mem, zero_add]
      have hrpow_le : r ^ (2 - s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hr1) (by linarith)
      calc
        r ^ (2 - s) * Real.exp (-(κ * s) * r)
            ≤ 1 * Real.exp (-(κ * s) * r) :=
              mul_le_mul_of_nonneg_right hrpow_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(κ * s) * r) := one_mul _
  have hint_1d : IntegrableOn (fun r : ℝ => r ^ 2 * |K r| ^ s) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' hdom_int hmeas_f ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt_le r hr
  have hint_R3 : Integrable (fun z : R3 => |K ‖z - x₀‖| ^ s) (volume : Measure R3) :=
    (integrable_radial_R3_iff (f := fun r => |K r| ^ s) x₀).mpr hint_1d
  refine ⟨hint_R3, ?_⟩
  rw [integral_radial_R3 (fun r => |K r| ^ s) x₀]
  have hdom_val :
      (∫ r in Ioi (0 : ℝ), dom r) ≤
        (4 * Real.pi) ^ (-s) * (1 / (3 - s) + 1 / (κ * s)) := by
    dsimp [dom]
    rw [integral_const_mul, integral_add hi1 hi2,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - s)),
      setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one),
      integral_exp_mul_Ioi (by nlinarith : -(κ * s) < 0) 1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt h4pi_pos) _)
    have h1 : (1 : ℝ) ^ (2 - s + 1) - (0 : ℝ) ^ (2 - s + 1) = 1 := by
      rw [Real.one_rpow, Real.zero_rpow (by linarith)]
      ring
    have h2s1 : 2 - s + 1 = 3 - s := by ring
    rw [h1, h2s1]
    have hexp1 : Real.exp (-(κ * s) * 1) ≤ 1 := by
      rw [mul_one, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hneg_div : -Real.exp (-(κ * s) * 1) / -(κ * s) = Real.exp (-(κ * s) * 1) / (κ * s) := by
      have hks : κ * s ≠ 0 := ne_of_gt (mul_pos hκ hs_pos)
      field_simp [hks]
    rw [hneg_div]
    have hfar_le : Real.exp (-(κ * s) * 1) / (κ * s) ≤ 1 / (κ * s) :=
      div_le_div_of_nonneg_right hexp1 (by positivity)
    linarith
  calc
    4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * |K r| ^ s
        ≤ 4 * Real.pi * ∫ r in Ioi (0 : ℝ), dom r := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_on hint_1d hdom_int measurableSet_Ioi hpt_le
    _ ≤ 4 * Real.pi * ((4 * Real.pi) ^ (-s) * (1 / (3 - s) + 1 / (κ * s))) :=
        mul_le_mul_of_nonneg_left hdom_val (by positivity)
    _ = 4 * Real.pi * (4 * Real.pi) ^ (-s) * (1 / (3 - s) + 1 / (κ * s)) := by ring

theorem integrable_and_integral_norm_sq_yukawaG_pow_four_R3 :
    Integrable (fun z : R3 => ‖z‖ ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 4)
        (volume : Measure R3) ∧
      (∫ z : R3, ‖z‖ ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) =
        1 / (256 * Real.pi ^ 3) := by
  have hcongr :
      EqOn (fun r : ℝ => r ^ 2 * (r ^ 2 * (Ordered.Curvature.yukawaG r) ^ 4))
        (fun r : ℝ => (1 / (256 * Real.pi ^ 4)) * Real.exp ((-4 : ℝ) * r)) (Ioi (0 : ℝ)) := by
    intro r hr
    dsimp only
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold Ordered.Curvature.yukawaG
    rw [div_pow, ← Real.exp_natCast_mul]
    have hexp : ((4 : ℕ) : ℝ) * -r = (-4 : ℝ) * r := by push_cast; ring
    rw [hexp]
    field_simp [hr0, hpi0]
    ring
  refine ⟨?_, ?_⟩
  · have h := (integrable_radial_R3_iff
      (f := fun r => r ^ 2 * (Ordered.Curvature.yukawaG r) ^ 4) 0).mpr
      ((integrableOn_congr_fun hcongr measurableSet_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0).const_mul _))
    simpa only [sub_zero] using h
  · have h := integral_radial_R3 (fun r => r ^ 2 * (Ordered.Curvature.yukawaG r) ^ 4) 0
    simp only [sub_zero] at h
    rw [h]
    have hrew :
        4 * Real.pi * (∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ 2 * (Ordered.Curvature.yukawaG r) ^ 4)) =
          ∫ r in Ioi (0 : ℝ), (4 * Real.pi * r ^ 2) * (r ^ 2 * (Ordered.Curvature.yukawaG r) ^ 4) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
    rw [hrew, Ordered.Curvature.radial_fourth_moment_yukawaG_integral]

end Ordered.Singular

end
