-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Ordered.Proofs.FinitePartsLog
public import Ordered.Proofs.FinitePartsCylinder
public import Ordered.Proofs.FinitePartsQRho
public import Ordered.Proofs.FinitePartsBounds

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

/-- Truncated radial Yukawa cube `1_{r ≥ η} (exp(-r) / (4 π r))^3`. -/
def yukawaCubeCutoff (η r : ℝ) : ℝ :=
  if η ≤ r then (Real.exp (-r) / (4 * Real.pi * r)) ^ 3 else 0

theorem measurable_yukawaCubeCutoff (η : ℝ) : Measurable (yukawaCubeCutoff η) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem yukawaCubeCutoff_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ yukawaCubeCutoff η r := by
  unfold yukawaCubeCutoff
  split_ifs with h
  · have hr : 0 < r := lt_of_lt_of_le hη h
    positivity
  · exact le_rfl

theorem integrable_yukawaCubeCutoff_E3 {η : ℝ} (hη : 0 < η) :
    Integrable (fun w : E3 => yukawaCubeCutoff η ‖w‖) (volume : Measure E3) := by
  rw [integrable_radial_E3_iff (yukawaCubeCutoff η)]
  have hmaj :
      IntegrableOn (fun r : ℝ => (1 / (64 * Real.pi ^ 3 * η)) * Real.exp ((-3 : ℝ) * r))
        (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0).const_mul _
  refine Integrable.mono' hmaj
    (((measurable_id.pow_const 2).mul (measurable_yukawaCubeCutoff η)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (yukawaCubeCutoff_nonneg hη r))]
  unfold yukawaCubeCutoff
  split_ifs with h
  · have hexp3 : Real.exp (-r) ^ 3 = Real.exp ((-3 : ℝ) * r) := by
      have : (-r) + (-r) + (-r) = (-3 : ℝ) * r := by ring
      rw [pow_succ, pow_succ, pow_one, ← Real.exp_add, ← Real.exp_add, this]
    have hrew : r ^ 2 * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3 =
        (1 / (64 * Real.pi ^ 3 * r)) * Real.exp ((-3 : ℝ) * r) := by
      rw [div_pow, hexp3]
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hr.ne', hpi]
      ring
    rw [hrew]
    gcongr
  · rw [mul_zero]
    positivity

/-- Uniform `O(R^{-2})` comparison between the 3D Euclidean and cylinder integrals of `U^3`
outside `D < η`, valid uniformly for all `η > 0` and `R > 0`. -/
theorem yukawa_cube_cutoff_diff_bounds {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (x : Sphere3 R) :
    0 ≤ (∫ w : E3, yukawaCubeCutoff η ‖w‖) -
          (∫ p : ℝ × Sphere3 R,
            yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R) ∧
      (∫ w : E3, yukawaCubeCutoff η ‖w‖) -
          (∫ p : ℝ × Sphere3 R,
            yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R) ≤
        1 / (128 * Real.pi ^ 2 * R ^ 2) := by
  have hbase := integrable_and_integral_cylDist_le_radial hR x
    (measurable_yukawaCubeCutoff η) (fun r _ => yukawaCubeCutoff_nonneg hη r)
    (integrable_yukawaCubeCutoff_E3 hη)
  refine ⟨sub_nonneg.mpr hbase.2, ?_⟩
  let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
  let w₂ : ℝ × ℝ → ℝ := fun qr => 2 * Real.pi * qr.2
  let w₁ : ℝ × ℝ → ℝ := fun qr =>
    if qr.2 < 2 * R then 2 * Real.pi * qr.2 / Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)) else 0
  let g : ℝ × ℝ → ℝ := fun qr => yukawaCubeCutoff η (Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2))
  let T₁ : ℝ × Sphere3 R → ℝ × ℝ :=
    fun p => (2 * R * Real.sinh (p.1 / (2 * R)), ‖(x : E3) - (p.2 : E3)‖)
  let T₂ : E3 → ℝ × ℝ := fun w => ((splitE3 w).1, ‖(splitE3 w).2‖)
  have hg_meas : Measurable g := (measurable_yukawaCubeCutoff η).comp (by fun_prop)
  have hw₂_meas : Measurable w₂ := by dsimp [w₂]; fun_prop
  have hw₁_meas : Measurable w₁ :=
    Measurable.ite (measurable_snd measurableSet_Iio) (by fun_prop) measurable_const
  have hT₁_meas : Measurable T₁ :=
    Measurable.prodMk (by fun_prop)
      (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm).measurable)
  have hT₂_meas : Measurable T₂ :=
    Measurable.prodMk (measurable_fst.comp splitE3.measurable)
      (continuous_norm.measurable.comp (measurable_snd.comp splitE3.measurable))
  have hmap₁_eq : (cylMeasure R).map T₁ = ν.withDensity (fun qr => ENNReal.ofReal (w₁ qr)) := by
    rw [map_q_rho_cylMeasure hR x]
    have hprod_rest :
        volume.prod (volume.restrict (Ioo (0 : ℝ) (2 * R))) =
          ν.restrict (univ ×ˢ Iio (2 * R)) := by
      have h1 : volume.restrict (Ioo (0 : ℝ) (2 * R)) =
          (volume.restrict (Ioi (0 : ℝ))).restrict (Iio (2 * R)) := by
        rw [Measure.restrict_restrict measurableSet_Iio]
        have hinter : Iio (2 * R) ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) (2 * R) := by
          ext r; simp [and_comm]
        rw [hinter]
      rw [h1]
      dsimp [ν]
      have hprod := Measure.prod_restrict
        (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioi (0 : ℝ))) univ (Iio (2 * R))
      rw [Measure.restrict_univ] at hprod
      exact hprod
    rw [hprod_rest, ← withDensity_indicator (MeasurableSet.univ.prod measurableSet_Iio)]
    congr 1
    ext ⟨q, ρ⟩
    by_cases h : ρ < 2 * R
    · have hmem : (q, ρ) ∈ (univ : Set ℝ) ×ˢ Iio (2 * R) := ⟨trivial, h⟩
      simp [w₁, h, hmem]
    · have hnmem : (q, ρ) ∉ (univ : Set ℝ) ×ˢ Iio (2 * R) := fun hm => h hm.2
      simp [w₁, h, hnmem]
  have hmap₂_eq : (volume : Measure E3).map T₂ = ν.withDensity (fun qr => ENNReal.ofReal (w₂ qr)) :=
    map_q_rho_volume_E3
  have hae_pos : ∀ᵐ qr ∂ν, 0 < qr.2 := by
    have h1 : ∀ᵐ ρ ∂volume.restrict (Ioi (0 : ℝ)), 0 < ρ := ae_restrict_mem measurableSet_Ioi
    exact MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1
  have hmw₁ : Measurable fun qr : ℝ × ℝ => ENNReal.ofReal (w₁ qr) :=
    ENNReal.measurable_ofReal.comp hw₁_meas
  have hmw₂ : Measurable fun qr : ℝ × ℝ => ENNReal.ofReal (w₂ qr) :=
    ENNReal.measurable_ofReal.comp hw₂_meas
  have hcomp₁ : g ∘ T₁ = fun p : ℝ × Sphere3 R =>
      yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) := by
    ext p; dsimp [g, T₁, cylDist, cylDistSq]; congr 2; ring
  have hcomp₂ : g ∘ T₂ = fun w : E3 => yukawaCubeCutoff η ‖w‖ := by
    ext w; dsimp [g, T₂]; rw [← norm_sq_eq_splitE3 w, Real.sqrt_sq (norm_nonneg w)]
  have hint_w₁ : Integrable (fun qr : ℝ × ℝ => w₁ qr * g qr) ν := by
    have hg1 : Integrable g (ν.withDensity fun qr => ENNReal.ofReal (w₁ qr)) := by
      rw [← hmap₁_eq, integrable_map_measure hg_meas.aestronglyMeasurable hT₁_meas.aemeasurable,
        hcomp₁]
      exact hbase.1
    rw [integrable_withDensity_iff hmw₁
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg1
    refine hg1.congr ?_
    filter_upwards [hae_pos] with qr hρ
    have hw₁_nn : 0 ≤ w₁ qr := by
      dsimp [w₁]; split_ifs <;> positivity
    simp [ENNReal.toReal_ofReal hw₁_nn, mul_comm]
  have hint_w₂ : Integrable (fun qr : ℝ × ℝ => w₂ qr * g qr) ν := by
    have hg2 : Integrable g (ν.withDensity fun qr => ENNReal.ofReal (w₂ qr)) := by
      rw [← hmap₂_eq, integrable_map_measure hg_meas.aestronglyMeasurable hT₂_meas.aemeasurable,
        hcomp₂]
      exact integrable_yukawaCubeCutoff_E3 hη
    rw [integrable_withDensity_iff hmw₂
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hg2
    refine hg2.congr ?_
    filter_upwards [hae_pos] with qr hρ
    have hw₂_nn : 0 ≤ w₂ qr := by dsimp [w₂]; positivity
    simp [ENNReal.toReal_ofReal hw₂_nn, mul_comm]
  have hint_eq₁ :
      (∫ p : ℝ × Sphere3 R, yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R) =
        ∫ qr : ℝ × ℝ, w₁ qr * g qr ∂ν := by
    have h1 : (∫ p : ℝ × Sphere3 R,
        yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R) =
        ∫ p : ℝ × Sphere3 R, g (T₁ p) ∂cylMeasure R :=
      integral_congr_ae (Filter.Eventually.of_forall (congrFun hcomp₁.symm))
    rw [h1, ← integral_map hT₁_meas.aemeasurable hg_meas.aestronglyMeasurable, hmap₁_eq,
      integral_withDensity_eq_integral_toReal_smul hmw₁
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with qr hρ
    have hw₁_nn : 0 ≤ w₁ qr := by dsimp [w₁]; split_ifs <;> positivity
    simp [ENNReal.toReal_ofReal hw₁_nn, smul_eq_mul]
  have hint_eq₂ :
      (∫ w : E3, yukawaCubeCutoff η ‖w‖) = ∫ qr : ℝ × ℝ, w₂ qr * g qr ∂ν := by
    have h2 : (∫ w : E3, yukawaCubeCutoff η ‖w‖) = ∫ w : E3, g (T₂ w) :=
      integral_congr_ae (Filter.Eventually.of_forall (congrFun hcomp₂.symm))
    rw [h2, ← integral_map hT₂_meas.aemeasurable hg_meas.aestronglyMeasurable, hmap₂_eq,
      integral_withDensity_eq_integral_toReal_smul hmw₂
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with qr hρ
    have hw₂_nn : 0 ≤ w₂ qr := by dsimp [w₂]; positivity
    simp [ENNReal.toReal_ofReal hw₂_nn, smul_eq_mul]
  let ψ : ℝ → ℝ := fun r => (r ^ 2 / (4 * R ^ 2)) * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3
  have hψ_meas : Measurable ψ := by dsimp [ψ]; fun_prop
  have hψ_int_E3 : Integrable (fun w : E3 => ψ ‖w‖) (volume : Measure E3) := by
    rw [integrable_radial_E3_iff ψ]
    have hmaj : IntegrableOn (fun r : ℝ => (1 / (256 * Real.pi ^ 3 * R ^ 2)) * Real.exp ((-2 : ℝ) * r))
        (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
    refine Integrable.mono' hmaj (((measurable_id.pow_const 2).mul hψ_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hψ_nn : 0 ≤ r ^ 2 * ψ r := by dsimp [ψ]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hψ_nn]
    change r ^ 2 * ((r ^ 2 / (4 * R ^ 2)) * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3) ≤ _
    have hr_le : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hexp_prod : Real.exp r * Real.exp (-r) ^ 3 = Real.exp ((-2 : ℝ) * r) := by
      have : r + (-r) + (-r) + (-r) = (-2 : ℝ) * r := by ring
      rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, this]
    have hrew : r ^ 2 * ((r ^ 2 / (4 * R ^ 2)) * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3) =
        (1 / (256 * Real.pi ^ 3 * R ^ 2)) * (r * Real.exp (-r) ^ 3) := by
      rw [div_pow]
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hr.ne', hR.ne', hpi]
      ring
    rw [hrew]
    calc
      (1 / (256 * Real.pi ^ 3 * R ^ 2)) * (r * Real.exp (-r) ^ 3)
        ≤ (1 / (256 * Real.pi ^ 3 * R ^ 2)) * (Real.exp r * Real.exp (-r) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le (by positivity))
            (by positivity)
      _ = (1 / (256 * Real.pi ^ 3 * R ^ 2)) * Real.exp ((-2 : ℝ) * r) := by rw [hexp_prod]
  let G : ℝ × ℝ → ℝ := fun qr => ψ (Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2))
  have hG_meas : Measurable G := hψ_meas.comp (by fun_prop)
  have hG_comp₂ : G ∘ T₂ = fun w : E3 => ψ ‖w‖ := by
    ext w; dsimp [G, T₂]; rw [← norm_sq_eq_splitE3 w, Real.sqrt_sq (norm_nonneg w)]
  have hint_G : Integrable (fun qr : ℝ × ℝ => w₂ qr * G qr) ν := by
    have hG2 : Integrable G (ν.withDensity fun qr => ENNReal.ofReal (w₂ qr)) := by
      rw [← hmap₂_eq, integrable_map_measure hG_meas.aestronglyMeasurable hT₂_meas.aemeasurable,
        hG_comp₂]
      exact hψ_int_E3
    rw [integrable_withDensity_iff hmw₂
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hG2
    refine hG2.congr ?_
    filter_upwards [hae_pos] with qr hρ
    have hw₂_nn : 0 ≤ w₂ qr := by dsimp [w₂]; positivity
    simp [ENNReal.toReal_ofReal hw₂_nn, mul_comm]
  have hint_G_eq : (∫ qr : ℝ × ℝ, w₂ qr * G qr ∂ν) = ∫ w : E3, ψ ‖w‖ := by
    symm
    have hG2_eq : (∫ w : E3, ψ ‖w‖) = ∫ w : E3, G (T₂ w) :=
      integral_congr_ae (Filter.Eventually.of_forall (congrFun hG_comp₂.symm))
    rw [hG2_eq, ← integral_map hT₂_meas.aemeasurable hG_meas.aestronglyMeasurable, hmap₂_eq,
      integral_withDensity_eq_integral_toReal_smul hmw₂
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with qr hρ
    have hw₂_nn : 0 ≤ w₂ qr := by dsimp [w₂]; positivity
    simp [ENNReal.toReal_ofReal hw₂_nn, smul_eq_mul]
  rw [hint_eq₂, hint_eq₁, ← integral_sub hint_w₂ hint_w₁]
  have hdiff_le :
      (∫ qr : ℝ × ℝ, (w₂ qr * g qr - w₁ qr * g qr) ∂ν) ≤ ∫ qr : ℝ × ℝ, w₂ qr * G qr ∂ν := by
    refine integral_mono_ae (hint_w₂.sub hint_w₁) hint_G ?_
    filter_upwards [hae_pos] with qr hρ
    have hr_sq : Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2) ^ 2 = qr.1 ^ 2 + qr.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hw_diff : w₂ qr - w₁ qr ≤ w₂ qr * ((qr.1 ^ 2 + qr.2 ^ 2) / (4 * R ^ 2)) := by
      dsimp [w₂, w₁]
      split_ifs with hlt
      · have h1 := (one_sub_inv_sqrt_one_add_bounds (by positivity : 0 ≤ qr.1 ^ 2 / (4 * R ^ 2))).2
        have hrew : 2 * Real.pi * qr.2 -
            2 * Real.pi * qr.2 / Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)) =
              (2 * Real.pi * qr.2) * (1 - (Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)))⁻¹) := by
          ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          1 - (Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)))⁻¹
            ≤ (qr.1 ^ 2 / (4 * R ^ 2)) / 2 := h1
          _ ≤ (qr.1 ^ 2 + qr.2 ^ 2) / (4 * R ^ 2) := by
            have : qr.1 ^ 2 / 2 ≤ qr.1 ^ 2 + qr.2 ^ 2 := by nlinarith [sq_nonneg qr.1, sq_nonneg qr.2]
            calc
              (qr.1 ^ 2 / (4 * R ^ 2)) / 2 = (qr.1 ^ 2 / 2) / (4 * R ^ 2) := by ring
              _ ≤ (qr.1 ^ 2 + qr.2 ^ 2) / (4 * R ^ 2) :=
                div_le_div_of_nonneg_right this (by positivity)
      · push Not at hlt
        rw [sub_zero]
        have h1 : 1 ≤ (qr.1 ^ 2 + qr.2 ^ 2) / (4 * R ^ 2) := by
          rw [one_le_div (by positivity)]
          nlinarith [sq_nonneg qr.1]
        exact le_mul_of_one_le_right (by positivity) h1
    have hg_le : g qr ≤ (Real.exp (-Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2)) /
        (4 * Real.pi * Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2))) ^ 3 := by
      dsimp [g, yukawaCubeCutoff]
      split_ifs with h
      · exact le_rfl
      · have hr_pos : 0 < Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        positivity
    have hg_nn : 0 ≤ g qr := yukawaCubeCutoff_nonneg hη _
    calc
      w₂ qr * g qr - w₁ qr * g qr = (w₂ qr - w₁ qr) * g qr := by ring
      _ ≤ (w₂ qr * ((qr.1 ^ 2 + qr.2 ^ 2) / (4 * R ^ 2))) * g qr :=
          mul_le_mul_of_nonneg_right hw_diff hg_nn
      _ ≤ (w₂ qr * ((qr.1 ^ 2 + qr.2 ^ 2) / (4 * R ^ 2))) *
            (Real.exp (-Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2)) /
              (4 * Real.pi * Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2))) ^ 3 :=
          mul_le_mul_of_nonneg_left hg_le (by dsimp [w₂]; positivity)
      _ = w₂ qr * G qr := by
          dsimp [G, ψ]
          rw [hr_sq]
          ring
  refine hdiff_le.trans ?_
  rw [hint_G_eq, integral_radial_E3 ψ]
  have hmaj_int :
      IntegrableOn (fun r : ℝ => (1 / (256 * Real.pi ^ 3 * R ^ 2)) * Real.exp ((-2 : ℝ) * r))
        (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
  have hle_int :
      (∫ r in Ioi (0 : ℝ), r ^ 2 * ψ r) ≤
        ∫ r in Ioi (0 : ℝ), (1 / (256 * Real.pi ^ 3 * R ^ 2)) * Real.exp ((-2 : ℝ) * r) := by
    refine setIntegral_mono_on ((integrable_radial_E3_iff ψ).mp hψ_int_E3) hmaj_int
      measurableSet_Ioi fun r (hr : 0 < r) => ?_
    change r ^ 2 * ((r ^ 2 / (4 * R ^ 2)) * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3) ≤ _
    have hr_le : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hexp_prod : Real.exp r * Real.exp (-r) ^ 3 = Real.exp ((-2 : ℝ) * r) := by
      have : r + (-r) + (-r) + (-r) = (-2 : ℝ) * r := by ring
      rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add, this]
    have hrew : r ^ 2 * ((r ^ 2 / (4 * R ^ 2)) * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3) =
        (1 / (256 * Real.pi ^ 3 * R ^ 2)) * (r * Real.exp (-r) ^ 3) := by
      rw [div_pow]
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hr.ne', hR.ne', hpi]
      ring
    rw [hrew]
    calc
      (1 / (256 * Real.pi ^ 3 * R ^ 2)) * (r * Real.exp (-r) ^ 3)
        ≤ (1 / (256 * Real.pi ^ 3 * R ^ 2)) * (Real.exp r * Real.exp (-r) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le (by positivity))
            (by positivity)
      _ = (1 / (256 * Real.pi ^ 3 * R ^ 2)) * Real.exp ((-2 : ℝ) * r) := by rw [hexp_prod]
  calc
    4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * ψ r
      ≤ 4 * Real.pi *
          ∫ r in Ioi (0 : ℝ), (1 / (256 * Real.pi ^ 3 * R ^ 2)) * Real.exp ((-2 : ℝ) * r) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = 1 / (128 * Real.pi ^ 2 * R ^ 2) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hR.ne', hpi]
        ring

end Ordered.FiniteParts
