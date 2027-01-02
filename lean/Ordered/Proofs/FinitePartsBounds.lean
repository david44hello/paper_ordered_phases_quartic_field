-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Ordered.Proofs.FinitePartsLog
public import Ordered.Proofs.FinitePartsCylinder
public import Ordered.Proofs.FinitePartsQRho

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

theorem pFactor_three_halves_mul_cube (R τ w : ℝ) :
    (pFactor R τ) ^ ((3 : ℝ) / 2) * w ^ 3 = (Real.sqrt (pFactor R τ) * w) ^ 3 := by
  have hp : 0 < pFactor R τ := Real.exp_pos _
  have h1 : (pFactor R τ) ^ ((3 : ℝ) / 2) = (Real.sqrt (pFactor R τ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hp.le]
    norm_num
  rw [h1, mul_pow]

/-- In `(q, ρ)` coordinates, the physical cylinder measure is dominated by 3D Euclidean volume. -/
theorem map_q_rho_cylMeasure_le_volume_E3 {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    (cylMeasure R).map
        (fun p : ℝ × Sphere3 R => (2 * R * Real.sinh (p.1 / (2 * R)), ‖(x : E3) - (p.2 : E3)‖)) ≤
      (volume : Measure E3).map (fun w : E3 => ((splitE3 w).1, ‖(splitE3 w).2‖)) := by
  rw [map_q_rho_cylMeasure hR x, map_q_rho_volume_E3, Measure.le_iff]
  intro s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  have hfn :
      (∫⁻ qr in s,
          ENNReal.ofReal (2 * Real.pi * qr.2 / Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)))
          ∂volume.prod (volume.restrict (Ioo (0 : ℝ) (2 * R)))) ≤
        ∫⁻ qr in s,
          ENNReal.ofReal (2 * Real.pi * qr.2)
          ∂volume.prod (volume.restrict (Ioo (0 : ℝ) (2 * R))) := by
    refine lintegral_mono fun qr => ?_
    by_cases hρ : 0 ≤ qr.2
    · apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)) :=
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)) :=
            Real.sqrt_le_sqrt (by linarith [show 0 ≤ qr.1 ^ 2 / (4 * R ^ 2) by positivity])
      exact div_le_self (by positivity) h1
    · push Not at hρ
      have hnum : 2 * Real.pi * qr.2 ≤ 0 := by nlinarith [Real.pi_pos]
      have hdiv : 2 * Real.pi * qr.2 / Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (Real.sqrt_nonneg _)
      rw [ENNReal.ofReal_of_nonpos hdiv, ENNReal.ofReal_of_nonpos hnum]
  have hmeas_le :
      (volume.prod (volume.restrict (Ioo (0 : ℝ) (2 * R)))).restrict s ≤
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))).restrict s :=
    Measure.restrict_mono Subset.rfl
      (Measure.prod_mono le_rfl (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
  exact hfn.trans (lintegral_mono' hmeas_le le_rfl)

/-- Any nonnegative radial function integrable on `ℝ^3` is integrable in `D` on `ℝ × S_R^2`,
with cylinder integral bounded by its 3D Euclidean integral. -/
theorem integrable_and_integral_cylDist_le_radial {R : ℝ} (hR : 0 < R) (x : Sphere3 R)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ r ≥ 0, 0 ≤ φ r)
    (hφ_int : Integrable (fun w : E3 => φ ‖w‖) (volume : Measure E3)) :
    Integrable (fun p : ℝ × Sphere3 R => φ (cylDist R p.1 (x : E3) (p.2 : E3))) (cylMeasure R) ∧
      (∫ p : ℝ × Sphere3 R, φ (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R) ≤
        ∫ w : E3, φ ‖w‖ := by
  let g : ℝ × ℝ → ℝ := fun qr => φ (Real.sqrt (qr.1 ^ 2 + qr.2 ^ 2))
  have hg_meas : Measurable g := hφ_meas.comp (by fun_prop)
  let T₁ : ℝ × Sphere3 R → ℝ × ℝ :=
    fun p => (2 * R * Real.sinh (p.1 / (2 * R)), ‖(x : E3) - (p.2 : E3)‖)
  let T₂ : E3 → ℝ × ℝ := fun w => ((splitE3 w).1, ‖(splitE3 w).2‖)
  have hT₁_meas : Measurable T₁ :=
    Measurable.prodMk (by fun_prop)
      (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm).measurable)
  have hT₂_meas : Measurable T₂ :=
    Measurable.prodMk (measurable_fst.comp splitE3.measurable)
      (continuous_norm.measurable.comp (measurable_snd.comp splitE3.measurable))
  have hcomp₁ : g ∘ T₁ = fun p : ℝ × Sphere3 R => φ (cylDist R p.1 (x : E3) (p.2 : E3)) := by
    ext p
    dsimp [g, T₁, cylDist, cylDistSq]
    congr 2
    ring
  have hcomp₂ : g ∘ T₂ = fun w : E3 => φ ‖w‖ := by
    ext w
    dsimp [g, T₂]
    rw [← norm_sq_eq_splitE3 w, Real.sqrt_sq (norm_nonneg w)]
  have hg_int₂ : Integrable g ((volume : Measure E3).map T₂) := by
    rw [integrable_map_measure hg_meas.aestronglyMeasurable hT₂_meas.aemeasurable, hcomp₂]
    exact hφ_int
  have hle_meas : (cylMeasure R).map T₁ ≤ (volume : Measure E3).map T₂ :=
    map_q_rho_cylMeasure_le_volume_E3 hR x
  have hg_int₁ : Integrable g ((cylMeasure R).map T₁) :=
    hg_int₂.mono_measure hle_meas
  have hint_cyl :
      Integrable (fun p : ℝ × Sphere3 R => φ (cylDist R p.1 (x : E3) (p.2 : E3)))
        (cylMeasure R) := by
    rw [← hcomp₁]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hT₁_meas.aemeasurable).mp hg_int₁
  refine ⟨hint_cyl, ?_⟩
  have hg_nn : ∀ qr : ℝ × ℝ, 0 ≤ g qr := fun qr => hφ_nn _ (Real.sqrt_nonneg _)
  calc
    (∫ p : ℝ × Sphere3 R, φ (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R)
      = ∫ qr : ℝ × ℝ, g qr ∂((cylMeasure R).map T₁) := by
        rw [integral_map hT₁_meas.aemeasurable hg_meas.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall (congrFun hcomp₁.symm))
    _ ≤ ∫ qr : ℝ × ℝ, g qr ∂((volume : Measure E3).map T₂) :=
        integral_mono_measure hle_meas (Filter.Eventually.of_forall hg_nn) hg_int₂
    _ = ∫ w : E3, φ ‖w‖ := by
        rw [integral_map hT₂_meas.aemeasurable hg_meas.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall (congrFun hcomp₂))

/-- Uniform `L^2` bound `‖U‖_2^2 ≤ 1 / (8 π)` on `ℝ × S_R^2`. -/
theorem ukernel_sq_integrable_and_le {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    Integrable (fun p : ℝ × Sphere3 R => UKernel R p.1 (x : E3) (p.2 : E3) ^ 2) (cylMeasure R) ∧
      (∫ p : ℝ × Sphere3 R, UKernel R p.1 (x : E3) (p.2 : E3) ^ 2 ∂cylMeasure R) ≤
        1 / (8 * Real.pi) := by
  let φ : ℝ → ℝ := fun r => (Real.exp (-r) / (4 * Real.pi * r)) ^ 2
  have hφ_meas : Measurable φ := by dsimp [φ]; fun_prop
  have hφ_nn : ∀ r ≥ 0, 0 ≤ φ r := fun r _ => sq_nonneg _
  have hφ_int : Integrable (fun w : E3 => φ ‖w‖) (volume : Measure E3) := by
    rw [integrable_radial_E3_iff φ]
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (1 / (16 * Real.pi ^ 2)))
      (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    dsimp [φ]
    have h1 : Real.exp (-r) ^ 2 = Real.exp ((-2 : ℝ) * r) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    rw [div_pow, h1]
    field_simp [hr.ne', hpi]
    ring
  have hmain := integrable_and_integral_cylDist_le_radial hR x hφ_meas hφ_nn hφ_int
  have heval : (∫ w : E3, φ ‖w‖) = 1 / (8 * Real.pi) := by
    rw [integral_radial_E3 φ]
    have hcongr :
        (∫ r in Ioi (0 : ℝ), r ^ 2 * φ r) =
          (1 / (16 * Real.pi ^ 2)) * ∫ r in Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * r) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      dsimp [φ]
      have h1 : Real.exp (-r) ^ 2 = Real.exp ((-2 : ℝ) * r) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      rw [div_pow, h1]
      field_simp [hr.ne', hpi]
      ring
    rw [hcongr, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  refine ⟨hmain.1, hmain.2.trans_eq heval⟩

/-- Uniform `L^2` bound `‖F‖_2^2 ≤ 1 / (π R^4)` for the PDE error `F` on `ℝ × S_R^2`. -/
theorem ferror_sq_integrable_and_le {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    Integrable (fun p : ℝ × Sphere3 R => FError R p.1 (x : E3) (p.2 : E3) ^ 2) (cylMeasure R) ∧
      (∫ p : ℝ × Sphere3 R, FError R p.1 (x : E3) (p.2 : E3) ^ 2 ∂cylMeasure R) ≤
        1 / (Real.pi * R ^ 4) := by
  let φ : ℝ → ℝ := fun r =>
    ((1 + r + r ^ 2) / (4 * R ^ 2) * (Real.exp (-r) / (4 * Real.pi * r))) ^ 2
  have hφ_meas : Measurable φ := by dsimp [φ]; fun_prop
  have hφ_nn : ∀ r ≥ 0, 0 ≤ φ r := fun r _ => sq_nonneg _
  have hpoly_le : ∀ r : ℝ, 0 ≤ r → 1 + r + r ^ 2 ≤ 8 * Real.exp (r / 2) := by
    intro r hr
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r / 2) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hφ_int : Integrable (fun w : E3 => φ ‖w‖) (volume : Measure E3) := by
    rw [integrable_radial_E3_iff φ]
    have hmaj : IntegrableOn (fun r : ℝ => (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r))
        (Ioi (0 : ℝ)) := by
      have hexp : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by norm_num) 0
      have hfun : (fun r : ℝ => (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r)) =
          fun r : ℝ => (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp ((-1 : ℝ) * r) := by
        ext r; ring_nf
      rw [hfun]
      exact hexp.const_mul (4 / (16 * Real.pi ^ 2 * R ^ 4))
    refine Integrable.mono' hmaj
      (((measurable_id.pow_const 2).mul hφ_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hnn_val : 0 ≤ r ^ 2 * φ r := mul_nonneg (sq_nonneg r) (hφ_nn r hr.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_val]
    change r ^ 2 * ((1 + r + r ^ 2) / (4 * R ^ 2) * (Real.exp (-r) / (4 * Real.pi * r))) ^ 2 ≤ _
    have hp := hpoly_le r hr.le
    have hp_sq : (1 + r + r ^ 2) ^ 2 ≤ 64 * Real.exp r := by
      have h1 : (1 + r + r ^ 2) ^ 2 ≤ (8 * Real.exp (r / 2)) ^ 2 := by
        nlinarith [show 0 ≤ 1 + r + r ^ 2 by positivity]
      have h2 : (8 * Real.exp (r / 2)) ^ 2 = 64 * Real.exp r := by
        rw [mul_pow, sq (Real.exp (r / 2)), ← Real.exp_add, add_halves]
        ring
      linarith
    have hexp2 : Real.exp (-r) ^ 2 = Real.exp (-r) * Real.exp (-r) := sq _
    have hexp_cancel : Real.exp r * Real.exp (-r) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrew :
        r ^ 2 * ((1 + r + r ^ 2) / (4 * R ^ 2) * (Real.exp (-r) / (4 * Real.pi * r))) ^ 2 =
          (1 + r + r ^ 2) ^ 2 * (Real.exp (-r) ^ 2 / (256 * Real.pi ^ 2 * R ^ 4)) := by
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hr.ne', hR.ne', hpi]
      ring
    rw [hrew]
    calc
      (1 + r + r ^ 2) ^ 2 * (Real.exp (-r) ^ 2 / (256 * Real.pi ^ 2 * R ^ 4))
        ≤ (64 * Real.exp r) * (Real.exp (-r) ^ 2 / (256 * Real.pi ^ 2 * R ^ 4)) :=
          mul_le_mul_of_nonneg_right hp_sq (by positivity)
      _ = (4 / (16 * Real.pi ^ 2 * R ^ 4)) * ((Real.exp r * Real.exp (-r)) * Real.exp (-r)) := by
          rw [hexp2]; ring
      _ = (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r) := by rw [hexp_cancel, one_mul]
  have hmain := integrable_and_integral_cylDist_le_radial hR x hφ_meas hφ_nn hφ_int
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × Sphere3 R => FError R p.1 (x : E3) (p.2 : E3) ^ 2) (cylMeasure R) := by
    have hm1 : Measurable fun p : ℝ × Sphere3 R => cylDist R p.1 (x : E3) (p.2 : E3) := by
      unfold cylDist cylDistSq
      exact Real.continuous_sqrt.measurable.comp
        ((by fun_prop : Measurable fun p : ℝ × Sphere3 R =>
          4 * R ^ 2 * Real.sinh (p.1 / (2 * R)) ^ 2).add
          (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.pow 2).measurable))
    have hm2 : Measurable fun p : ℝ × Sphere3 R => inner ℝ (x : E3) (p.2 : E3) / R ^ 2 :=
      (((Continuous.inner continuous_const
        (continuous_subtypeVal.comp continuous_snd)).div_const (R ^ 2)).measurable)
    have hmU : Measurable fun p : ℝ × Sphere3 R => UKernel R p.1 (x : E3) (p.2 : E3) := by
      unfold UKernel
      exact ((Real.continuous_exp.comp continuous_neg).measurable.comp hm1).div
        (hm1.const_mul (4 * Real.pi))
    have hmA : Measurable fun p : ℝ × Sphere3 R => AFactor R p.1 (inner ℝ (x : E3) (p.2 : E3) / R ^ 2) := by
      unfold AFactor
      exact (((by fun_prop : Measurable fun p : ℝ × Sphere3 R => Real.cosh (p.1 / R)).add hm2).div_const 2)
    have hmF : Measurable fun p : ℝ × Sphere3 R => FError R p.1 (x : E3) (p.2 : E3) := by
      unfold FError
      exact ((measurable_const.sub hmA).sub ((hm1.const_add 1).div_const (4 * R ^ 2))).mul hmU
    exact (hmF.pow_const 2).aestronglyMeasurable
  have hF_le : ∀ p : ℝ × Sphere3 R,
      FError R p.1 (x : E3) (p.2 : E3) ^ 2 ≤ φ (cylDist R p.1 (x : E3) (p.2 : E3)) := by
    intro p
    have hxR : ‖(x : E3)‖ = R := mem_sphere_zero_iff_norm.mp x.2
    have hyR : ‖(p.2 : E3)‖ = R := mem_sphere_zero_iff_norm.mp p.2.2
    have habs := abs_FError_le (τ := p.1) hR hxR hyR
    have hnn : 0 ≤ (1 + cylDist R p.1 (x : E3) (p.2 : E3) + cylDist R p.1 (x : E3) (p.2 : E3) ^ 2) /
        (4 * R ^ 2) * UKernel R p.1 (x : E3) (p.2 : E3) := by
      unfold UKernel
      have : 0 ≤ cylDist R p.1 (x : E3) (p.2 : E3) := cylDist_nonneg _ _ _ _
      positivity
    dsimp only [φ, UKernel] at habs hnn ⊢
    nlinarith [abs_le.mp habs, hnn]
  have hF_int :
      Integrable (fun p : ℝ × Sphere3 R => FError R p.1 (x : E3) (p.2 : E3) ^ 2) (cylMeasure R) :=
    Integrable.mono' hmain.1 hF_meas
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hF_le p)
  refine ⟨hF_int, ?_⟩
  have hint_phi_le : (∫ w : E3, φ ‖w‖) ≤ 1 / (Real.pi * R ^ 4) := by
    rw [integral_radial_E3 φ]
    have hmaj_int : IntegrableOn (fun r : ℝ => (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r))
        (Ioi (0 : ℝ)) := by
      have hexp : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by norm_num) 0
      have hfun : (fun r : ℝ => (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r)) =
          fun r : ℝ => (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp ((-1 : ℝ) * r) := by
        ext r; ring_nf
      rw [hfun]
      exact hexp.const_mul (4 / (16 * Real.pi ^ 2 * R ^ 4))
    have hle_int :
        (∫ r in Ioi (0 : ℝ), r ^ 2 * φ r) ≤
          ∫ r in Ioi (0 : ℝ), (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r) := by
      refine setIntegral_mono_on ((integrable_radial_E3_iff φ).mp hφ_int) hmaj_int
        measurableSet_Ioi fun r (hr : 0 < r) => ?_
      dsimp [φ]
      have hp := hpoly_le r hr.le
      have hp_sq : (1 + r + r ^ 2) ^ 2 ≤ 64 * Real.exp r := by
        have h1 : (1 + r + r ^ 2) ^ 2 ≤ (8 * Real.exp (r / 2)) ^ 2 := by
          nlinarith [show 0 ≤ 1 + r + r ^ 2 by positivity]
        have h2 : (8 * Real.exp (r / 2)) ^ 2 = 64 * Real.exp r := by
          rw [mul_pow, sq (Real.exp (r / 2)), ← Real.exp_add, add_halves]
          ring
        linarith
      have hexp_cancel : Real.exp r * Real.exp (-r) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrew :
          r ^ 2 * ((1 + r + r ^ 2) / (4 * R ^ 2) * (Real.exp (-r) / (4 * Real.pi * r))) ^ 2 =
            (1 + r + r ^ 2) ^ 2 * (Real.exp (-r) ^ 2 / (256 * Real.pi ^ 2 * R ^ 4)) := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hr.ne', hR.ne', hpi]
        ring
      rw [hrew]
      calc
        (1 + r + r ^ 2) ^ 2 * (Real.exp (-r) ^ 2 / (256 * Real.pi ^ 2 * R ^ 4))
          ≤ (64 * Real.exp r) * (Real.exp (-r) ^ 2 / (256 * Real.pi ^ 2 * R ^ 4)) :=
            mul_le_mul_of_nonneg_right hp_sq (by positivity)
        _ = (4 / (16 * Real.pi ^ 2 * R ^ 4)) * ((Real.exp r * Real.exp (-r)) * Real.exp (-r)) := by
            rw [sq (Real.exp (-r))]; ring
        _ = (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r) := by rw [hexp_cancel, one_mul]
    calc
      4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * φ r
        ≤ 4 * Real.pi * ∫ r in Ioi (0 : ℝ), (4 / (16 * Real.pi ^ 2 * R ^ 4)) * Real.exp (-r) :=
          mul_le_mul_of_nonneg_left hle_int (by positivity)
      _ = 1 / (Real.pi * R ^ 4) := by
          rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp [hR.ne', hpi]
          ring
  exact (integral_mono hF_int hmain.1 hF_le).trans (hmain.2.trans hint_phi_le)

end Ordered.FiniteParts
