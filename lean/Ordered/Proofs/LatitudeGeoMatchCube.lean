-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoMatchImages
public import Ordered.Proofs.CylinderPhysical

/-! The cubic finite part on the whole cylinder is one period of the subtracted cubes plus the Euclidean cube outside the annulus. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open FiniteParts (Sphere3 cylMeasure pFactor cylDist EKernel cylCubicFinitePart)
open FiniteParts.Flux (Cyl Resolution turn recenter preserves unfold_time)
open Curvature (yukawaG)

variable (P : Physical)

/-- The Euclidean distance on the ray coordinates in terms of the relative time. -/
theorem ray_dist (c q : Cyl P.R) : ‖ray P.R c - ray P.R q‖ =
    exp (c.1/P.R) * √(pFactor P.R (q.1-c.1)) * cylDist P.R (q.1-c.1) (c.2:E) (q.2:E) := by
  have h := FiniteParts.euclidean_dist_scaled_eq P.radius_pos (exp_pos (c.1/P.R)).le (q.1-c.1)
    (mem_sphere_zero_iff_norm.mp c.2.2) (mem_sphere_zero_iff_norm.mp q.2.2)
  rw [← h,norm_sub_rev,smul_smul,pFactor,← exp_add,← add_div,add_sub_cancel]
  rfl

theorem kernel_dilated (p τ : ℝ) (x y : E) :
    EKernel P.R p τ x y = dilated p (pFactor P.R τ) (cylDist P.R τ x y) := by
  simp only [EKernel,dilated,neg_mul]

theorem ray_cube (c q : Cyl P.R) : pFactor P.R q.1 ^ 3 * yukawaG ‖ray P.R c - ray P.R q‖ ^ 3 =
    pFactor P.R (q.1-c.1) ^ ((3:ℝ)/2) *
      EKernel P.R (exp (c.1/P.R)) (q.1-c.1) (c.2:E) (q.2:E) ^ 3 := by
  have h := volume_cube (exp_pos (c.1/P.R)) (exp_pos ((q.1-c.1)/P.R))
    (cylDist P.R (q.1-c.1) (c.2:E) (q.2:E))
  rw [← exp_add,← add_div,add_sub_cancel] at h
  rw [P.ray_dist,FiniteParts.pFactor_three_halves_mul_cube,P.kernel_dilated,mul_pow (√_)]
  exact h

variable (K : Resolution P.R)

theorem finite_cube (hJ : P.J₁ = K.J) (c : Cyl P.R) :
    Integrable (fun q => pFactor P.R q.1 ^ 3 * yukawaG ‖ray P.R c - ray P.R q‖ ^ 3 - K.C c q ^ 3)
      (cylMeasure P.R) ∧
    (∫ q, (pFactor P.R q.1 ^ 3 * yukawaG ‖ray P.R c - ray P.R q‖ ^ 3 - K.C c q ^ 3)
      ∂cylMeasure P.R) = P.J (exp (c.1/P.R)) := by
  let Φ := fun q : Cyl P.R => pFactor P.R q.1 ^ ((3:ℝ)/2) *
    EKernel P.R (exp (c.1/P.R)) q.1 (c.2:E) (q.2:E) ^ 3 - K.physical.green.kernel (0,c.2) q ^ 3
  have he : (fun q => pFactor P.R q.1 ^ 3 * yukawaG ‖ray P.R c - ray P.R q‖ ^ 3 - K.C c q ^ 3) =
      fun q => Φ (recenter c q) := by
    funext q
    rw [P.ray_cube,K.stationary c q,sub_eq_add_neg q.1]
    rfl
  have hp := exp_pos (c.1/P.R)
  rw [he]
  refine ⟨(preserves c).integrable_comp_of_integrable
    (FiniteParts.fp_main_cubic_integrable K.radius K.physical.green c.2 hp),?_⟩
  rw [(preserves c).integral_comp' Φ]
  change cylCubicFinitePart P.R K.physical.green c.2 (exp (c.1/P.R)) = _
  rw [FiniteParts.fp_main_cubic_shift K.radius K.physical.green c.2 hp,
    (FiniteParts.fp_main_basepoint_indep K.radius K.physical.green c.2 K.north 1).2,J,hJ]
  rfl

theorem shell_meas : MeasurableSet P.shell := measurable_norm measurableSet_Icc

theorem yukawa_meas : Measurable yukawaG := by unfold yukawaG; fun_prop

/-- The Euclidean cube is integrable off the annulus. -/
theorem tail_integrable {c : Cyl P.R} (h₀ : 0 < c.1) (h₁ : c.1 < P.period/2) :
    Integrable (P.shellᶜ.indicator (fun z => yukawaG ‖ray P.R c - z‖ ^ 3)) volume := by
  have hr := P.radius_pos
  have hc : P.R < ‖ray P.R c‖ ∧ ‖ray P.R c‖ < 5*P.R := by
    rw [ray_norm,mul_comm 5]
    refine ⟨lt_mul_of_one_lt_right hr (one_lt_exp_iff.mpr (by positivity)),
      mul_lt_mul_of_pos_left ?_ hr⟩
    rw [← lt_log_iff_exp_lt (by norm_num),div_lt_iff₀ hr]
    unfold period at h₁
    linarith
  let δ := min (‖ray P.R c‖ - P.R) (5*P.R - ‖ray P.R c‖)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hm : Measurable (fun z : E => yukawaG ‖ray P.R c - z‖ ^ 3) :=
    (yukawa_meas.comp (measurable_const.sub measurable_id).norm).pow_const 3
  refine ((FiniteParts.integrable_yukawaCubeCutoff_E3 hδ).comp_sub_right (ray P.R c)).mono'
    (hm.indicator P.shell_meas.compl).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ P.shell
  · rw [indicator_of_notMem (not_not.mpr hz),norm_zero]
    exact FiniteParts.yukawaCubeCutoff_nonneg hδ _
  · have hd : δ ≤ ‖z - ray P.R c‖ := by
      by_contra! hd
      have h₂ := lt_min_iff.mp hd
      have h₃ := abs_le.mp (abs_norm_sub_norm_le z (ray P.R c))
      exact hz ⟨by linarith [h₃.1],by linarith [h₃.2]⟩
    rw [indicator_of_mem (show z ∈ P.shellᶜ from hz),FiniteParts.yukawaCubeCutoff,ite_eq_left hd,
      norm_sub_rev,Real.norm_of_nonneg (by unfold yukawaG; positivity)]
    rfl

/-- One period of the difference of the cubes. The Euclidean cube is on the first arc only. -/
def cubeGap (c q : Cyl P.R) : ℝ :=
  (if P.period/2 < q.1 then 0 else pFactor P.R q.1 ^ 3 * yukawaG ‖ray P.R c - ray P.R q‖ ^ 3) -
    ∑' m : ℤ, K.C c (q.1 + m*P.period,q.2) ^ 3

theorem balance (hJ : P.J₁ = K.J) {c : Cyl P.R} (h₀ : 0 < c.1) (h₁ : c.1 < P.period/2) :
    IntegrableOn (P.cubeGap K c) P.box (cylMeasure P.R) ∧
    (∫ q in P.box, P.cubeGap K c q ∂cylMeasure P.R) =
      P.J (exp (c.1/P.R)) - ∫ z in P.shellᶜ, yukawaG ‖ray P.R c - z‖ ^ 3 := by
  have hr := P.radius_pos
  have hT := P.period_pos
  let A := fun q : Cyl P.R => pFactor P.R q.1 ^ 3 * yukawaG ‖ray P.R c - ray P.R q‖ ^ 3
  let G := fun q : Cyl P.R => K.C c q ^ 3
  let N : Set (Cyl P.R) := Icc 0 (P.period/2) ×ˢ univ
  have hN : MeasurableSet N := measurableSet_Icc.prod .univ
  obtain ⟨hi,hv⟩ := P.finite_cube K hJ c
  have ha : (fun q => pFactor P.R q.1 ^ 3 *
      P.shellᶜ.indicator (fun z => yukawaG ‖ray P.R c - z‖ ^ 3) (pFactor P.R q.1 • (q.2:E))) =
      Nᶜ.indicator A := by
    funext q
    have hs := P.shell_ray q
    change pFactor P.R q.1 ^ 3 * P.shellᶜ.indicator _ (ray P.R q) = _
    by_cases hq : q ∈ N
    · rw [indicator_of_notMem (not_not.mpr (hs.mpr hq.1)),mul_zero,
        indicator_of_notMem (not_not.mpr hq)]
    · rw [indicator_of_mem (show ray P.R q ∈ P.shellᶜ from fun h => hq ⟨hs.mp h,trivial⟩),
        indicator_of_mem (show q ∈ Nᶜ from hq)]
  have hA : IntegrableOn A Nᶜ (cylMeasure P.R) := by
    rw [← integrable_indicator_iff hN.compl,← ha,
      FiniteParts.integrable_cylinder_to_euclidean_iff hr]
    exact P.tail_integrable h₀ h₁
  have hAv : (∫ q in Nᶜ, A q ∂cylMeasure P.R) = ∫ z in P.shellᶜ, yukawaG ‖ray P.R c - z‖ ^ 3 := by
    rw [← integral_indicator hN.compl,← ha,FiniteParts.integral_cylinder_to_euclidean hr,
      integral_indicator P.shell_meas.compl]
  have hG : IntegrableOn G Nᶜ (cylMeasure P.R) :=
    (hA.sub hi.integrableOn).congr (ae_of_all _ fun q => sub_sub_cancel (A q) (G q))
  obtain ⟨hs,hsi,hsv⟩ := unfold_time hT ((integrable_indicator_iff hN.compl).mpr hG)
  change IntegrableOn _ P.box _ at hsi
  change (∫ q in P.box, _ ∂_) = _ at hsv
  have he : ∀ᵐ q ∂(cylMeasure P.R).restrict P.box, P.cubeGap K c q =
      N.indicator (fun q => A q - G q) q - ∑' m, Nᶜ.indicator G (turn P.period m q) := by
    filter_upwards [hs,ae_restrict_mem P.box_meas] with q hq hb
    have hb' : q.1 ∈ Ico 0 P.period := hb.1
    have hout (m : ℤ) (hm : m ≠ 0) : turn P.period m q ∈ Nᶜ := by
      rintro ⟨⟨h₂,h₃⟩,-⟩
      change 0 ≤ q.1 + m*P.period at h₂
      change q.1 + m*P.period ≤ P.period/2 at h₃
      rcases lt_or_gt_of_ne hm with h | h
      · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [hb'.2]
      · have : (1:ℝ) ≤ m := by exact_mod_cast h
        nlinarith [hb'.1]
    have hz : turn P.period 0 q = q := by simp [turn]
    by_cases hn : q ∈ N
    · have h₀ (m : ℤ) : G (turn P.period m q) =
          Nᶜ.indicator G (turn P.period m q) + if m = 0 then G q else 0 := by
        by_cases hm : m = 0
        · rw [hm,hz,indicator_of_notMem (not_not.mpr hn),ite_eq_left rfl,zero_add]
        · rw [indicator_of_mem (hout m hm),ite_eq_right hm,add_zero]
      have hsum : ∑' m, G (turn P.period m q) =
          (∑' m, Nᶜ.indicator G (turn P.period m q)) + G q := by
        simp_rw [h₀]
        rw [hq.tsum_add (hasSum_ite_eq 0 (G q)).summable,tsum_ite_eq]
      rw [indicator_of_mem hn,cubeGap,ite_eq_right (not_lt.mpr hn.1.2)]
      change A q - ∑' m, G (turn P.period m q) = _
      rw [hsum]
      ring
    · have hlt : P.period/2 < q.1 := by
        by_contra! h
        exact hn ⟨⟨hb'.1,h⟩,trivial⟩
      have h₀ (m : ℤ) : Nᶜ.indicator G (turn P.period m q) = G (turn P.period m q) := by
        by_cases hm : m = 0
        · rw [hm,hz,indicator_of_mem (show q ∈ Nᶜ from hn)]
        · rw [indicator_of_mem (hout m hm)]
      rw [indicator_of_notMem hn,cubeGap,ite_eq_left hlt]
      simp_rw [h₀]
      rfl
  have hw : Integrable (N.indicator (fun q => A q - G q)) (cylMeasure P.R) := hi.indicator hN
  have hsub : N ⊆ P.box := prod_mono (fun t ht => ⟨ht.1,by linarith [ht.2]⟩) subset_rfl
  refine ⟨(hw.integrableOn.sub hsi).congr (he.mono fun q hq => hq.symm),?_⟩
  have h₂ : (∫ q in P.box, N.indicator (fun q => A q - G q) q ∂cylMeasure P.R) =
      ∫ q in N, (A q - G q) ∂cylMeasure P.R := by
    rw [setIntegral_indicator hN,inter_eq_right.mpr hsub]
  have h₃ := integral_add_compl hN hi
  have h₄ : (∫ q in Nᶜ, (A q - G q) ∂cylMeasure P.R) =
      (∫ q in Nᶜ, A q ∂cylMeasure P.R) - ∫ q in Nᶜ, G q ∂cylMeasure P.R := integral_sub hA hG
  have h₅ : (∫ q, Nᶜ.indicator G q ∂cylMeasure P.R) = ∫ q in Nᶜ, G q ∂cylMeasure P.R :=
    integral_indicator hN.compl
  rw [integral_congr_ae he,integral_sub hw.integrableOn hsi,h₂,← hAv,hsv,h₅,← hv]
  refine Eq.trans ?_ (congrArg (· - _) h₃)
  change _ = (∫ q in N, (A q - G q) ∂cylMeasure P.R) +
    (∫ q in Nᶜ, (A q - G q) ∂cylMeasure P.R) - _
  rw [h₄]
  ring

end Ordered.Charts.Physical
end
