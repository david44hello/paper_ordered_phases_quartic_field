-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderTriangleLimit

/-! The rows of the flat and of the cylinder kernel outside a common exclusion. Only their differences have limits. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux Curvature Singular

/-- The flat cube row outside the ball of radius η. -/
def yuk3 (η : ℝ) : ℝ := ∫ z in {z : E3 | η < ‖z‖}, yukawaG ‖z‖ ^ 3
def yuk4 (η : ℝ) : ℝ := ∫ z in {z : E3 | η < ‖z‖}, yukawaG ‖z‖ ^ 4
/-- The flat triangle row with all three edges longer than η. -/
def yukTri (η : ℝ) : ℝ := ∫ p in eucTriCutoff η, euclideanTriangleIntegrand p

section Line
variable {R : ℝ} (K : Resolution R)

/-- The line cube row outside chord distance η. -/
def line3 (η : ℝ) : ℝ := ∫ b in {b | η < chord K.base b}, K.C K.base b ^ 3 ∂cylMeasure R
def line4 (η : ℝ) : ℝ := ∫ b in {b | η < chord K.base b}, K.C K.base b ^ 4 ∂cylMeasure R
def lineTri (η : ℝ) : ℝ :=
  let Q := K.physical.trunc η
  ∫ p : Cyl R × Cyl R, Q K.base p.1 ^ 2 * Q p.1 p.2 ^ 2 * Q p.2 K.base ^ 2
    ∂(cylMeasure R).prod (cylMeasure R)

theorem scalar_tri_limit : Tendsto (fun η => lineTri K η - yukTri η) (𝓝[>] 0) (𝓝 K.triangleRow) :=
  K.tri_limit

/-- The chord distance has the law of the norm with the density of the cylinder. -/
theorem scalar_pullback (hR : 0 < R) (x : Sphere3 R) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫ b : Cyl R, φ (cylDist R b.1 (x:E3) (b.2:E3)) ∂cylMeasure R) =
      ∫ z : E3, cylPullbackDensity R z * φ ‖z‖ := by
  let ψ : ℝ × ℝ → ℝ := fun q => φ √(q.1^2 + q.2^2)
  have hψ : Measurable ψ := hφ.comp (by fun_prop)
  let χ : ℝ × ℝ → ℝ := fun q => (if q.2 ≤ 2*R then (√(1 + q.1^2/(4*R^2)))⁻¹ else 0) * ψ q
  have hχ : Measurable χ := (Measurable.ite (measurableSet_le measurable_snd measurable_const)
    (by fun_prop) measurable_const).mul hψ
  have hm₁ : Measurable (fun p : ℝ × Sphere3 R =>
      (2 * R * Real.sinh (p.1 / (2 * R)), ‖(x : E3) - (p.2 : E3)‖)) :=
    (by fun_prop : Measurable fun p : ℝ × Sphere3 R => 2 * R * Real.sinh (p.1 / (2 * R))).prodMk
      (continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.measurable
  have hm₂ : Measurable (fun w : E3 => ((splitE3 w).1, ‖(splitE3 w).2‖)) :=
    (measurable_fst.comp splitE3.measurable).prodMk (measurable_snd.comp splitE3.measurable).norm
  have h₁ : (∫ b : Cyl R, φ (cylDist R b.1 (x:E3) (b.2:E3)) ∂cylMeasure R) =
      ∫ q, (2*π*q.2/√(1 + q.1^2/(4*R^2))) * ψ q ∂(volume.prod (volume.restrict (Ioo (0:ℝ) (2*R)))) := by
    have he : (fun b : Cyl R => φ (cylDist R b.1 (x:E3) (b.2:E3))) = fun b =>
        ψ (2 * R * Real.sinh (b.1 / (2 * R)), ‖(x : E3) - (b.2 : E3)‖) := by
      funext b
      simp only [ψ,cylDist,cylDistSq]
      congr 3
      ring
    rw [he,← integral_map hm₁.aemeasurable hψ.aestronglyMeasurable,map_q_rho_cylMeasure hR x,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hp : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume.restrict (Ioo (0:ℝ) (2*R)))), 0 < q.2 :=
      (Measure.quasiMeasurePreserving_snd).ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1)
    refine integral_congr_ae (hp.mono fun q hq => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have h₂ : (∫ z : E3, cylPullbackDensity R z * φ ‖z‖) =
      ∫ q, (2*π*q.2) * χ q ∂(volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
    have he : (fun z : E3 => cylPullbackDensity R z * φ ‖z‖) = fun z =>
        χ ((splitE3 z).1, ‖(splitE3 z).2‖) := by
      funext z
      have hn : ‖(splitE3 z).2‖ = √((z 1)^2 + (z 2)^2) := by
        rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,splitE3_snd_apply,splitE3_snd_apply]
        simp only [Real.norm_eq_abs,sq_abs]
        rfl
      have hz : ‖z‖ = √((splitE3 z).1^2 + ‖(splitE3 z).2‖^2) := by
        rw [← norm_sq_eq_splitE3,sqrt_sq (norm_nonneg _)]
      simp only [χ,ψ,cylPullbackDensity]
      rw [← hz,hn,splitE3_fst]
    rw [he,← integral_map hm₂.aemeasurable hχ.aestronglyMeasurable,map_q_rho_volume_E3,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hp : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))), 0 < q.2 :=
      (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem measurableSet_Ioi)
    refine integral_congr_ae (hp.mono fun q hq => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hs (s : Set ℝ) : (volume : Measure ℝ).prod (volume.restrict s) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ s) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [h₁,h₂,Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := 2*R)),
    hs,hs]
  have hsub : (univ ×ˢ Ioc (0:ℝ) (2*R) : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ioi (0:ℝ) :=
    prod_mono subset_rfl Ioc_subset_Ioi_self
  have hz := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure ℝ).prod volume)
    (f := fun q => (2*π*q.2) * χ q) (MeasurableSet.univ.prod measurableSet_Ioi) hsub ?_
  · rw [hz]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioc) fun q hq => ?_
    have h : q.2 ≤ 2*R := hq.2.2
    simp only [χ,h,ite_true]
    ring
  · intro q hq
    have h : ¬ q.2 ≤ 2*R := fun h => hq.2 ⟨trivial,hq.1.2,h⟩
    simp only [χ,h,ite_false]
    ring

theorem scalar_chord (b : Cyl R) :
    chord K.base b = cylDist R b.1 ((K.base.2 : Sphere3 R) : E3) (b.2:E3) := by
  unfold chord
  rw [show K.base.1 = 0 from rfl,sub_zero]

theorem scalar_pull4 (η : ℝ) :
    (∫ z in {z : E3 | η < ‖z‖}, cylPullbackDensity R z * yukawaG ‖z‖ ^ 4) =
      ∫ b in {b | η < chord K.base b}, yukawaG (chord K.base b) ^ 4 ∂cylMeasure R := by
  have hy : Measurable yukawaG := by unfold yukawaG; fun_prop
  have h := scalar_pullback K.physical.pos K.base.2
    (φ := (Ioi η).indicator (fun r => yukawaG r ^ 4)) ((hy.pow_const 4).indicator measurableSet_Ioi)
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm),
    ← integral_indicator (measurableSet_lt measurable_const (chord_at K.base))]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    (h.symm.trans (integral_congr_ae (ae_of_all _ fun b => ?_)))
  · by_cases hz : η < ‖z‖ <;> simp [indicator,hz]
  · dsimp only
    rw [← scalar_chord]
    by_cases hz : η < chord K.base b <;> simp [indicator,hz]

/-- Outside the exclusion the line kernel is bounded, so its powers are integrable. -/
theorem scalar_powers {η : ℝ} (hη : 0 < η) (m : ℕ) :
    IntegrableOn (fun b => K.C K.base b ^ (m+2)) {b | η < chord K.base b} (cylMeasure R) := by
  have hm : MeasurableSet {b | η < chord K.base b} := measurableSet_lt measurable_const (chord_at K.base)
  let M := 1/(4*π*η) + 1/(2*π)*R⁻¹^2
  refine ((K.norm K.base).1.integrableOn.const_mul (M^m)).mono'
    ((K.meas K.base).pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with b hb
  have h0 : 0 < chord K.base b := hη.trans hb
  have h1 : |K.C K.base b - yukawaG (chord K.base b)| ≤ 1/(2*π)*R⁻¹^2 := K.physical.sup K.base b h0
  have h2 : yukawaG (chord K.base b) ≤ 1/(4*π*η) := by
    unfold yukawaG
    exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith)) (by positivity)
      (mul_le_mul_of_nonneg_left hb.le (by positivity))
  have h3 : K.C K.base b ≤ M := by
    change _ ≤ 1/(4*π*η) + 1/(2*π)*R⁻¹^2
    linarith [(abs_le.mp h1).2]
  have h4 := K.positive K.base b
  rw [Real.norm_of_nonneg (pow_nonneg h4 _),pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4 h3 m) (sq_nonneg _)

theorem scalar_four {η : ℝ} (hη : 0 < η) :
    K.four η = yuk4 η - line4 K η - 4*K.B*line3 K η := by
  have hs : {b | η < chord K.base b} ⊆ {b | 0 < chord K.base b} := fun b hb => hη.trans hb
  have hr := K.rest_int.mono_set hs
  have h4 := scalar_powers K hη 2
  have h3 := (scalar_powers K hη 1).const_mul (4*K.B)
  have hy : IntegrableOn (fun b => yukawaG (chord K.base b) ^ 4) {b | η < chord K.base b}
      (cylMeasure R) := by
    refine ((hr.add h4).add h3).congr (ae_of_all _ fun b => ?_)
    simp only [Resolution.rest,Pi.add_apply]
    ring
  have hi : (∫ b in {b | η < chord K.base b}, (yukawaG (chord K.base b) ^ 4 -
      K.C K.base b ^ 4 - 4 * K.B * K.C K.base b ^ 3) ∂cylMeasure R) =
      (∫ b in {b | η < chord K.base b}, yukawaG (chord K.base b) ^ 4 ∂cylMeasure R) -
        line4 K η - 4*K.B*line3 K η := by
    have e1 := integral_sub hy h4
    have e2 := integral_sub (hy.sub h4) h3
    rw [integral_const_mul] at e2
    unfold line3 line4
    rw [← e1]
    exact e2
  unfold Resolution.four
  rw [hi,scalar_pull4]
  unfold yuk4
  ring

theorem scalar_four_limit :
    Tendsto (fun η => yuk4 η - line4 K η - 4*K.B*line3 K η) (𝓝[>] 0) (𝓝 K.fourthRow) :=
  K.four_limit.congr' (by filter_upwards [self_mem_nhdsWithin] with η hη; exact scalar_four K hη)

end Line

end Ordered.Profile.Built
end
