-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeak
public import Ordered.Proofs.LatitudeGeoRingPeriod
public import Ordered.Proofs.LatitudeGeoRingLegendre
public import Ordered.Proofs.LatitudeGeoRingCompose
public import Ordered.Proofs.LatitudeGeoRingLine

/-! The transformed line kernel satisfies the weak equation of the metric Laplacian with the potential V in place of one. Uniqueness gives the resolvent identity between the limit of the ring resolvents and the transformed line kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal ContDiff RealInnerProductSpace
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)

section Measure
variable (F : Factor P)

theorem ring_coord_density : P.coordMeasure F =
    P.boxMeasure.withDensity fun x => ENNReal.ofReal (F.volumeFactor x.1) := by
  rw [coordMeasure,Zonal.clock_density,prod_withDensity_left F.volume_continuous.measurable.ennreal_ofReal]
  rfl

theorem box_clock : ∀ᵐ x ∂P.boxMeasure, P.clock x = x.1 := by
  have h : ∀ᵐ t ∂volume.restrict (Ico 0 P.period), AxisCells.rep P.period t = t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact AxisCells.rep_eq ht
  exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ico 0 P.period))
    (ν := P.angleMeasure)).ae h

theorem coord_integral (g : Coordinates → ℝ) : ∫ x, g x ∂P.coordMeasure F =
    ∫ x, F.f (P.clock x)^3 * g x ∂P.boxMeasure := by
  have hm : Measurable fun x : Coordinates => ENNReal.ofReal (F.volumeFactor x.1) :=
    (F.volume_continuous.measurable.comp measurable_fst).ennreal_ofReal
  rw [ring_coord_density,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [P.box_clock] with x hx
  rw [hx,smul_eq_mul]
  change (ENNReal.ofReal (F.f x.1^3)).toReal * g x = _
  rw [ENNReal.toReal_ofReal (pow_pos (F.positive _) 3).le]

theorem coord_absolute : P.coordMeasure F ≪ P.boxMeasure := by
  rw [ring_coord_density]; exact withDensity_absolutelyContinuous _ _

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem coord_upper : P.coordMeasure (P.smoothFactor ℓ hℓ hT) ≤
    ENNReal.ofReal (25^3) • P.boxMeasure := by
  rw [ring_coord_density,← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
  exact (P.volume_bounds hℓ hT x.1).2

theorem coord_lower : P.boxMeasure ≤ P.coordMeasure (P.smoothFactor ℓ hℓ hT) := by
  rw [ring_coord_density]
  conv_lhs => rw [← withDensity_one (μ := P.boxMeasure)]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  rw [Pi.one_apply,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (P.volume_bounds hℓ hT x.1).1

theorem pair_upper {f : Coordinates × Coordinates → ℝ} {p : ℝ≥0∞}
    (h : MemLp f p (P.boxMeasure.prod P.boxMeasure)) :
    MemLp f p ((P.coordMeasure (P.smoothFactor ℓ hℓ hT)).prod
      (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) := by
  have h1 := Measure.prod_mono (P.coord_upper hℓ hT) (P.coord_upper hℓ hT)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at h1
  exact h.of_measure_le_smul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1

theorem pair_lower : P.boxMeasure.prod P.boxMeasure ≤
    (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).prod (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) :=
  Measure.prod_mono (P.coord_lower hℓ hT) (P.coord_lower hℓ hT)

end Measure

/-- Every zonal eigenfunction is a combination of the harmonics of its degree. -/
theorem zonal_expand {e : E} (he : ‖e‖ = 1) {p : Polynomial ℝ} {k : ℕ} (hp : Zonal.Eigen p k) :
    ∃ c : Fin (2*k+1) → ℝ, ∀ y : Coordinates, p.eval ⟪e,P.direction a y⟫ =
      ∑ i, c i * K.H.Y k (P.orient a y.2) i := by
  have hr := P.radius_pos
  obtain ⟨c,hc⟩ := Zonal.eigen_unique hp
  let z : Sphere3 P.R := ⟨P.R • e,by
    rw [mem_sphere_zero_iff_norm,norm_smul,he,mul_one,Real.norm_of_nonneg hr.le]⟩
  have hi : 0 < intensity P.R k := by unfold intensity; positivity
  refine ⟨fun i => c/intensity P.R k * K.H.Y k z i,fun y => ?_⟩
  have h1 := K.H.addition k z (P.orient a y.2)
  have h2 : cosine z (P.orient a y.2) = ⟪e,P.direction a y⟫ := by
    change 1 - ‖P.R • e - P.R • P.direction a y‖^2/(2*P.R^2) = _
    rw [← smul_sub,norm_smul,mul_pow,norm_sub_sq_real,he,P.direction_unit a,
      Real.norm_of_nonneg hr.le,real_inner_comm]
    field_simp
    ring
  rw [h2,Zonal.leg_eval K.H.P K.H.base K.H.step] at h1
  rw [hc,Polynomial.eval_smul,smul_eq_mul]
  simp only [mul_assoc]
  rw [← Finset.mul_sum,h1]
  field_simp

variable (F : Factor P)

/-- The line kernel over all periods in the changed volume. -/
def perK (x y : Coordinates) := P.per a K x y / (F.u (P.clock x) * F.u (P.clock y))
def shift (x : Coordinates) := F.potential (P.clock x) - 1

theorem perK_symm (x y : Coordinates) : P.perK a K F x y = P.perK a K F y x := by
  rw [perK,perK,P.per_symm,mul_comm (F.u _)]

theorem clock_measurable : Measurable P.clock :=
  (AxisCells.rep_measurable _).comp measurable_fst

theorem perK_measurable : Measurable (fun p : Coordinates × Coordinates => P.perK a K F p.1 p.2) :=
  (P.per_measurable a K).div (((F.continuous.measurable.comp P.clock_measurable).comp measurable_fst).mul
    ((F.continuous.measurable.comp P.clock_measurable).comp measurable_snd))

theorem shift_measurable : Measurable (P.shift F) :=
  (F.potential_cont.measurable.comp P.clock_measurable).sub_const _

/-- The transformed kernel inverts the operator with the potential, on every zonal test. -/
theorem perK_inverts {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (pχ : Function.Periodic χ P.period)
    {e : E} (he : ‖e‖ = 1) {p : Polynomial ℝ} {k : ℕ} (hp : Zonal.Eigen p k) (x : Coordinates) :
    ∫ y, P.perK a K F x y * ((Zonal.clockPart P F χ (Zonal.rate k) (P.clock y) +
      P.shift F y * χ (P.clock y)) * p.eval ⟪e,P.direction a y⟫) ∂P.coordMeasure F =
      χ (P.clock x) * p.eval ⟪e,P.direction a x⟫ := by
  obtain ⟨c,hc⟩ := P.zonal_expand a K he hp
  have hu := F.pos (P.clock x)
  let η := fun s => F.u s * χ s
  have hη : Function.Periodic η P.period := fun s => by
    change F.u (s+P.period) * χ (s+P.period) = _
    rw [F.periodic,pχ]
  have hb := fun i => P.per_inverts a K (Zonal.bent_first P (F := F) hχ) (Zonal.bent_second P (F := F) hχ)
    (Zonal.bent_cont P (F := F) hχ) hη k i x
  rw [coord_integral]
  have hi (i) : Integrable (fun y => P.per a K x y * (K.H.Y k (P.orient a y.2) i *
      (cylinderFreq P.R k^2 * η (P.clock y) - Zonal.bent P F χ (P.clock y)))) P.boxMeasure := by
    have hper := P.per_row_mem a K x
    have c0 : Continuous η := F.continuous.mul hχ.continuous
    have cb := Zonal.bent_cont P (F := F) hχ
    have hcont : Continuous fun s => cylinderFreq P.R k^2 * η s - Zonal.bent P F χ s :=
      (continuous_const.mul c0).sub cb
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P.period)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hY (y) : ‖K.H.Y k y i‖ ≤ √(intensity P.R k) := by
      rw [Real.norm_eq_abs,← sqrt_sq_eq_abs,← K.H.norm k y]
      exact sqrt_le_sqrt (Finset.single_le_sum (f := fun l => K.H.Y k y l^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hq : MemLp (fun y : Coordinates => K.H.Y k (P.orient a y.2) i *
        (cylinderFreq P.R k^2 * η (P.clock y) - Zonal.bent P F χ (P.clock y))) 2 P.boxMeasure := by
      refine MemLp.of_bound (C := √(intensity P.R k)*M) ?_ (ae_of_all _ fun y => ?_)
      · exact (((K.continuous k i).measurable.comp ((P.orient_measurable a).comp measurable_snd)).mul
          (hcont.measurable.comp P.clock_measurable)).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_mul (hY _) (hM _ (Ico_subset_Icc_self (P.clock_mem y))) (norm_nonneg _)
          (sqrt_nonneg _)
    exact hper.integrable_mul hq
  have he' (y : Coordinates) : F.f (P.clock y)^3 * (P.perK a K F x y *
      ((Zonal.clockPart P F χ (Zonal.rate k) (P.clock y) + P.shift F y * χ (P.clock y)) *
        p.eval ⟪e,P.direction a y⟫)) =
      ∑ i, (F.u (P.clock x))⁻¹ * c i * (P.per a K x y * (K.H.Y k (P.orient a y.2) i *
        (cylinderFreq P.R k^2 * η (P.clock y) - Zonal.bent P F χ (P.clock y)))) := by
    have hq := F.pos (P.clock y)
    have hR := P.radius_pos
    have hf : cylinderFreq P.R k^2 = 1 + Zonal.rate k/P.R^2 := by
      rw [cylinderFreq,sq_sqrt (zero_le_one.trans (one_le_cylinderFreqSq P.R k))]
      rfl
    rw [hc y,Zonal.clock_eq P (F := F) hχ,hf]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold perK shift Factor.potential Factor.f
    simp only [η]
    generalize F.u (P.clock y) = q at *
    generalize F.u (P.clock x) = r at *
    field_simp
    ring
  rw [integral_congr_ae (ae_of_all _ he'),integral_finsetSum _ fun i _ => (hi i).const_mul _]
  simp only [integral_const_mul]
  have hs : ∀ i, (F.u (P.clock x))⁻¹ * c i * ∫ y, P.per a K x y * (K.H.Y k (P.orient a y.2) i *
      (cylinderFreq P.R k^2 * η (P.clock y) - Zonal.bent P F χ (P.clock y))) ∂P.boxMeasure =
      χ (P.clock x) * (c i * K.H.Y k (P.orient a x.2) i) := fun i => by
    rw [hb i]
    field_simp
  simp only [hs]
  rw [← Finset.mul_sum,hc x]

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem root_one (t : ℝ) : 1 ≤ (P.smoothFactor ℓ hℓ hT).u t ∧ (P.smoothFactor ℓ hℓ hT).u t ≤ 5 := by
  have h := P.smooth_bounds hℓ hT t
  have hu := (P.smoothFactor ℓ hℓ hT).pos t
  unfold Factor.f at h
  constructor <;> nlinarith [h.1,h.2]

theorem perK_le (x y : Coordinates) :
    |P.perK a K (P.smoothFactor ℓ hℓ hT) x y| ≤ P.per a K x y := by
  have h1 := (P.root_one hℓ hT (P.clock x)).1
  have h2 := (P.root_one hℓ hT (P.clock y)).1
  have h3 := P.per_nonneg a K x y
  rw [perK,abs_of_nonneg (by positivity)]
  exact div_le_self h3 (one_le_mul_of_one_le_of_one_le h1 h2)

theorem perK_mem :
    let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    MemLp (fun p : Coordinates × Coordinates => P.perK a K (P.smoothFactor ℓ hℓ hT) p.1 p.2) 2
      (ν.prod ν) := by
  intro ν
  refine (P.pair_upper hℓ hT (P.per_mem a K)).of_le (P.perK_measurable a K _).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (P.per_nonneg a K _ _)]
  exact P.perK_le a K hℓ hT _ _

theorem shift_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |P.shift (P.smoothFactor ℓ hℓ hT) x| ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P.period)).exists_bound_of_continuousOn
    (f := fun t => (P.smoothFactor ℓ hℓ hT).potential t - 1)
    ((P.smoothFactor ℓ hℓ hT).potential_cont.sub continuous_const).continuousOn
  have h (x) : |P.shift (P.smoothFactor ℓ hℓ hT) x| ≤ M :=
    hM _ (Ico_subset_Icc_self (P.clock_mem x))
  exact ⟨M,(abs_nonneg _).trans (h 0),h⟩

end Ordered.Charts.Physical
end
