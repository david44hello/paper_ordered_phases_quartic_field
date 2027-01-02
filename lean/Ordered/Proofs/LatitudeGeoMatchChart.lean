-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar

/-! Time and direction map the coordinate box to the cylinder. The metric volume goes to the time density times the surface area. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open Profile.Annular.Data (polarArc polar_unit)
open FiniteParts (Sphere3 sphereMeasure cylMeasure pFactor cylToNonzero)
open FiniteParts.Flux (Cyl)

/-- The Euclidean point with logarithmic radius `q.1` on the ray of `q.2`. -/
def ray (R : ℝ) (q : Cyl R) : E := pFactor R q.1 • (q.2 : E)

theorem ray_embedding {R : ℝ} (hR : 0 < R) : MeasurableEmbedding (ray R) := by
  have h : ray R = Subtype.val ∘ cylToNonzero R hR :=
    funext fun q => (FiniteParts.cylToNonzero_coe hR q).symm
  rw [h]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:E)).compl).comp
    (cylToNonzero R hR).measurableEmbedding

theorem ray_norm {R : ℝ} (q : Cyl R) : ‖ray R q‖ = R * exp (q.1/R) := by
  rw [ray,norm_smul,mem_sphere_zero_iff_norm.mp q.2.2,pFactor,
    Real.norm_of_nonneg (exp_pos _).le,mul_comm]

theorem lintegral_ray {R : ℝ} (hR : 0 < R) (f : E → ℝ≥0∞) :
    ∫⁻ z, f z = ∫⁻ q, ENNReal.ofReal (pFactor R q.1 ^ 3) * f (ray R q) ∂cylMeasure R := by
  have h := (FiniteParts.measurePreserving_cylToNonzero hR).lintegral_comp_emb
    (cylToNonzero R hR).measurableEmbedding (fun z => f z.1)
  rw [lintegral_subtype_comap (measurableSet_singleton (0:E)).compl f,
    restrict_compl_singleton] at h
  have hm : Measurable (fun q : Cyl R => ENNReal.ofReal (pFactor R q.1 ^ 3)) := by
    unfold pFactor; fun_prop
  rw [← h,lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun q => ?_
  rw [Pi.mul_apply,FiniteParts.cylToNonzero_coe hR]
  rfl

variable (P : Physical) {v : E} (a : Motion.Axes v)

def bearing (q : ℝ × ℝ) : E := a.matrix q.2 (polarArc (R := P.R) a q.1)

theorem bearing_continuous : Continuous (P.bearing a) := by
  have h : Continuous (fun q : ℝ × ℝ => polarArc (R := P.R) a q.1) := by unfold polarArc; fun_prop
  unfold bearing
  simp_rw [a.matrix_apply]
  fun_prop

theorem direction_eq (x : Coordinates) : P.direction a x =
    P.bearing a (AxisCells.rep P.latLength x.2.1,AxisCells.rep (2*π) x.2.2) := rfl

/-- The point of the sphere of radius R with the two angular coordinates `q`. -/
def compass (q : ℝ × ℝ) : Sphere3 P.R := ⟨P.R • P.direction a (0,q),by
  rw [mem_sphere_zero_iff_norm,norm_smul,P.direction_unit a,mul_one,
    Real.norm_of_nonneg P.radius_pos.le]⟩

/-- The point of the cylinder with coordinates `x`. -/
def lift (x : Coordinates) : Cyl P.R := (P.clock x,P.compass a x.2)

theorem image_eq (K : FiniteParts.Flux.Resolution P.R) (m : ℤ) (x y : Coordinates) :
    P.image a K m x y = K.C (P.lift a x) ((P.lift a y).1 + m*P.period,(P.lift a y).2) := rfl

theorem compass_meas : Measurable (P.compass a) := by
  have h : Measurable (fun q : ℝ × ℝ =>
      (AxisCells.rep P.latLength q.1,AxisCells.rep (2*π) q.2)) :=
    ((AxisCells.rep_measurable _).comp measurable_fst).prodMk
      ((AxisCells.rep_measurable _).comp measurable_snd)
  exact (((P.bearing_continuous a).measurable.comp h).const_smul P.R).subtype_mk

theorem place_ray {x : Coordinates} (h : P.clock x ≤ P.period/2) :
    P.place a x = ray P.R (P.lift a x) := by
  change _ = exp (P.clock x/P.R) • (P.R • P.direction a x)
  rw [place,profile,min_eq_left (by linarith),smul_smul,mul_comm]

theorem shell_ray (q : Cyl P.R) : ray P.R q ∈ P.shell ↔ q.1 ∈ Icc 0 (P.period/2) := by
  have hr := P.radius_pos
  change ‖ray P.R q‖ ∈ Icc P.R (5*P.R) ↔ _
  rw [ray_norm,mem_Icc,mem_Icc,le_mul_iff_one_le_right hr,one_le_exp_iff,
    mul_comm 5,mul_le_mul_iff_right₀ hr,← le_log_iff_exp_le (by norm_num),div_le_iff₀ hr,
    le_div_iff₀ hr,zero_mul]
  unfold period
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩

theorem compass_push : (P.latMeasure.prod lonMeasure).map (P.compass a) = sphereMeasure P.R := by
  have hr := P.radius_pos
  have hT := P.period_pos
  let F : Factor P := ⟨fun _ => 1,fun _ => 0,fun _ => 0,fun _ => one_pos,fun _ => rfl,
    fun t => hasDerivAt_const t 1,fun t => hasDerivAt_const t 0,continuous_const⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (P.compass_meas a) hB]
  let J : Set (Cyl P.R) := Icc 0 (P.period/2) ×ˢ B
  have hJ : MeasurableSet J := measurableSet_Icc.prod hB
  let Z := ray P.R '' J
  have hZ : MeasurableSet Z := (ray_embedding hr).measurableSet_image.mpr hJ
  have hm (q) : ray P.R q ∈ Z ↔ q ∈ J := (ray_embedding hr).injective.mem_set_image
  have h := congrArg (· Z) (P.push a F false)
  have hset : P.place a ⁻¹' Z ∩ {x | P.arc x = false} =
      {t | AxisCells.rep P.period t ≤ P.period/2} ×ˢ (P.compass a ⁻¹' B) := by
    ext x
    have hc : P.arc x = false ↔ P.clock x ≤ P.period/2 := by simp [arc]
    constructor
    · rintro ⟨h₁,h₂⟩
      have h₃ := hc.mp h₂
      rw [mem_preimage,P.place_ray a h₃,hm] at h₁
      exact ⟨h₃,h₁.2⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨?_,hc.mpr h₁⟩
      rw [mem_preimage,P.place_ray a h₁,hm]
      exact ⟨⟨(AxisCells.rep_mem hT x.1).1,h₁⟩,h₂⟩
  have hclock : P.clockMeasure F {t | AxisCells.rep P.period t ≤ P.period/2} =
      ENNReal.ofReal (P.period/2) := by
    have hv : F.volumeFactor = fun _ => 1 := by
      funext t
      change ((1:ℝ)^2)^3 = 1
      norm_num
    have hs : {t | AxisCells.rep P.period t ≤ P.period/2} ∩ Ico 0 P.period =
        Icc 0 (P.period/2) := by
      ext t
      constructor
      · rintro ⟨h₁,h₂⟩
        rw [mem_ofPred_eq,AxisCells.rep_eq h₂] at h₁
        exact ⟨h₂.1,h₁⟩
      · rintro ⟨h₁,h₂⟩
        have h₃ : t ∈ Ico 0 P.period := ⟨h₁,by linarith⟩
        exact ⟨by rwa [mem_ofPred_eq,AxisCells.rep_eq h₃],h₃⟩
    rw [clockMeasure,AxisCells.weighted,hv,Measure.restrict_apply
      (measurableSet_le (AxisCells.rep_measurable _) measurable_const),hs]
    simp
  have hl : (Measure.map (P.place a) ((P.coordMeasure F).restrict {x | P.arc x = false})) Z =
      ENNReal.ofReal (P.period/2) * (P.latMeasure.prod lonMeasure) (P.compass a ⁻¹' B) := by
    rw [Measure.map_apply (P.place_measurable a) hZ,
      Measure.restrict_apply (P.place_measurable a hZ),hset,coordMeasure,Measure.prod_prod,hclock]
  have hd : ((volume.restrict P.shell).withDensity
      (fun z => ENNReal.ofReal (P.conformal F false z ^ 3))) Z =
      ENNReal.ofReal (P.period/2) * sphereMeasure P.R B := by
    have hz : Z ⊆ P.shell := by
      rintro _ ⟨q,hq,rfl⟩
      exact (P.shell_ray q).mpr hq.1
    rw [withDensity_apply _ hZ,Measure.restrict_restrict hZ,inter_eq_left.mpr hz,
      ← lintegral_indicator hZ,lintegral_ray hr]
    have he : ∀ q : Cyl P.R, ENNReal.ofReal (pFactor P.R q.1 ^ 3) *
        Z.indicator (fun z => ENNReal.ofReal (P.conformal F false z ^ 3)) (ray P.R q) =
        J.indicator 1 q := by
      intro q
      by_cases hq : q ∈ J
      · rw [indicator_of_mem ((hm q).mpr hq),indicator_of_mem hq,
          ← ENNReal.ofReal_mul (by unfold pFactor; positivity),conformal,ray_norm,
          Pi.one_apply,← ENNReal.ofReal_one]
        congr 1
        have hp := exp_pos (q.1/P.R)
        change exp (q.1/P.R)^3 * ((1:ℝ)^2 * P.R/(P.R*exp (q.1/P.R)))^3 = 1
        field_simp
      · rw [indicator_of_notMem (fun h => hq ((hm q).mp h)),indicator_of_notMem hq,mul_zero]
    rw [lintegral_congr he,lintegral_indicator_one hJ,cylMeasure,Measure.prod_prod,
      Real.volume_Icc,sub_zero]
  replace h := hl.symm.trans (h.trans hd)
  exact (ENNReal.mul_right_inj (by simpa using hT) ENNReal.ofReal_ne_top).mp h

def box : Set (Cyl P.R) := Ico 0 P.period ×ˢ univ

theorem box_meas : MeasurableSet P.box := measurableSet_Ico.prod .univ

theorem lift_preserving (F : Factor P) : MeasurePreserving (P.lift a) (P.coordMeasure F)
    (((cylMeasure P.R).restrict P.box).withDensity (fun q => ENNReal.ofReal (F.f q.1 ^ 3))) := by
  have hm : Measurable (fun t => ENNReal.ofReal (F.volumeFactor t)) :=
    F.volume_continuous.measurable.ennreal_ofReal
  have h₁ : MeasurePreserving (AxisCells.rep P.period) (P.clockMeasure F) (P.clockMeasure F) := by
    refine ⟨AxisCells.rep_measurable _,?_⟩
    have he : AxisCells.rep P.period =ᵐ[P.clockMeasure F] id := by
      filter_upwards [ae_restrict_mem (μ := volume.withDensity _) measurableSet_Ico] with t ht
      exact AxisCells.rep_eq ht
    rw [Measure.map_congr he,Measure.map_id]
  have h₂ : MeasurePreserving (P.compass a) (P.latMeasure.prod lonMeasure) (sphereMeasure P.R) :=
    ⟨P.compass_meas a,P.compass_push a⟩
  have h := h₁.prod h₂
  have he : (P.clockMeasure F).prod (sphereMeasure P.R) =
      ((cylMeasure P.R).restrict P.box).withDensity (fun q => ENNReal.ofReal (F.f q.1 ^ 3)) := by
    rw [clockMeasure,AxisCells.weighted,restrict_withDensity measurableSet_Ico,
      prod_withDensity_left hm,cylMeasure,box,← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [← he]
  exact h

/-- Integrate a function on one time period against the metric volume. -/
theorem lift_integral (F : Factor P) {H : Cyl P.R → ℝ} (hH : IntegrableOn H P.box (cylMeasure P.R)) :
    ∫ x, H (P.lift a x) / F.f (P.clock x) ^ 3 ∂P.coordMeasure F =
      ∫ q in P.box, H q ∂cylMeasure P.R := by
  have hf : Measurable (fun q : Cyl P.R => F.f q.1 ^ 3) :=
    F.volume_continuous.measurable.comp measurable_fst
  have h := P.lift_preserving a F
  have hm : AEStronglyMeasurable (fun q : Cyl P.R => H q / F.f q.1 ^ 3)
      (((cylMeasure P.R).restrict P.box).withDensity (fun q => ENNReal.ofReal (F.f q.1 ^ 3))) :=
    (hH.aestronglyMeasurable.div₀ hf.aestronglyMeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have he := integral_map h.aemeasurable (h.map_eq ▸ hm)
  rw [h.map_eq] at he
  refine he.symm.trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hp := pow_pos (F.positive q.1) 3
  dsimp only
  rw [ENNReal.toReal_ofReal hp.le,smul_eq_mul,mul_div_cancel₀ _ hp.ne']

end Ordered.Charts.Physical
end
