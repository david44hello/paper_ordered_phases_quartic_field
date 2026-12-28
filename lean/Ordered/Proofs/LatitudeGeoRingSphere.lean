-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-! The latitude and longitude box with its weight is the sphere with the surface measure. The direction map is injective off the poles and the cuts. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal RealInnerProductSpace Pointwise
namespace Ordered.Charts.Physical
open Spherical FiniteParts

variable (P : Physical) {v : E} (a : Motion.Axes v)

abbrev Angles := ℝ × ℝ
def angleMeasure : Measure Angles := P.latMeasure.prod lonMeasure
instance : IsFiniteMeasure P.angleMeasure := by unfold angleMeasure; infer_instance

/-- The point of the sphere of radius R with given latitude and longitude. -/
def orient (y : Angles) : Sphere3 P.R := ⟨P.R • P.direction a (0,y),by
  rw [mem_sphere_zero_iff_norm,norm_smul,P.direction_unit a,mul_one,
    Real.norm_of_nonneg P.radius_pos.le]⟩

theorem orient_measurable : Measurable (P.orient a) := by
  refine Measurable.subtype_mk ?_
  have h2 : Measurable fun x : Angles => AxisCells.rep P.latLength x.1 :=
    (AxisCells.rep_measurable _).comp measurable_fst
  have h3 : Measurable fun x : Angles => AxisCells.rep (2*π) x.2 :=
    (AxisCells.rep_measurable _).comp measurable_snd
  have hd := (dir_cont (pole a) a.w v).measurable.comp ((h2.div_const P.R).prodMk h3)
  have he : (fun y : Angles => P.R • P.direction a (0,y)) = fun x => P.R •
      dir (pole a) a.w v (AxisCells.rep P.latLength x.1 / P.R) (AxisCells.rep (2*π) x.2) :=
    funext fun x => congrArg _ (P.direction_dir a (0,x))
  rw [he]
  exact hd.const_smul P.R

def cone (s : Set (Sphere3 P.R)) : Set E := {z | ∃ y ∈ s, ∃ r > (0:ℝ), z = r • (y:E)}

theorem cone_smul (s : Set (Sphere3 P.R)) {r : ℝ} (hr : 0 < r) (z : E) :
    r • z ∈ P.cone s ↔ z ∈ P.cone s := by
  constructor
  · rintro ⟨y,hy,q,hq,h⟩
    exact ⟨y,hy,r⁻¹*q,by positivity,by rw [mul_smul,← h,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]⟩
  · rintro ⟨y,hy,q,hq,h⟩
    exact ⟨y,hy,r*q,by positivity,by rw [mul_smul,h]⟩

theorem cone_sphere (s : Set (Sphere3 P.R)) (y : Sphere3 P.R) : (y:E) ∈ P.cone s ↔ y ∈ s := by
  constructor
  · rintro ⟨x,hx,q,hq,h⟩
    have h1 := congrArg norm h
    rw [norm_smul,mem_sphere_zero_iff_norm.mp y.2,mem_sphere_zero_iff_norm.mp x.2,
      Real.norm_of_nonneg hq.le] at h1
    have h2 : q = 1 := by
      have := P.radius_pos
      field_simp at h1
      linarith
    rw [h2,one_smul] at h
    rwa [Subtype.ext h]
  · intro hy
    exact ⟨y,hy,1,one_pos,(one_smul _ _).symm⟩

theorem cone_meas {s : Set (Sphere3 P.R)} (hs : MeasurableSet s) : MeasurableSet (P.cone s) := by
  have hr := P.radius_pos
  let f : {z : E // z ≠ 0} → Sphere3 P.R := fun z => ⟨(P.R/‖(z:E)‖) • (z:E),by
    have := norm_pos_iff.mpr z.2
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp⟩
  have hf : Measurable f := by
    refine Measurable.subtype_mk ?_
    exact ((measurable_const.div measurable_subtypeVal.norm)).smul measurable_subtypeVal
  have he : P.cone s = Subtype.val '' (f ⁻¹' s) := by
    ext z
    constructor
    · rintro ⟨y,hy,q,hq,h⟩
      have hn : ‖z‖ = q*P.R := by
        rw [h,norm_smul,mem_sphere_zero_iff_norm.mp y.2,Real.norm_of_nonneg hq.le]
      have h0 : z ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
      refine ⟨⟨z,h0⟩,?_,rfl⟩
      have : f ⟨z,h0⟩ = y := by
        refine Subtype.ext ?_
        change (P.R/‖z‖) • z = y
        rw [hn,h,smul_smul]
        have : P.R/(q*P.R)*q = 1 := by field_simp
        rw [this,one_smul]
      change f ⟨z,h0⟩ ∈ s
      rw [this]
      exact hy
    · rintro ⟨z,hz,rfl⟩
      have := norm_pos_iff.mpr z.2
      refine ⟨f z,hz,‖(z:E)‖/P.R,by positivity,?_⟩
      change (z:E) = (‖(z:E)‖/P.R) • (P.R/‖(z:E)‖) • (z:E)
      rw [smul_smul]
      have : ‖(z:E)‖/P.R*(P.R/‖(z:E)‖) = 1 := by field_simp
      rw [this,one_smul]
  rw [he]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:E)).compl).measurableSet_image.mpr
    (hf hs)

/-- The box is mapped onto the sphere with its surface measure. -/
theorem orient_preserving : MeasurePreserving (P.orient a) P.angleMeasure (sphereMeasure P.R) := by
  refine ⟨P.orient_measurable a,?_⟩
  ext s hs
  have hr := P.radius_pos
  have ho := frame_orthonormal a
  let f : E → ℝ≥0∞ := (P.cone s).indicator 1
  have hf : Measurable f := measurable_one.indicator (P.cone_meas hs)
  let J := ray (pole a) a.w v f 1
  have hJ {ρ : ℝ} (hρ : 0 < ρ) : ray (pole a) a.w v f ρ = J := by
    have h (φ θ : ℝ) : f (ρ • dir (pole a) a.w v φ θ) = f ((1:ℝ) • dir (pole a) a.w v φ θ) := by
      rw [one_smul]
      by_cases hc : dir (pole a) a.w v φ θ ∈ P.cone s <;>
        simp [f,indicator,P.cone_smul s hρ,hc]
    unfold J ray
    simp only [h]
  have h1 : P.angleMeasure (P.orient a ⁻¹' s) = ENNReal.ofReal (P.R^2) * J := by
    have ht : P.period/2 ∈ Ioo 0 P.period := ⟨by linarith [P.period_pos],by linarith [P.period_pos]⟩
    have h := P.slice_integral a f hf ht
    have hp : 0 < P.profile (P.period/2) := exp_pos _
    rw [hJ (show 0 < P.radius (P.period/2) from mul_pos hr hp)] at h
    rw [← h,← lintegral_indicator_one (hs.preimage (P.orient_measurable a))]
    refine lintegral_congr fun y => ?_
    have hc : P.place a (P.period/2,y) ∈ P.cone s ↔ P.orient a y ∈ s := by
      rw [← P.cone_sphere s]
      have he : P.place a (P.period/2,y) =
          P.profile (P.clock (P.period/2,y)) • ((P.orient a y : Sphere3 P.R):E) := by
        change _ = P.profile (P.clock (P.period/2,y)) • (P.R • P.direction a (0,y))
        rw [smul_smul,mul_comm]
        rfl
      rw [he]
      exact P.cone_smul s (exp_pos _) _
    by_cases hy : P.orient a y ∈ s
    · rw [indicator_of_mem (show y ∈ P.orient a ⁻¹' s from hy)]
      exact (indicator_of_mem (hc.mpr hy) (1 : E → ℝ≥0∞)).symm
    · rw [indicator_of_notMem (show y ∉ P.orient a ⁻¹' s from hy)]
      exact (indicator_of_notMem (fun h => hy (hc.mp h)) (1 : E → ℝ≥0∞)).symm
  rw [Measure.map_apply (P.orient_measurable a) hs,h1,sphereMeasure,dite_eq_left hr]
  rw [smul_apply,smul_eq_mul,
    Measure.map_apply (unitSphereToSphere P.R hr).measurable hs]
  congr 1
  let t := unitSphereToSphere P.R hr ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (unitSphereToSphere P.R hr).measurable
  change J = (volume : Measure E3).toSphere t
  rw [Measure.toSphere_apply' _ ht]
  have hset : Ioo (0:ℝ) 1 • (((↑) : UnitSphere3 → E3) '' t) = P.cone s ∩ Metric.ball 0 1 := by
    ext z
    constructor
    · rintro ⟨r,hr1,_,⟨y,hy,rfl⟩,rfl⟩
      have hn : ‖(y:E3)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
      refine ⟨⟨_,hy,r/P.R,div_pos hr1.1 hr,?_⟩,?_⟩
      · change r • (y:E3) = (r/P.R) • P.R • (y:E3)
        rw [smul_smul,div_mul_cancel₀ _ hr.ne']
      · change r • (y:E3) ∈ _
        rw [mem_ball_zero_iff,norm_smul,hn,mul_one,Real.norm_of_nonneg hr1.1.le]
        exact hr1.2
    · rintro ⟨⟨y,hy,q,hq,rfl⟩,hz⟩
      have hn := mem_sphere_zero_iff_norm.mp y.2
      rw [mem_ball_zero_iff,norm_smul,hn,Real.norm_of_nonneg hq.le] at hz
      refine ⟨q*P.R,⟨by positivity,hz⟩,_,
        ⟨(unitSphereToSphere P.R hr).symm y,?_,rfl⟩,?_⟩
      · change unitSphereToSphere P.R hr ((unitSphereToSphere P.R hr).symm y) ∈ s
        rwa [Homeomorph.apply_symm_apply]
      · change (q*P.R) • (P.R⁻¹ • (y:E3)) = _
        rw [smul_smul,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  rw [hset,finrank_euclideanSpace_fin]
  have hb : MeasurableSet (P.cone s ∩ Metric.ball 0 1) := (P.cone_meas hs).inter measurableSet_ball
  have hv : volume (P.cone s ∩ Metric.ball 0 1) =
      ∫⁻ z : E, (Iio (1:ℝ)).indicator 1 ‖z‖ * f z := by
    rw [← lintegral_indicator_one hb]
    refine lintegral_congr fun z => ?_
    by_cases h1 : z ∈ P.cone s <;> by_cases h2 : ‖z‖ < 1 <;>
      simp [f,indicator,h1,h2]
  have hq : Measurable (fun z : E => (Iio (1:ℝ)).indicator (1 : ℝ → ℝ≥0∞) ‖z‖ * f z) :=
    ((measurable_one.indicator measurableSet_Iio).comp measurable_norm).mul hf
  rw [hv,polar ho _ hq]
  have hi : ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal (ρ^2) *
      ray (pole a) a.w v (fun z => (Iio (1:ℝ)).indicator 1 ‖z‖ * f z) ρ =
      ∫⁻ ρ in Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun ρ => ENNReal.ofReal (ρ^2) * J) ρ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ0 : 0 < ρ := hρ
    rw [ray_radial ho _ f hf hρ0.le,hJ hρ0]
    by_cases h : ρ < 1 <;> simp [indicator,h]
  rw [hi,setLIntegral_indicator measurableSet_Iio,lintegral_mul_const _ (by fun_prop)]
  have hc : ∫⁻ ρ in Iio (1:ℝ) ∩ Ioi 0, ENNReal.ofReal (ρ^2) = ENNReal.ofReal (1/3) := by
    rw [show Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 by ext; simp [and_comm],
      ← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => sq_nonneg x)]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
      norm_num
    · exact ((continuous_pow 2).integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  rw [hc,← mul_assoc,show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by simp,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The open box without the poles and the longitude cut. -/
def ringBox : Set Angles := Ioo 0 P.latLength ×ˢ Ico 0 (2*π)

theorem openBox_meas : MeasurableSet P.ringBox := measurableSet_Ioo.prod measurableSet_Ico

theorem orient_inj : InjOn (P.orient a) P.ringBox := by
  rintro ⟨s,θ⟩ ⟨hs,hθ⟩ ⟨s',θ'⟩ ⟨hs',hθ'⟩ h
  dsimp only at hs hθ hs' hθ'
  have hr := P.radius_pos
  have ho := frame_orthonormal a
  have h1 : P.R • P.direction a (0,s,θ) = P.R • P.direction a (0,s',θ') := congrArg Subtype.val h
  have h2 := smul_right_injective E hr.ne' h1
  rw [direction_dir,direction_dir] at h2
  simp only [AxisCells.rep_eq (Ioo_subset_Ico_self hs),AxisCells.rep_eq (Ioo_subset_Ico_self hs'),
    AxisCells.rep_eq hθ,AxisCells.rep_eq hθ'] at h2
  have n1 : ⟪pole a,a.w⟫ = 0 := ho.2 (i := 0) (j := 1) (by decide)
  have n2 : ⟪pole a,v⟫ = 0 := ho.2 (i := 0) (j := 2) (by decide)
  have n3 : ⟪a.w,v⟫ = 0 := ho.2 (i := 1) (j := 2) (by decide)
  have m1 : ⟪pole a,pole a⟫ = 1 := by rw [real_inner_self_eq_norm_sq,show ‖pole a‖ = 1 from ho.1 0]; norm_num
  have m2 : ⟪a.w,a.w⟫ = 1 := by rw [real_inner_self_eq_norm_sq,a.norm_w]; norm_num
  have m3 : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,a.norm_v]; norm_num
  have k1 := congrArg (fun z => ⟪pole a,z⟫) h2
  have k2 := congrArg (fun z => ⟪a.w,z⟫) h2
  have k3 := congrArg (fun z => ⟪v,z⟫) h2
  simp only [dir,inner_add_right,real_inner_smul_right,n1,n2,n3,m1,m2,m3,
    real_inner_comm (pole a),real_inner_comm a.w,mul_zero,mul_one,add_zero,zero_add] at k1 k2 k3
  have hl : ∀ x ∈ Ioo 0 P.latLength, x/P.R ∈ Ioo 0 π := fun x hx =>
    ⟨div_pos hx.1 hr,(div_lt_iff₀ hr).mpr hx.2⟩
  have e1 : s/P.R = s'/P.R := injOn_cos ⟨(hl s hs).1.le,(hl s hs).2.le⟩
    ⟨(hl s' hs').1.le,(hl s' hs').2.le⟩ k1
  have e2 : s = s' := (div_left_inj₀ hr.ne').mp e1
  subst e2
  have hsin : sin (s/P.R) ≠ 0 := (sin_pos_of_pos_of_lt_pi (hl s hs).1 (hl s hs).2).ne'
  have c1 := mul_left_cancel₀ hsin k2
  have c2 := mul_left_cancel₀ hsin k3
  have hang : (θ:Real.Angle) = θ' := Real.Angle.cos_sin_inj c1 c2
  obtain ⟨n,hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hpi := pi_pos
  have hn0 : n = 0 := by
    have b1 : (n:ℝ) < 1 := by nlinarith [hθ.1,hθ.2,hθ'.1,hθ'.2]
    have b2 : (-1:ℝ) < n := by nlinarith [hθ.1,hθ.2,hθ'.1,hθ'.2]
    have b1' : n < 1 := by exact_mod_cast b1
    have b2' : -1 < n := by exact_mod_cast b2
    omega
  rw [hn0] at hn
  simp only [Int.cast_zero,mul_zero] at hn
  rw [sub_eq_zero.mp hn]

theorem openBox_full : ∀ᵐ y ∂P.angleMeasure, y ∈ P.ringBox := by
  have h1 : ∀ᵐ s ∂P.latMeasure, s ∈ Ioo 0 P.latLength := by
    unfold latMeasure AxisCells.weighted
    have h0 : ∀ᵐ s ∂(volume.withDensity fun x => ENNReal.ofReal (P.meridianDensity x)), s ≠ 0 :=
      (withDensity_absolutelyContinuous volume _).ae_le (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem measurableSet_Ico,ae_restrict_of_ae h0] with s hs hs0
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),hs.2⟩
  have h2 : ∀ᵐ θ ∂lonMeasure, θ ∈ Ico 0 (2*π) := by
    unfold lonMeasure AxisCells.weighted
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P.latMeasure) (ν := lonMeasure)).ae h1,
    (Measure.quasiMeasurePreserving_snd (μ := P.latMeasure) (ν := lonMeasure)).ae h2] with y p q
  exact ⟨p,q⟩

/-- Every function on the box is a function on the sphere. -/
theorem factor_sphere (f : Angles → ℝ) (hf : Measurable f) :
    ∃ g : Sphere3 P.R → ℝ, Measurable g ∧ f =ᵐ[P.angleMeasure] g ∘ P.orient a := by
  have hm : Measurable (fun y : P.ringBox => P.orient a y) :=
    (P.orient_measurable a).comp measurable_subtypeVal
  have hi : Function.Injective (fun y : P.ringBox => P.orient a y) :=
    fun x y h => Subtype.ext (P.orient_inj a x.2 y.2 h)
  have : StandardBorelSpace P.ringBox := P.openBox_meas.standardBorel
  obtain ⟨g,hg,he⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (hf.comp measurable_subtypeVal) (fun _ => ⟨0⟩)
  refine ⟨g,hg,?_⟩
  filter_upwards [P.openBox_full] with y hy
  exact (congrFun he ⟨y,hy⟩).symm

end Ordered.Charts.Physical
end
