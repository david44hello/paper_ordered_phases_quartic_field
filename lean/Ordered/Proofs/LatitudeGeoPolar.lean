-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoChart
public import Ordered.Proofs.LatitudeGeoPolarFrame
public import Ordered.Proofs.LatitudeGeoPolarTime

/-! Polar coordinates on both annuli. The metric volume is the cube of the conformal factor times Lebesgue measure. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical
open Spherical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The pole of the latitude coordinates. -/
def pole (a : Motion.Axes v) : E := (Profile.Annular.Data.pole_exists a).choose

theorem frame_orthonormal : Orthonormal ℝ ![pole a,a.w,v] := by
  have he := (Profile.Annular.Data.pole_exists a).choose_spec
  change ‖pole a‖ = 1 ∧ inner ℝ v (pole a) = 0 ∧ inner ℝ a.w (pole a) = 0 at he
  have h1 : inner ℝ (pole a) v = 0 := (real_inner_comm _ _).trans he.2.1
  have h2 : inner ℝ (pole a) a.w = 0 := (real_inner_comm _ _).trans he.2.2
  have h3 : inner ℝ a.w v = 0 := (real_inner_comm _ _).trans a.orth
  constructor
  · intro i
    fin_cases i
    · exact he.1
    · exact a.norm_w
    · exact a.norm_v
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact h1
      | exact h2
      | exact h3
      | exact he.2.1
      | exact he.2.2
      | exact a.orth

theorem direction_dir (x : Coordinates) : P.direction a x =
    dir (pole a) a.w v (AxisCells.rep P.latLength x.2.1 / P.R) (AxisCells.rep (2*π) x.2.2) := by
  have he := (Profile.Annular.Data.pole_exists a).choose_spec
  have hf := a.rotation_fixed (AxisCells.rep (2*π) x.2.2) (pole a) he.2.2 he.2.1
  change a.rotation _ (cos _ • pole a + sin _ • a.w) = _
  rw [map_add,map_smul,map_smul,hf,a.rotation_w]
  rfl

theorem place_measurable : Measurable (P.place a) := by
  have h1 : Measurable fun x : Coordinates => AxisCells.rep P.period x.1 :=
    (AxisCells.rep_measurable _).comp measurable_fst
  have h2 : Measurable fun x : Coordinates => AxisCells.rep P.latLength x.2.1 :=
    (AxisCells.rep_measurable _).comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun x : Coordinates => AxisCells.rep (2*π) x.2.2 :=
    (AxisCells.rep_measurable _).comp (measurable_snd.comp measurable_snd)
  have hp : Measurable P.profile := by unfold profile; fun_prop
  have hd := (dir_cont (pole a) a.w v).measurable.comp ((h2.div_const P.R).prodMk h3)
  have he : P.place a = fun x : Coordinates => (P.R * P.profile (AxisCells.rep P.period x.1)) •
      dir (pole a) a.w v (AxisCells.rep P.latLength x.2.1 / P.R) (AxisCells.rep (2*π) x.2.2) :=
    funext fun x => congrArg _ (P.direction_dir a x)
  rw [he]
  exact ((hp.comp h1).const_mul P.R).smul hd

/-- Integrate one time slice over the sphere. -/
theorem slice_integral (f : E → ℝ≥0∞) (hf : Measurable f) {t : ℝ} (ht : t ∈ Ioo 0 P.period) :
    ∫⁻ y, f (P.place a (t,y)) ∂P.latMeasure.prod lonMeasure =
      ENNReal.ofReal (P.R^2) * ray (pole a) a.w v f (P.radius t) := by
  have hr := P.radius_pos
  rw [P.sphere_integral (fun y => f (P.place a (t,y)))
    (hf.comp ((P.place_measurable a).comp measurable_prodMk_left))]
  unfold ray
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  refine congrArg (ENNReal.ofReal (sin φ) * ·) ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have h1 : P.R*φ ∈ Ico 0 P.latLength := ⟨(mul_pos hr hφ.1).le,by
    rw [latLength,mul_comm]; exact mul_lt_mul_of_pos_right hφ.2 hr⟩
  change f ((P.R * P.profile (AxisCells.rep P.period t)) • P.direction a (t,P.R*φ,θ)) = _
  rw [direction_dir,AxisCells.rep_eq ⟨ht.1.le,ht.2⟩,AxisCells.rep_eq h1,
    AxisCells.rep_eq ⟨hθ.1.le,hθ.2⟩,mul_div_cancel_left₀ _ hr.ne']
  rfl

/-- The cube of the conformal factor as a function of the radius. -/
def volumeWeight (F : Factor P) (b : Bool) (r : ℝ) :=
  ENNReal.ofReal ((F.f (P.heightTime b r) * P.R / r)^3)

theorem weight_measurable (F : Factor P) (b : Bool) : Measurable (P.volumeWeight F b) := by
  have hf : Measurable F.f := (F.continuous.pow 2).measurable
  have hh : Measurable (P.heightTime b) := by
    cases b
    · change Measurable fun r => P.R * log (r/P.R)
      fun_prop
    · change Measurable fun r => P.period - P.R * log (r/P.R)
      fun_prop
  exact ((((hf.comp hh).mul_const P.R).div measurable_id).pow_const 3).ennreal_ofReal

theorem jacobian (F : Factor P) {b : Bool} {t : ℝ} (ht : t ∈ P.halfPeriod b) :
    ENNReal.ofReal (P.profile t) * (ENNReal.ofReal (P.radius t^2) * P.volumeWeight F b (P.radius t)) =
      ENNReal.ofReal (F.f t^3) * ENNReal.ofReal (P.R^2) := by
  have hr := P.radius_pos
  have hp : 0 < P.profile t := exp_pos _
  rw [volumeWeight,radius_height ht,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul (pow_pos (F.positive t) 3).le]
  congr 1
  unfold radius
  field_simp

theorem push (F : Factor P) (b : Bool) :
    ((P.coordMeasure F).restrict {x | P.arc x = b}).map (P.place a) =
      (volume.restrict P.shell).withDensity (fun z => ENNReal.ofReal (P.conformal F b z ^ 3)) := by
  have hm := P.place_measurable a
  have ho := frame_orthonormal a
  have hw := P.weight_measurable F b
  have hs : MeasurableSet P.shell := measurableSet_Icc.preimage measurable_norm
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let ψ := ray (pole a) a.w v f
  have hq : Measurable fun x : Coordinates => f (P.place a x) := hf.comp hm
  have hl : ∫⁻ x in {x | P.arc x = b}, f (P.place a x) ∂P.coordMeasure F =
      ∫⁻ t in P.halfPeriod b, ENNReal.ofReal (F.f t^3) * (ENNReal.ofReal (P.R^2) * ψ (P.radius t)) := by
    have he : {x : Coordinates | P.arc x = b} =
        {t | decide (P.period/2 < AxisCells.rep P.period t) = b} ×ˢ univ := by
      ext x
      exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
    rw [he,coordMeasure,setLIntegral_prod _ hq.aemeasurable,Measure.restrict_univ,
      P.clock_integral F b _ hq.lintegral_prod_right']
    refine setLIntegral_congr_fun (halfPeriod_meas b) fun t ht => ?_
    exact congrArg _ (P.slice_integral a f hf (halfPeriod_mem ht))
  let g := (Icc P.R (5*P.R)).indicator (P.volumeWeight F b)
  have hr : ∫⁻ z in P.shell, ENNReal.ofReal (P.conformal F b z^3) * f z =
      ∫⁻ r in Ioo P.R (5*P.R), ENNReal.ofReal (r^2) * (P.volumeWeight F b r * ψ r) := by
    have h1 (z : E) : P.shell.indicator
        (fun z => ENNReal.ofReal (P.conformal F b z^3) * f z) z = g ‖z‖ * f z :=
      indicator_mul_left P.shell (fun z => P.volumeWeight F b ‖z‖) f
    have h2 : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r^2) * ray (pole a) a.w v (fun z => g ‖z‖ * f z) r =
        (Icc P.R (5*P.R)).indicator
          (fun r => ENNReal.ofReal (r^2) * (P.volumeWeight F b r * ψ r)) r := by
      intro r hr
      rw [ray_radial ho g f hf (le_of_lt hr)]
      by_cases h : r ∈ Icc P.R (5*P.R)
      · rw [indicator_of_mem h]
        exact congrArg (fun c => ENNReal.ofReal (r^2) * (c * ψ r)) (indicator_of_mem h _)
      · rw [indicator_of_notMem h]
        have hg : g r = 0 := indicator_of_notMem h _
        rw [hg,zero_mul,mul_zero]
    have hg : Measurable fun z : E => g ‖z‖ * f z :=
      ((hw.indicator measurableSet_Icc).comp measurable_norm).mul hf
    rw [← lintegral_indicator hs,lintegral_congr h1,polar ho _ hg,
      setLIntegral_congr_fun measurableSet_Ioi h2,setLIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_left (show Icc P.R (5*P.R) ⊆ Ioi 0 from
        fun r hr => P.radius_pos.trans_le hr.1),
      setLIntegral_congr Ioo_ae_eq_Icc]
  have hc : Measurable fun z : E => ENNReal.ofReal (P.conformal F b z^3) := hw.comp measurable_norm
  rw [lintegral_map hf hm,hl,lintegral_withDensity_eq_lintegral_mul _ hc hf]
  change _ = ∫⁻ z in P.shell, ENNReal.ofReal (P.conformal F b z^3) * f z
  rw [hr,radius_integral b]
  refine setLIntegral_congr_fun (halfPeriod_meas b) fun t ht => ?_
  have hj := congrArg (· * ψ (P.radius t)) (P.jacobian F ht)
  simpa only [mul_assoc] using hj.symm

end Ordered.Charts.Physical
end
