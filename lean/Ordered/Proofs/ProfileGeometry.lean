-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileCharts
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The two reflected cubic annuli and their exact Jacobian

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

open scoped Interval
open MeasureTheory.Measure

abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {R b x : ℝ}

/-- Clamp to the two endpoints, where the collar is untouched. This
makes the physical profile continuous even at the center of the cube. -/
def clock (R r : ℝ) := R * Real.log (max 1 (min 5 (r/R)))

def arc (R : ℝ) (v : Bool) (t : ℝ) := if v then period R-t else t

def radial (R : ℝ) (hb : 0 < b) (x : ℝ) (v : Bool) (r : ℝ) :=
  ratio (ramp R hb) x (arc R v (clock R r))

theorem clock_mem (hr : 0 < R) (r : ℝ) : clock R r ∈ Icc 0 (halfTime R) := by
  have h : 1 ≤ max 1 (min 5 (r/R)) := le_max_left _ _
  exact ⟨mul_nonneg hr.le (Real.log_nonneg h), mul_le_mul_of_nonneg_left
    (Real.log_le_log (zero_lt_one.trans_le h) (max_le (by norm_num) (min_le_left _ _))) hr.le⟩

theorem clock_cont (R : ℝ) : Continuous (clock R) := by
  refine continuous_const.mul (Continuous.log ?_ ?_)
  · fun_prop
  · intro r
    exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem arc_cont (R : ℝ) (v : Bool) : Continuous (arc R v) := by
  unfold arc
  cases v <;> simp <;> fun_prop

theorem arc_mem (hr : 0 < R) {s : ℝ} (hs : s ∈ Icc 0 (halfTime R)) (v : Bool) :
    arc R v s ∈ Icc 0 (period R) := by
  have := halfTime_pos hr
  cases v <;> simp only [arc,period,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;>
    constructor <;> linarith [hs.1,hs.2]

theorem radial_mem (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    (v : Bool) (r : ℝ) : radial R hb x v r ∈ ratios :=
  ratio_mem _ hr hx (arc_mem hr (clock_mem hr r) v)

theorem radial_cont (R : ℝ) (hb : 0 < b) (x : ℝ) (v : Bool) :
    Continuous (radial R hb x v) :=
  (ratio_cont _ _).comp ((arc_cont _ _).comp (clock_cont _))

theorem radial_unit (hr : 0 < R) (hb : 0 < b) (v : Bool) {r : ℝ}
    (hout : r ≤ R ∨ 5*R ≤ r) : radial R hb x v r = 1 := by
  apply buffered_ratio
  rcases hout with h | h
  · have hc : clock R r = 0 := by
      rw [clock,max_eq_left ((min_le_right _ _).trans ((div_le_iff₀ hr).mpr (by linarith))),
        Real.log_one,mul_zero]
    rw [hc]
    cases v <;> simp [gap,arc,hb.le]
  · have hc : clock R r = halfTime R := by
      rw [clock,min_eq_left ((le_div_iff₀ hr).mpr h),max_eq_right (by norm_num)]
      rfl
    have he : arc R v (clock R r) = halfTime R := by
      rw [hc]
      cases v <;> simp [arc,period]
      ring
    simp [he,gap,hb.le]

theorem clock_inverse (hr : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (halfTime R)) :
    clock R (R * rise R t) = t := by
  obtain ⟨hl,hu⟩ := rise_mem hr ht
  rw [clock,mul_div_cancel_left₀ _ hr.ne',min_eq_right hu,max_eq_right hl,
    rise,Real.log_exp,mul_div_cancel₀ _ hr.ne']

theorem arc_profile (hr : 0 < R) (v : Bool) {s : ℝ} (hs : s ∈ Icc 0 (halfTime R)) :
    profile R (arc R v s) = rise R s := by
  have := halfTime_pos hr
  cases v
  · simp only [arc,Bool.false_eq_true,ite_false,profile,min_eq_left (show s ≤ 2*halfTime R-s
      by linarith [hs.2])]
  · have h : s ≤ period R-s := by unfold period; linarith [hs.2]
    change rise R (min (period R-s) (period R-(period R-s))) = _
    rw [sub_sub_cancel,min_eq_right h]

/-- Radial integration on any ambient region containing the ball of
radius 5R. No boundary term comes from the inner excluded ball. -/
theorem polar (hr : 0 < R) {D : Set Space} (hD : Metric.closedBall (0:Space) (5*R) ⊆ D)
    {g : ℝ → ℝ} (hg : ∀ r, r ≤ R ∨ 5*R ≤ r → g r = 0) :
    (∫ z in D, g ‖z‖) = 4*Real.pi * ∫ r in R..5*R, r^2 * g r := by
  have he : (∫ z in D, g ‖z‖) = ∫ z : Space, g ‖z‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hg _ (.inr (le_of_not_ge
      (fun h => hz (hD (by simpa using h))))))
  have hI : Ioc R (5*R) ⊆ Ioi (0:ℝ) := fun _ h => hr.trans h.1
  have ha : (∫ r in Ioi (0:ℝ), r^2 * g r) = ∫ r in R..5*R, r^2 * g r := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hI ?_
    intro r h
    have ho : r ≤ R ∨ 5*R ≤ r := by
      by_contra! hn
      exact h.2 ⟨hn.1,hn.2.le⟩
    rw [hg r ho,mul_zero]
  rw [he,integral_fun_norm_addHaar volume g]
  simp only [Space,finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,nsmul_eq_mul,
    smul_eq_mul,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  rw [ha]
  simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi*4/3 by positivity)]
  ring

/-- r=R exp(t/R) on either arc gives the *third* dilation power. -/
theorem radial_substitution (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    (v : Bool) {f : ℝ → ℝ} (hf : ContinuousOn f ratios) :
    4*Real.pi * (∫ r in R..5*R, r^2 * f (radial R hb x v r)) =
      ∫ t in 0..halfTime R, area R * profile R (arc R v t)^3 *
        f (ratio (ramp R hb) x (arc R v t)) := by
  have hg : Continuous (fun r => r^2 * f (radial R hb x v r)) :=
    (continuous_id.pow 2).mul
      (hf.comp_continuous (radial_cont _ _ _ _) (radial_mem hr hb hx v))
  have hd (t : ℝ) : HasDerivAt (fun s => R*rise R s) (rise R t) t := by
    unfold rise
    convert (((hasDerivAt_id' t).div_const R).exp.const_mul R) using 1
    field_simp
  have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := halfTime R)
    (fun t _ => hd t) (by unfold rise; fun_prop) hg
  rw [show R*rise R 0 = R by simp [rise],
      show R*rise R (halfTime R) = 5*R by
        rw [rise,halfTime,mul_div_cancel_left₀ _ hr.ne',Real.exp_log (by norm_num),mul_comm] ] at hs
  rw [← hs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (halfTime_pos hr).le]
  intro t ht
  simp only [Function.comp_apply,radial,clock_inverse hr ht,arc_profile hr v ht,area]
  ring

/-- Both charts have the same ambient cubic torus and independent tests. -/
theorem jacobian (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    {D : Set Space} (hD : Metric.closedBall (0:Space) (5*R) ⊆ D)
    (f : ℝ → ℝ) (hf : ContinuousOn f ratios) (hu : f 1 = 0) :
    (∫ z in D, f (radial R hb x false ‖z‖)) + (∫ z in D, f (radial R hb x true ‖z‖)) =
      ∫ t in Ioc 0 (period R), area R * profile R t^3 * f (ratio (ramp R hb) x t) := by
  let g := fun t => area R * profile R t^3 * f (ratio (ramp R hb) x t)
  have h (v : Bool) : (∫ z in D, f (radial R hb x v ‖z‖)) =
      ∫ t in 0..halfTime R, g (arc R v t) := by
    rw [polar hr hD (g := fun r => f (radial R hb x v r))
      (fun r ho => by rw [radial_unit hr hb v ho,hu])]
    exact radial_substitution hr hb hx v hf
  have hc : ContinuousOn g (Icc 0 (period R)) :=
    (continuousOn_const.mul ((continuous_profile R).continuousOn.pow 3)).mul
      (hf.comp (ratio_cont _ _).continuousOn (fun _ ht => ratio_mem _ hr hx ht))
  have hl := halfTime_pos hr
  have hu' : halfTime R ≤ period R := by unfold period; linarith
  have hi := ContinuousOn.intervalIntegrable_of_Icc hl.le
    (hc.mono (Icc_subset_Icc_right hu')) (μ := volume)
  have hj := ContinuousOn.intervalIntegrable_of_Icc hu'
    (hc.mono (Icc_subset_Icc_left hl.le)) (μ := volume)
  have hs : (∫ t in 0..halfTime R, g (period R-t)) = ∫ t in halfTime R..period R, g t := by
    simpa only [sub_zero,show period R - halfTime R = halfTime R by unfold period; ring]
      using intervalIntegral.integral_comp_sub_left (a := 0) (b := halfTime R) g (period R)
  rw [h,h]
  change (∫ t in 0..halfTime R, g t) + (∫ t in 0..halfTime R, g (period R-t)) =
    ∫ t in Ioc 0 (period R), g t
  rw [hs,intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_of_le (period_pos hr).le]

/-- Exact normalization of one annulus before multiplying by the profile. -/
theorem annulus_volume (hr : 0 < R) :
    (∫ t in 0..halfTime R, area R * rise R t^3) = (496*Real.pi/3)*R^3 := by
  simp only [mul_comm (area R)]
  exact canonical_chart_annulus_volume hr.ne'

/-- Choose a dyadic side before passing to the mesh. -/
theorem dyadic_side (hr : 1 ≤ R) :
    ∃ n : ℕ, 16*R ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 32*R := by
  have h : ∃ n : ℕ, 16*R ≤ (2:ℝ)^n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (16*R))).exists
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  have hn : Nat.find h ≠ 0 := by
    intro hz
    have he := Nat.find_spec h
    rw [hz,pow_zero] at he
    linarith
  have hl := lt_of_not_ge (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  calc
    _ = (2:ℝ)^(Nat.find h-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by linarith

def box (H : ℝ) := {z : Space | ∀ j, |z j| ≤ H/2}

theorem box_contains {H : ℝ} (hr : 0 < R) (hh : 16*R ≤ H) :
    Metric.closedBall (0:Space) (5*R) ⊆ box H := by
  intro z hz j
  have h : ‖z‖ ≤ 5*R := by simpa using hz
  have h' : |z j| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z j
  linarith

theorem box_finite {H : ℝ} (hh : 0 ≤ H) :
    IsFiniteMeasure (volume.restrict (box H)) := by
  have hs : box H ⊆ Metric.closedBall (0:Space) H := by
    intro z hz
    simp only [Metric.mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) hh).mp
    rw [EuclideanSpace.norm_sq_eq]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hz j) 2)
    simp only [Real.norm_eq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at *
    norm_num at h
    simp only [sq_abs]
    linarith [sq_nonneg H]
  exact ⟨by rw [Measure.restrict_apply_univ]; exact
    lt_of_le_of_lt (measure_mono hs) (isCompact_closedBall _ _).measure_lt_top⟩

end Ordered.Profile
