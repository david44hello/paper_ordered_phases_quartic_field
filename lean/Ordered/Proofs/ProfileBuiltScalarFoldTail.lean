-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldFlat

/-! The fourth powers of the lattice Green function outside a ball, and integrals of powers of the inverse distance over one copy, uniform in the base point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.CubicWindow
open Charts

variable {h r : ℝ}

/-- The lattice fourth power outside a ball, and its limit. -/
def sf_tail4 (h r : ℝ) : ℝ := ∫ x : Pt, if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^4
def sf_outer4 (r : ℝ) : ℝ := ∫ x : Pt, if ‖x‖ < r then 0 else Curvature.yukawaG ‖x‖^4

theorem sf_far (hh : 0 < h) (hr : 0 < r) {z : Lattice} (hz : ¬gap h 0 z < r^2) : E h z ≤ 34992/r := by
  rw [gap_origin] at hz
  have h1 : r ≤ ‖pt h z‖ := by
    by_contra! h3
    exact hz (pow_lt_pow_left₀ h3 (norm_nonneg _) (by norm_num))
  have h2 := E_near hh (le_refl 0) z (pt h z) fun k => by simp [pt_apply]
  rw [le_div_iff₀ hr]
  have := mul_le_mul_of_nonneg_left h1 (E_nn hh z)
  linarith

theorem sf_major4 (hr : 0 < r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ r/2 → ∀ x : Pt,
    ‖if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^4‖ ≤ K*(1+‖x‖)^(-(6:ℝ)) := by
  obtain ⟨K,hK,h1⟩ := tail_major hr
  refine ⟨34992/r*K,by positivity,fun h hh h2 h3 x => ?_⟩
  have h4 := h1 h hh h2 h3 x
  split at h4
  · rename_i hg
    rw [ite_eq_left hg,mul_assoc,norm_zero]
    rw [norm_zero] at h4
    exact mul_nonneg (by positivity) h4
  · rename_i hg
    rw [ite_eq_right hg,pow_succ',norm_mul,mul_assoc]
    refine mul_le_mul ?_ h4 (norm_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg (E_nn hh _)]
    exact sf_far hh hr hg

theorem sf_tail4_meas (h r : ℝ) :
    Measurable fun x : Pt => if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^4 :=
  (measurable_of_countable fun z : Lattice => if gap h 0 z < r^2 then (0:ℝ) else E h z^4).comp (cell_meas h)

theorem sf_split4 (hh : 0 < h) (h1 : h ≤ 1) (hr : 0 < r) (h2 : h ≤ r/2) :
    h^3*∑' z, E h z^4 = ∑ z ∈ (gap_finite hh 0 (r^2)).toFinset, h^3*E h z^4 + sf_tail4 h r := by
  obtain ⟨K,-,hK⟩ := sf_major4 hr
  have hi : Integrable fun x : Pt => if gap h 0 (cell h x) < r^2 then 0 else E h (cell h x)^4 :=
    (major_int K).mono' (sf_tail4_meas h r).aestronglyMeasurable (ae_of_all _ (hK h hh h1 h2))
  have ho := sum_cells hh (F := fun z => if gap h 0 z < r^2 then 0 else E h z^4) hi
  let A := (gap_finite hh 0 (r^2)).toFinset
  have hin : HasSum (fun z => if gap h 0 z < r^2 then h^3*E h z^4 else 0) (∑ z ∈ A, h^3*E h z^4) := by
    have : HasSum (fun z => if gap h 0 z < r^2 then h^3*E h z^4 else 0)
        (∑ z ∈ A, if gap h 0 z < r^2 then h^3*E h z^4 else 0) :=
      hasSum_sum_of_ne_finset_zero fun z hz => by
        have : ¬ gap h 0 z < r^2 := by simpa [A] using hz
        simp [this]
    rwa [Finset.sum_congr rfl fun z hz => ite_eq_left (show gap h 0 z < r^2 by simpa [A] using hz)] at this
  have hs := hin.add ho
  rw [← tsum_mul_left]
  refine (hs.congr_fun fun z => ?_).tsum_eq
  by_cases hz : gap h 0 z < r^2 <;> simp [hz]

theorem sf_tail4_limit (hr : 0 < r) {e : ℕ → ℝ} (hl : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n) :
    Tendsto (fun n => sf_tail4 (e n) r) atTop (𝓝 (sf_outer4 r)) := by
  obtain ⟨K,-,hK⟩ := sf_major4 hr
  refine tendsto_integral_filter_of_dominated_convergence (fun x : Pt => K*(1+‖x‖)^(-(6:ℝ)))
    (Eventually.of_forall fun n => (sf_tail4_meas _ r).aestronglyMeasurable) ?_ (major_int K) ?_
  · filter_upwards [hl.eventually (gt_mem_nhds (by positivity : 0 < min 1 (r/2)))] with n hn
    exact ae_of_all _ (hK _ (hp n) (hn.le.trans (min_le_left ..)) (hn.le.trans (min_le_right ..)))
  · have hs : ∀ᵐ x : Pt, x ∉ Metric.sphere (0:Pt) r :=
      measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume _ _)
    filter_upwards [hs] with x hx
    have hne : ‖x‖ ≠ r := by simpa using hx
    have hz (k : Fin 3) : Tendsto (fun n => e n * cell (e n) x k) atTop (𝓝 (x k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => cell_near (hp n) x k) ?_
      simpa using hl.const_mul 2⁻¹
    have hg : Tendsto (fun n => gap (e n) 0 (cell (e n) x)) atTop (𝓝 (‖x‖^2)) := by
      rw [norm_sum]
      refine tendsto_finsetSum _ fun k _ => ?_
      simpa using (hz k).pow 2
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : ‖x‖^2 < r^2 := pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
      rw [ite_eq_left h1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hg.eventually (gt_mem_nhds h2)] with n hn
      rw [ite_eq_left hn]
    · have h2 : r^2 < ‖x‖^2 := pow_lt_pow_left₀ h1 hr.le (by norm_num)
      rw [ite_eq_right h1.not_gt]
      refine ((E_limit hl hp hz (hr.trans h1) (norm_sum x).symm).pow 4).congr' ?_
      filter_upwards [hg.eventually (lt_mem_nhds h2)] with n hn
      rw [ite_eq_right hn.not_gt]

/-- Powers of the inverse distance below the dimension. -/
theorem sf_ball_integrable (L : ℝ) :
    IntegrableOn (fun x : Pt => (‖x‖⁻¹)^2*Real.sqrt (‖x‖⁻¹)) (Metric.ball 0 L) := by
  have h1 := integrableOn_fun_norm_addHaar (volume : Measure Pt)
    (f := fun t : ℝ => (t⁻¹)^2*Real.sqrt (t⁻¹)) (r := L)
  rw [h1]
  have h2 : IntegrableOn (fun t : ℝ => t^(-(1:ℝ)/2)) (Ioo 0 L) := by
    rcases le_or_gt L 0 with hL | hL
    · rw [Ioo_eq_empty (not_lt.mpr hL)]; exact integrableOn_empty
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) (r := -(1:ℝ)/2) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le] at this
    exact this.mono_set Ioo_subset_Ioc_self
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have h3 : Module.finrank ℝ Pt = 3 := by simp [Pt]
  have h4 := ht.1
  simp only [h3, smul_eq_mul]
  rw [show -(1:ℝ)/2 = -(1/2) by norm_num, Real.rpow_neg h4.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  field_simp

end Ordered.CubicWindow

namespace Ordered.Charts.Physical
open CubicWindow

variable (P : Physical) {v : E} (a : Motion.Axes v) (s : Bool)

/-- The integral of a power of the inverse distance over one copy, uniform in the base point. -/
theorem sf_inv_uniform (F : Factor P) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ x : Coordinates,
    ∫⁻ y, ENNReal.ofReal (P.sf_inv s a x y^2*Real.sqrt (P.sf_inv s a x y)) ∂P.coordMeasure F ≤ B := by
  have hR := P.radius_pos
  obtain ⟨b,hb,hq⟩ := P.sf_conformal_bound s F
  let ψ (w : E) : ℝ := (‖w‖⁻¹)^2*Real.sqrt (‖w‖⁻¹)
  have hψm : Measurable ψ := by unfold ψ; fun_prop
  have hψ0 (w : E) : 0 ≤ ψ w := by unfold ψ; positivity
  let I := ∫⁻ w in Metric.ball (0:E) (12*P.R), ENNReal.ofReal (ψ w)
  have hI : I ≠ ⊤ := by
    have h1 := (sf_ball_integrable (12*P.R)).hasFiniteIntegral
    have h2 := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hψ0)).mp h1
    exact h2.ne
  refine ⟨ENNReal.ofReal b*I,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI,fun x => ?_⟩
  have hx : ‖P.place a x‖ ≤ 5*P.R := (P.sf_place_shell a x).2
  have h1 : (∫⁻ y, ENNReal.ofReal (P.sf_inv s a x y^2*Real.sqrt (P.sf_inv s a x y)) ∂P.coordMeasure F) =
      ∫⁻ y in {y | P.arc y = s}, ENNReal.ofReal (ψ (P.place a y - P.place a x)) ∂P.coordMeasure F := by
    rw [← lintegral_indicator (P.sf_copy_measurable s)]
    refine lintegral_congr fun y => ?_
    by_cases hy : P.arc y = s
    · rw [indicator_of_mem (show y ∈ {y | P.arc y = s} from hy),sf_inv,ite_eq_left hy]
    · rw [indicator_of_notMem (show y ∉ {y | P.arc y = s} from hy),sf_inv,ite_eq_right hy]
      simp
  rw [h1,P.sf_push_lintegral a s F (g := fun z => ENNReal.ofReal (ψ (z - P.place a x)))
    (hψm.comp (measurable_id.sub_const _)).ennreal_ofReal]
  have hS : MeasurableSet P.shell := measurable_norm measurableSet_Icc
  calc
    _ ≤ ∫⁻ z in P.shell, ENNReal.ofReal b*ENNReal.ofReal (ψ (z - P.place a x)) :=
      setLIntegral_mono' hS fun z hz => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hq z hz)) _
    _ = ENNReal.ofReal b*∫⁻ z in P.shell, ENNReal.ofReal (ψ (z - P.place a x)) :=
      lintegral_const_mul _ (hψm.comp (measurable_id.sub_const _)).ennreal_ofReal
    _ ≤ ENNReal.ofReal b*I := by
      gcongr
      have h2 : (∫⁻ w in Metric.ball (0:E) (12*P.R), ENNReal.ofReal (ψ w)) =
          ∫⁻ z, (Metric.ball (0:E) (12*P.R)).indicator (fun w => ENNReal.ofReal (ψ w)) (z - P.place a x) := by
        rw [lintegral_sub_right_eq_self fun w => (Metric.ball (0:E) (12*P.R)).indicator
          (fun w => ENNReal.ofReal (ψ w)) w,lintegral_indicator Metric.isOpen_ball.measurableSet]
      change _ ≤ ∫⁻ w in Metric.ball (0:E) (12*P.R), ENNReal.ofReal (ψ w)
      rw [h2,← lintegral_indicator hS]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ P.shell
      · have h3 : z - P.place a x ∈ Metric.ball (0:E) (12*P.R) := by
          rw [mem_ball_zero_iff]
          have := norm_sub_le z (P.place a x)
          linarith [hz.2]
        rw [indicator_of_mem hz,indicator_of_mem h3]
      · rw [indicator_of_notMem hz]
        exact zero_le

end Ordered.Charts.Physical
end
