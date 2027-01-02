-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitRow

/-! Values of a periodic function on the two copies near one of the two spheres. The difference is of first order, and the sum is of second order when the function vanishes at both times. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace Ordered.Charts.Physical

theorem log_near {x : ℝ} (hx : 1/2 ≤ x) : |log x| ≤ 2*|x-1| := by
  have h0 : 0 < x := by linarith
  have h1 := log_le_sub_one_of_pos h0
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [log_inv] at h2
  rcases le_total 1 x with h | h
  · rw [abs_of_nonneg (log_nonneg h), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (log_nonpos h0.le h), abs_of_nonpos (by linarith)]
    have h3 : x⁻¹ - 1 ≤ 2*(1-x) := by
      rw [show x⁻¹ - 1 = (1-x)/x by field_simp, div_le_iff₀ h0]
      nlinarith
    linarith

variable {P : Physical}

def Close (P : Physical) (h : ℝ) (z : E) : Prop := |‖z‖ - P.R| ≤ 2*h ∨ |‖z‖ - 5*P.R| ≤ 2*h

theorem period_large (P : Physical) : 2*P.R ≤ P.period := by
  have h : 1 ≤ log 5 := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith [exp_one_lt_d9]
  unfold period
  have := P.radius_pos
  nlinarith

/-- The time of a point near one of the spheres. -/
theorem close_time {h : ℝ} (hh : h ≤ P.R/8) {z : E} (hz : Close P h z) :
    ∃ t₀, (t₀ = 0 ∨ t₀ = P.period/2) ∧ ∃ s, |s| ≤ 4*h ∧ P.heightTime false ‖z‖ = t₀ + s := by
  have hR := P.radius_pos
  rcases hz with hz | hz
  · refine ⟨0, Or.inl rfl, P.R * log (‖z‖/P.R), ?_, by simp [heightTime]⟩
    have h1 : 1/2 ≤ ‖z‖/P.R := by
      rw [le_div_iff₀ hR]; linarith [(abs_le.mp hz).1]
    rw [abs_mul, abs_of_pos hR]
    calc _ ≤ P.R * (2*|‖z‖/P.R - 1|) := mul_le_mul_of_nonneg_left (log_near h1) hR.le
      _ = 2*|‖z‖ - P.R| := by
          rw [show ‖z‖/P.R - 1 = (‖z‖ - P.R)/P.R by field_simp, abs_div, abs_of_pos hR]
          field_simp
      _ ≤ _ := by linarith
  · refine ⟨P.period/2, Or.inr rfl, P.R * log (‖z‖/(5*P.R)), ?_, ?_⟩
    · have h1 : 1/2 ≤ ‖z‖/(5*P.R) := by
        rw [le_div_iff₀ (by positivity)]; linarith [(abs_le.mp hz).1]
      have h5 : 0 < 5*P.R := by positivity
      rw [abs_mul, abs_of_pos hR]
      calc _ ≤ P.R * (2*|‖z‖/(5*P.R) - 1|) := mul_le_mul_of_nonneg_left (log_near h1) hR.le
        _ = 2/5*|‖z‖ - 5*P.R| := by
            rw [show ‖z‖/(5*P.R) - 1 = (‖z‖ - 5*P.R)/(5*P.R) by field_simp, abs_div, abs_of_pos h5]
            field_simp
        _ ≤ _ := by linarith [abs_nonneg (‖z‖ - 5*P.R)]
    · have hz0 : 0 < ‖z‖ := by linarith [(abs_le.mp hz).1]
      simp only [heightTime, Bool.false_eq_true, ite_false, period]
      rw [log_div hz0.ne' hR.ne', log_div hz0.ne' (by positivity), log_mul (by norm_num) hR.ne']
      ring

theorem time_flip (r : ℝ) : P.heightTime true r = P.period - P.heightTime false r := by
  simp [heightTime]

theorem center_bounds (U : Twice) : ∃ C, 0 ≤ C ∧ ∀ t₀ ∈ Icc 0 P.period, ∀ s, |s| ≤ P.period →
    |U.f (t₀ + s) - U.f (t₀ - s)| ≤ C*|s| ∧ |U.f (t₀ + s) + U.f (t₀ - s) - 2*U.f t₀| ≤ C*s^2 := by
  let J := Icc (-P.period) (2*P.period)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -P.period) (b := 2*P.period)).exists_bound_of_continuousOn
    U.cont₁.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -P.period) (b := 2*P.period)).exists_bound_of_continuousOn
    U.cont.continuousOn
  refine ⟨2*|A| + 2*|B|, by positivity, fun t₀ ht s hs => ?_⟩
  have hm (x : ℝ) (hx : |x| ≤ |s|) : t₀ + x ∈ Icc (-P.period) (2*P.period) := by
    have h1 := abs_le.mp (hx.trans hs)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  constructor
  · have h1 : ‖U.f (t₀ + s) - U.f (t₀ - s)‖ ≤ |A| * ‖(t₀+s) - (t₀-s)‖ := by
      apply (convex_Icc (-P.period) (2*P.period)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (U.first x).hasDerivWithinAt) (fun x hx => (hA x hx).trans (le_abs_self A))
      · simpa [sub_eq_add_neg] using hm (-s) (by rw [abs_neg])
      · exact hm s le_rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show (t₀+s) - (t₀-s) = 2*s by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
    nlinarith [abs_nonneg s, abs_nonneg B, mul_nonneg (abs_nonneg B) (abs_nonneg s)]
  · have h2 := second_diff (g := fun x => U.f (t₀ + x)) (g₁ := fun x => U.f₁ (t₀ + x))
      (g₂ := fun x => U.f₂ (t₀ + x)) (h := |s|) (w := 0) (ε := |B|) (abs_nonneg s)
      (fun x _ => by simpa using (U.first (t₀+x)).comp_const_add t₀ x)
      (fun x _ => by simpa using (U.second (t₀+x)).comp_const_add t₀ x)
      (fun x hx => by rw [sub_zero]; exact (hB _ (hm x hx)).trans (le_abs_self B))
    simp only [mul_zero, sub_zero, add_zero, sq_abs] at h2
    have h3 : |U.f (t₀ + s) + U.f (t₀ - s) - 2*U.f t₀| ≤ 2 * |B| * s^2 := by
      rcases abs_choice s with h | h
      · rw [h] at h2; simpa [sub_eq_add_neg] using h2
      · rw [h, neg_neg] at h2
        rw [show U.f (t₀ + s) + U.f (t₀ - s) = U.f (t₀ + -s) + U.f (t₀ + s) by
          rw [sub_eq_add_neg]; ring]
        exact h2
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
    linarith [abs_nonneg A]

/-- The two copies near a sphere. -/
theorem fold_bounds (U : Twice) (hU : Function.Periodic U.f P.period) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ P.R/8 → ∀ z, Close P h z →
      |U.f (P.heightTime false ‖z‖) - U.f (P.heightTime true ‖z‖)| ≤ C*h ∧
      (U.f 0 = 0 → U.f (P.period/2) = 0 →
        |U.f (P.heightTime false ‖z‖) + U.f (P.heightTime true ‖z‖)| ≤ C*h^2) := by
  obtain ⟨C,hC,hb⟩ := center_bounds (P := P) U
  have hR := P.radius_pos
  have hT := period_large P
  refine ⟨16*C, by positivity, fun h h0 hh z hz => ?_⟩
  obtain ⟨t₀,ht,s,hs,he⟩ := close_time hh hz
  have hm : t₀ ∈ Icc 0 P.period := by
    rcases ht with rfl | rfl <;> constructor <;> linarith
  obtain ⟨b1,b2⟩ := hb t₀ hm s (by linarith)
  have hflip : U.f (P.heightTime true ‖z‖) = U.f (t₀ - s) := by
    rw [time_flip, he]
    rcases ht with rfl | rfl
    · rw [← hU (0 - s)]; congr 1; ring
    · congr 1; ring
  rw [he, hflip]
  refine ⟨b1.trans (by nlinarith), fun u0 u1 => ?_⟩
  have hz0 : U.f t₀ = 0 := by rcases ht with rfl | rfl <;> assumption
  rw [hz0, mul_zero, sub_zero] at b2
  refine b2.trans ?_
  have : s^2 ≤ (4*h)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

/-- One lattice step changes a smooth function by the order of the step. -/
theorem step_bound {φ : E → ℝ} (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) {r s : ℝ} (hr : 0 < r) :
    ∃ L, 0 ≤ L ∧ ∀ h, |h| ≤ r/2 → ∀ k, ∀ z ∈ collar r s, |φ (z + h • axis k) - φ z| ≤ L*|h| := by
  have hc (k : Fin 3) : ContinuousOn (fun z => fderiv ℝ φ z (axis k)) {0}ᶜ :=
    (hφ.continuousOn_fderiv_of_isOpen punctured (by norm_num)).clm_apply continuousOn_const
  choose L hL using fun k => (collar_compact (r/2) (s+r/2)).exists_bound_of_continuousOn
    ((hc k).mono (collar_ne (half_pos hr)))
  refine ⟨∑ k, |L k|, by positivity, fun h hh k z hz => ?_⟩
  have hm (t : ℝ) (ht : t ∈ Icc (-|h|) |h|) : z + t • axis k ∈ collar (r/2) (s+r/2) :=
    collar_step hz (axis_norm k) ((abs_le.mpr ht).trans hh)
  have h1 := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => φ (z + t • axis k)) (C := |L k|)
    (fun t ht => (line_first hφ (collar_ne (half_pos hr) (hm t ht))).hasDerivWithinAt)
    (fun t ht => (hL k _ (hm t ht)).trans (le_abs_self _))
    (show (0:ℝ) ∈ Icc (-|h|) |h| by constructor <;> linarith [abs_nonneg h])
    (show h ∈ Icc (-|h|) |h| from abs_le.mp le_rfl)
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact Finset.single_le_sum (f := fun k => |L k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem wave_smooth (b : Bool) (χ : Twice) (Y : Angular) :
    ContDiffOn ℝ 2 (P.wave b χ.f Y) {0}ᶜ := by
  have hR := P.radius_pos
  have hY : ContDiffOn ℝ 2 Y.H {0}ᶜ := by exact_mod_cast contDiffOn_infty.mp Y.smooth 2
  let c := if b then P.period + P.R * log P.R else -(P.R * log P.R)
  let d := if b then -(P.R/2) else P.R/2
  have ht {z : E} (hz : z ≠ 0) : c + d * log (‖z‖^2) = P.heightTime b ‖z‖ := by
    have := norm_pos_iff.mpr hz
    unfold c d heightTime
    rw [log_pow, log_div this.ne' hR.ne']
    split_ifs <;> push_cast <;> ring
  have h1 : ContDiffOn ℝ 2 (fun z : E => log (‖z‖^2)) {0}ᶜ :=
    (contDiff_norm_sq ℝ).contDiffOn.log fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h2 : ContDiffOn ℝ 2 (fun z : E => (χ.affine c d).f (log (‖z‖^2)) * Y.H z) {0}ᶜ :=
    ((χ.affine c d).smooth.comp_contDiffOn h1).mul hY
  refine h2.congr fun z hz => ?_
  simp only [wave, Twice.affine]
  rw [ht hz]

end Ordered.Charts.Physical
end
