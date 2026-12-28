-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchFlatMass

/-! The tests have one Lipschitz constant, they converge with their parameter, and the limits of the coefficients are measurable. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField RingModes.Model

variable (P : Charts.Physical)

theorem match_exp_lip {x y : ℝ} (hx : x ≤ Real.log 5) (hy : y ≤ Real.log 5) :
    |Real.exp x - Real.exp y| ≤ 5*|x-y| := by
  have key {x y : ℝ} (hx : x ≤ Real.log 5) (h : y ≤ x) : |Real.exp x - Real.exp y| ≤ 5*|x-y| := by
    have h₁ : Real.exp x ≤ 5 := (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by norm_num))
    have h₂ := Real.add_one_le_exp (y-x)
    have h₃ : Real.exp y = Real.exp x * Real.exp (y-x) := by rw [← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h),h₃]
    have h₄ := Real.exp_pos x
    nlinarith
  rcases le_total y x with h | h
  · exact key hx h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact key hy h

theorem match_profile_lip {t u : ℝ} :
    |P.profile t - P.profile u| ≤ 5*|t-u| := by
  have hr := P.radius_pos
  have hT : P.period = 2*(P.R*Real.log 5) := rfl
  have hm (t : ℝ) : min t (P.period - t) / P.R ≤ Real.log 5 := by
    rw [div_le_iff₀ hr]
    have h1 := min_le_left t (P.period - t)
    have h2 := min_le_right t (P.period - t)
    linarith
  refine (match_exp_lip (hm t) (hm u)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← sub_div,abs_div,abs_of_pos hr]
  refine (div_le_self (abs_nonneg _) P.hR).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  refine max_le le_rfl (le_of_eq ?_)
  rw [show P.period - t - (P.period - u) = u - t by ring,abs_sub_comm]

theorem match_gap_lip (R t u : ℝ) : |Collars.gap R t - Collars.gap R u| ≤ |t-u| := by
  unfold Collars.gap
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_abs_sub_abs_le_abs_sub _ _)
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  · exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by congr 1; ring)
  · exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by congr 1; ring)

variable {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b)

include hb' in
theorem match_ramp_lip (t u : ℝ) : |(ramp P.R hb).χ t - (ramp P.R hb).χ u| ≤ |t-u|/4 := by
  change |max 0 (min 1 ((Collars.gap P.R t - b)/b)) - max 0 (min 1 ((Collars.gap P.R u - b)/b))| ≤ _
  have h₁ : |(Collars.gap P.R t - b)/b - (Collars.gap P.R u - b)/b| ≤ |t-u|/4 := by
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hb]
    exact div_le_div₀ (abs_nonneg _) (match_gap_lip _ _ _) (by norm_num) hb'
  have h0 : 0 ≤ |t-u|/4 := by positivity
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using h0) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using h0) h₁)

include hb' in
theorem match_lip {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5) (w : Bool) :
    P.LipProfile 6 (test (ramp P.R hb) x w) where
  range := valid_test (ramp P.R hb) P.radius_pos hx w
  lip t ht u hu := by
    have hp := match_profile_lip P (t := t) (u := u)
    cases w
    · exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    · change |P.profile t + (ramp P.R hb).χ t * (x - P.profile t) -
        (P.profile u + (ramp P.R hb).χ u * (x - P.profile u))| ≤ _
      have he : P.profile t + (ramp P.R hb).χ t * (x - P.profile t) -
          (P.profile u + (ramp P.R hb).χ u * (x - P.profile u)) =
          (1 - (ramp P.R hb).χ t) * (P.profile t - P.profile u) +
            ((ramp P.R hb).χ t - (ramp P.R hb).χ u) * (x - P.profile u) := by ring
      have hr := (ramp P.R hb).range t
      have hpu : P.profile u ∈ Icc (1:ℝ) 5 := profile_mem P.radius_pos hu
      have h₁ : |(1 - (ramp P.R hb).χ t) * (P.profile t - P.profile u)| ≤ 1*(5*|t-u|) :=
        match_abs_mul (abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩) hp
      have h₂ : |((ramp P.R hb).χ t - (ramp P.R hb).χ u) * (x - P.profile u)| ≤ |t-u|/4*4 :=
        match_abs_mul (match_ramp_lip P hb hb' t u)
          (abs_le.mpr ⟨by linarith [hx.1,hpu.2],by linarith [hx.2,hpu.1]⟩)
      rw [he]
      exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  ends := by
    have hT := P.period_pos
    have h0 : P.profile 0 = P.profile P.period := by
      unfold Charts.Physical.profile
      rw [sub_zero,sub_self,min_comm]
    cases w
    · exact h0
    · have g₁ : Collars.gap P.R 0 ≤ b := (min_le_left _ _).trans (by simpa using hb.le)
      have g₂ : Collars.gap P.R P.period ≤ b := by
        refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
        have : P.period - period P.R = 0 := sub_self _
        rw [this,abs_zero]
        exact hb.le
      exact (ramp_buffer P.R 0 hb g₁ x).trans (h0.trans (ramp_buffer P.R P.period hb g₂ x).symm)

include hb' in
theorem match_tests {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 5) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)
    (hl : Tendsto α atTop (𝓝 x)) (w : Bool) :
    MatchTests P 6 (fun i => test (ramp P.R hb) (α i) w) (test (ramp P.R hb) x w) where
  each i := match_lip P hb hb' (hα i) w
  limit := match_lip P hb hb' hx w
  lim := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with i hi t _
    cases w
    · simpa [test] using hε
    · refine lt_of_le_of_lt ?_ hi
      change |P.profile t + (ramp P.R hb).χ t * (x - P.profile t) -
        (P.profile t + (ramp P.R hb).χ t * (α i - P.profile t))| ≤ |α i - x|
      have hr := (ramp P.R hb).range t
      rw [show P.profile t + (ramp P.R hb).χ t * (x - P.profile t) -
        (P.profile t + (ramp P.R hb).χ t * (α i - P.profile t)) =
        (ramp P.R hb).χ t * (x - α i) by ring,abs_mul,abs_of_nonneg hr.1,abs_sub_comm x]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2

theorem match_test_meas (x : ℝ) (w : Bool) : Measurable (test (ramp P.R hb) x w) := by
  cases w
  · exact (continuous_profile P.R).measurable
  · exact ((ramp P.R hb).continuous_patch x).measurable

variable {r : ℝ → ℝ} (hr : Measurable r)
include hr

theorem match_coupling_meas :
    Measurable (fun x => P.k (r (P.clock x)) ((factor P).f (P.clock x))) := by
  have hf : Measurable (factor P).f := ((factor P).continuous.pow 2).measurable
  have ht := match_clock_meas P
  exact ((hr.comp ht).const_mul _).div (hf.comp ht)

theorem matchMass_meas (S : P.HeatFamily (factor P)) {D₁ D₃ : Coordinates → ℝ} (h₁ : Measurable D₁)
    (h₃ : Measurable D₃) : Measurable (matchMass P width_pos (width_small P) S D₁ D₃ r) := by
  have ht := match_clock_meas P
  have ha := hr.comp ht
  have hf : Measurable (fun x => (factor P).f (P.clock x)) :=
    ((factor P).continuous.pow 2).measurable.comp ht
  have hv : Measurable (fun x => (factor P).potential (P.clock x)) :=
    (factor P).potential_cont.measurable.comp ht
  have hk := match_coupling_meas P hr
  have hg := P.cube_resolvent_measurable S
  have hc : Measurable (matchCorrection P width_pos (width_small P) S r) := by
    have hm : Measurable (fun z : Coordinates × Coordinates =>
        (P.k (r (P.clock z.1)) ((factor P).f (P.clock z.1)) -
          P.k (r (P.clock z.2)) ((factor P).f (P.clock z.2))) * P.resolvent S z ^ 3) :=
      ((hk.comp measurable_fst).sub (hk.comp measurable_snd)).mul (hg.pow_const 3)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable P.dR := by
    unfold Charts.Physical.dR Charts.Physical.B Charts.Physical.J
    fun_prop
  exact ((((hv.sub_const 1).add ((hd.comp ha).div (hf.pow_const 2))).add
    ((hk.const_mul 12).mul h₁)).add ((((hk.pow_const 2).mul h₃).add (hk.mul hc)).const_mul 96)).div_const 2

omit hr in
/-- Finitely many exceptions are absorbed in the constant. -/
theorem match_absorb {T : ℕ → ℝ → Prop} (mono : ∀ i x y, x ≤ y → T i x → T i y)
    (each : ∀ i, ∃ x, T i x) {d₀ : ℝ} (he : ∀ᶠ i in atTop, T i d₀) : ∃ d, d₀ ≤ d ∧ ∀ i, T i d := by
  choose D hD using each
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨M,hM⟩ := Finset.exists_le ((Finset.range N).image D)
  refine ⟨max d₀ M,le_max_left _ _,fun i => ?_⟩
  by_cases hi : i < N
  · exact mono i _ _ ((hM _ (Finset.mem_image_of_mem D (Finset.mem_range.mpr hi))).trans
      (le_max_right _ _)) (hD i)
  · exact mono i _ _ (le_max_left _ _) (hN i (not_lt.mp hi))

end Ordered.Profile.Built
end
