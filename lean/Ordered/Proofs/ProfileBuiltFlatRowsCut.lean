-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsFirst

/-! The limiting rows as limits of integrals outside an exclusion, and the dilation of the excluded integrals. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat

/-- The bounds pass to the continuum kernels. -/
theorem site_limit {q : ℝ} (hq : 0 < q) : ∃ C : ℝ, ∀ x : X, x ≠ 0 →
    SiteBound C ‖x‖ (field 1 x) (field q x) (corner q) := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he : ∀ᶠ n in atTop, 0 < ε n := Eventually.of_forall fun n => by positivity
  have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C,hC⟩ := site_eventually (q := fun _ => q) he hq tendsto_const_nhds
  refine ⟨C,fun x hx => ?_⟩
  have hz := near_limit h0 (he.mono fun i hi => cell_near hi x)
  have e := kernel_limit he h0 one_pos tendsto_const_nhds hz hx
  have m := kernel_limit he h0 hq tendsto_const_nhds hz hx
  have d := corner_limit he h0 hq tendsto_const_nhds
  have r : Tendsto (fun n => ε n + ‖pos (ε n) (cell (ε n) x)‖) atTop (𝓝 ‖x‖) := by
    simpa using h0.add hz.norm
  have H (n) (h : 0 < ε n ∧ ∀ z : Z, SiteBound C (ε n + ‖pos (ε n) z‖) (kernel 1 (ε n) z)
    (kernel q (ε n) z) (delta q (ε n) 0)) := h.2 (cell (ε n) x)
  exact ⟨ge_of_tendsto e (hC.mono fun n h => (H n h).e0),ge_of_tendsto m (hC.mono fun n h => (H n h).m0),
    le_of_tendsto (e.mul r) (hC.mono fun n h => (H n h).e1),
    le_of_tendsto (m.mul r) (hC.mono fun n h => (H n h).m1),
    le_of_tendsto (e.mul (r.pow 2)) (hC.mono fun n h => (H n h).e2),
    le_of_tendsto (m.mul (r.pow 2)) (hC.mono fun n h => (H n h).m2),
    le_of_tendsto (e.sub m).abs (hC.mono fun n h => (H n h).gap),
    le_of_tendsto d.abs (hC.mono fun n h => (H n h).diag),
    le_of_tendsto_of_tendsto ((e.sub m).sub d).abs (((continuous_sqrt.tendsto _).comp r).const_mul C)
      (hC.mono fun n h => (H n h).holder)⟩

theorem field_measurable {q : ℝ} (hq : 0 < q) : AEStronglyMeasurable (field q) (volume : Measure X) := by
  have h : Measurable fun x : X => yukawa (√q) (len x) := by unfold yukawa len; fun_prop
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [ae_nonzero] with x hx
  rw [← field_eq (sqrt_pos.mpr hq) hx,sq_sqrt hq.le]

theorem len_le (x : X) : len x ≤ 2*‖x‖ := by
  have h (d : Fin 3) : x d^2 ≤ ‖x‖^2 := sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x d))
    (le_of_abs_le (norm_le_pi_norm x d))
  unfold len
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [h 0,h 1,h 2,sq_nonneg ‖x‖]⟩

theorem len_continuous : Continuous len := by unfold len; fun_prop

theorem cut_bound {f C R η : ℝ} (hη : 0 < η) (hR : η < 2*R) (hf : 0 ≤ f) (hC : 0 ≤ C) (h1 : f*R ≤ C)
    (h2 : f*R^2 ≤ C) : f ≤ 2*C/η ∧ f^2 ≤ (C^2+(2*C/η)^2)*major R := by
  have hR0 : 0 < R := by linarith
  have h3 : f ≤ 2*C/η := by
    rw [le_div_iff₀ hη]
    have := mul_le_mul_of_nonneg_left hR.le hf
    linarith
  refine ⟨h3,?_⟩
  have h4 : f^2 ≤ (2*C/η)^2 := by gcongr
  have h5 := major_nonneg hR0.le
  rcases le_or_gt R 1 with h | h
  · have h6 := (major_small hR0 h).1
    nlinarith [sq_nonneg C,sq_nonneg (2*C/η)]
  · have h6 := (SiteBound.far hf hC h h2).2
    rw [major_large h] at h5 ⊢
    nlinarith [mul_nonneg (sq_nonneg (2*C/η)) h5]

/-- The excluded region of one point. -/
def outside (η : ℝ) : Set X := {x | η < len x}
theorem outside_meas (η : ℝ) : MeasurableSet (outside η) :=
  measurableSet_lt measurable_const len_continuous.measurable

theorem power_integrable_cut {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    IntegrableOn (fun x => field q x^(n+2)) (outside η) := by
  obtain ⟨C,hC⟩ := site_limit hq
  let B := 2*C/η
  refine (major_integrable.const_mul (B^n*(C^2+B^2))).integrableOn.mono'
    ((field_measurable hq).pow _).restrict ?_
  filter_upwards [ae_restrict_mem (outside_meas η),ae_restrict_of_ae ae_nonzero] with x hx hx0
  have h := hC x hx0
  obtain ⟨h1,h2⟩ := cut_bound hη (hx.trans_le (len_le x)) h.m0 h.nonneg h.m1 h.m2
  rw [Real.norm_of_nonneg (pow_nonneg h.m0 _),pow_add,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ h.m0 h1 n) h2 (sq_nonneg _) (pow_nonneg (h.m0.trans h1) n)

theorem len_smul {p : ℝ} (hp : 0 < p) (x : X) : len (p • x) = p*len x := by
  unfold len
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [show (p*x 0)^2+(p*x 1)^2+(p*x 2)^2 = p^2*(x 0^2+x 1^2+x 2^2) by ring,
    sqrt_mul (sq_nonneg p),sqrt_sq hp.le]

theorem field_smul {p : ℝ} (hp : 0 < p) {x : X} (hx : x ≠ 0) :
    field ((1/p)^2) (p • x) = p⁻¹*field 1 x := by
  have h1 := field_eq one_pos hx
  rw [one_pow] at h1
  rw [field_eq (one_div_pos.mpr hp) (smul_ne_zero hp.ne' hx),h1,len_smul hp,yukawa,yukawa]
  have h2 : 1/p*(p*len x) = 1*len x := by field_simp
  have := len_pos hx
  rw [h2]
  field_simp

theorem cut_dilate {p : ℝ} (hp : 0 < p) (η : ℝ) (n : ℕ) :
    ∫ x in outside (p*η), field ((1/p)^2) x^n = p^3*(p⁻¹)^n*∫ x in outside η, field 1 x^n := by
  rw [← integral_indicator (outside_meas _),← integral_indicator (outside_meas _)]
  have h := Measure.integral_comp_smul (volume : Measure X)
    ((outside (p*η)).indicator fun x => field ((1/p)^2) x^n) p
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,abs_of_pos (by positivity),smul_eq_mul] at h
  have h1 : ∫ x : X, (outside (p*η)).indicator (fun x => field ((1/p)^2) x^n) (p • x) =
      (p⁻¹)^n*∫ x, (outside η).indicator (fun x => field 1 x^n) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonzero] with x hx
    have h2 : p • x ∈ outside (p*η) ↔ x ∈ outside η := by
      simp only [outside,mem_ofPred_eq,len_smul hp]
      exact mul_lt_mul_iff_right₀ hp
    by_cases h3 : x ∈ outside η
    · rw [indicator_of_mem h3,indicator_of_mem (h2.mpr h3),field_smul hp hx,mul_pow]
    · rw [indicator_of_notMem h3,indicator_of_notMem (mt h2.mp h3),mul_zero]
  rw [h1] at h
  have h4 : p^3*((p^3)⁻¹*∫ x : X, (outside (p*η)).indicator (fun x => field ((1/p)^2) x^n) x) =
      ∫ x : X, (outside (p*η)).indicator (fun x => field ((1/p)^2) x^n) x := by field_simp
  rw [← h4,← h]
  ring

/-- Removing the exclusion of an integrable function. -/
theorem remove {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    {A : ℝ → Set E} (hA : ∀ η, MeasurableSet (A η)) (h : ∀ᵐ x ∂μ, ∀ᶠ η in 𝓝[>] 0, x ∈ A η) :
    Tendsto (fun η => ∫ x in A η, f x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  simp only [← integral_indicator (hA _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun η => hf.aestronglyMeasurable.indicator (hA η))
    (Eventually.of_forall fun η => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) hf.norm ?_
  filter_upwards [h] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun η h1 => (indicator_of_mem h1 _).symm)

theorem small_eventually {p r : ℝ} (hr : 0 < r) : ∀ᶠ η in 𝓝[>] (0:ℝ), p*η < r := by
  have h : Tendsto (fun η : ℝ => p*η) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul p).tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (gt_mem_nhds hr)

theorem fourth_integrable {q : ℝ} (hq : 0 < q) :
    Integrable fun x : X => field 1 x^4 - field q x^4 - 4*corner q*field q x^3 := by
  obtain ⟨C,hC⟩ := site_limit hq
  have h1 := field_measurable one_pos
  have h2 := field_measurable hq
  refine (major_integrable.const_mul (15*C^4)).mono'
    (((h1.pow 4).sub (h2.pow 4)).sub ((h2.pow 3).const_mul (4*corner q))) ?_
  filter_upwards [ae_nonzero] with x hx
  exact (hC x hx).fourth (norm_pos_iff.mpr hx) le_rfl

theorem fourth_value {p : ℝ} (hp : 0 < p) :
    Tendsto (fun η => (∫ x in outside (p*η), field 1 x^4) - (∫ x in outside η, field 1 x^4)/p -
      4*((1/p-1)/(4*π))*∫ x in outside η, field 1 x^3) (𝓝[>] 0) (𝓝 (fourthLimit ((1/p)^2))) := by
  have hq : 0 < (1/p)^2 := by positivity
  have h := remove (fourth_integrable hq) (A := fun η => outside (p*η)) (fun η => outside_meas _)
    (by filter_upwards [ae_nonzero] with x hx; exact small_eventually (len_pos hx))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < p*η := mul_pos hp hη
  have i1 := power_integrable_cut one_pos hη' 2
  have i2 := power_integrable_cut hq hη' 2
  have i3 := (power_integrable_cut hq hη' 1).const_mul (4*corner ((1/p)^2))
  have e1 := integral_sub i1 i2
  have e2 := integral_sub (i1.sub i2) i3
  rw [integral_const_mul] at e2
  refine e2.trans ?_
  rw [show (∫ x in outside (p*η), ((fun x => field 1 x^(2+2)) - fun x => field ((1/p)^2) x^(2+2)) x) =
    _ from e1]
  have d1 : ∫ x in outside (p*η), field ((1/p)^2) x^(2+2) = (∫ x in outside η, field 1 x^4)/p :=
    (cut_dilate hp η 4).trans (by field_simp)
  have d2 : ∫ x in outside (p*η), field ((1/p)^2) x^(1+2) = ∫ x in outside η, field 1 x^3 :=
    (cut_dilate hp η 3).trans (by field_simp)
  rw [d1,d2,corner_eq (one_div_pos.mpr hp)]

end Ordered.Profile.Built.Flat
end
