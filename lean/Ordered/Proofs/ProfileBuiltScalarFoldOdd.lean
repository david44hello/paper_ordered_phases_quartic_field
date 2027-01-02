-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldChord
public import Ordered.Proofs.Singular.FourthRowContinuum

/-! The fourth power of the Yukawa kernel between a Euclidean ball and a chord ball. In polar coordinates the first order of the difference is odd in the direction, so the integral is small. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Curvature

/-- Polar coordinates in three dimensions. -/
theorem scalarFold_polar {g : E → ℝ} (hg : Integrable g) :
    ∫ w, g w = ∫ ω : sphere (0:E) 1, (∫ t in Ioi (0:ℝ), t^2*g (t • (ω:E))) ∂(volume : Measure E).toSphere := by
  have hd : Module.finrank ℝ E - 1 = 2 := by simp [E]
  have hmp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  let h : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun q => g (q.2.1 • (q.1:E))
  have hcomp (x : ({(0:E)}ᶜ : Set E)) : h (homeomorphUnitSphereProd E x) = g x.1 := by
    have := congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x)
    simp only [h]
    congr 1
  have h1 : (∫ w, g w) = ∫ q, h q ∂(volume : Measure E).toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    rw [← hmp.integral_comp hemb h]
    simp only [hcomp]
    rw [integral_subtype_comap (measurableSet_singleton (0:E)).compl g,restrict_compl_singleton]
  have hi : Integrable h ((volume : Measure E).toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have h2 : h ∘ homeomorphUnitSphereProd E = g ∘ Subtype.val := funext hcomp
    rw [h2,← integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:E)).compl]
    exact hg.integrableOn
  rw [h1,integral_prod _ hi]
  congr 1
  funext ω
  rw [hd]
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtypeVal.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi fun t : ℝ => Real.toNNReal (t^2) • g (t • (ω:E))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg t),smul_eq_mul]

/-- The rescaled chord distance on a ray. -/
def scalarFold_ray (x w : E) : ℝ := ‖w‖/√(‖x + w‖/‖x‖)

theorem scalarFold_ray_mono {x : E} (hx : 1 ≤ ‖x‖) {ω : E} (hω : ‖ω‖ = 1) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1/2) : scalarFold_ray x (s • ω) < scalarFold_ray x (t • ω) := by
  have hn {q : ℝ} (hq : 0 < q) : ‖q • ω‖ = q := by rw [norm_smul,hω,mul_one,Real.norm_of_nonneg hq.le]
  have ht0 := hs.trans hst
  let N := ‖x + s • ω‖
  let M := ‖x + t • ω‖
  have hN : 1/2 ≤ N := by
    have := norm_sub_norm_le x (-(s • ω))
    rw [sub_neg_eq_add,norm_neg,hn hs] at this
    change ‖x‖ - s ≤ N at this
    linarith
  have hM : 1/2 ≤ M := by
    have := norm_sub_norm_le x (-(t • ω))
    rw [sub_neg_eq_add,norm_neg,hn ht0] at this
    change ‖x‖ - t ≤ M at this
    linarith
  have hMN : M ≤ N + (t - s) := by
    have h1 : x + t • ω = (x + s • ω) + (t - s) • ω := by rw [sub_smul]; abel
    have := norm_add_le (x + s • ω) ((t - s) • ω)
    rw [← h1,hn (sub_pos.mpr hst)] at this
    exact this
  have hx0 : 0 < ‖x‖ := by linarith
  unfold scalarFold_ray
  rw [hn hs,hn ht0,div_lt_div_iff₀ (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr (by positivity))]
  have h1 : (s*√(M/‖x‖))^2 < (t*√(N/‖x‖))^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),mul_div_assoc',mul_div_assoc',
      div_lt_div_iff_of_pos_right hx0]
    have h2 : s^2*M ≤ s^2*(N + (t-s)) := mul_le_mul_of_nonneg_left hMN (sq_nonneg s)
    have h3 : s^2*(t-s) < (t^2-s^2)*N := by
      have h4 : s^2 < (t+s)*N := by nlinarith
      have h5 := mul_lt_mul_of_pos_right h4 (sub_pos.mpr hst)
      nlinarith
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1

/-- The integrand of the difference of the two exclusions. -/
def scalarFold_gap (x : E) (r u : ℝ) (w : E) : ℝ :=
  if ‖w‖ < r then ((if u < scalarFold_ray x w then 1 else 0) - (if u < ‖w‖ then 1 else 0))*yukawaG ‖w‖^4 else 0

theorem scalarFold_radial {t : ℝ} (ht : 0 < t) : t^2*yukawaG t^4 = radialFourthIntegrand t := by
  unfold yukawaG radialFourthIntegrand
  have h1 : exp (-4*t) = exp (-t)^4 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h1]
  field_simp

theorem scalarFold_odd {x : E} (hx : 1 ≤ ‖x‖) {r u : ℝ} (hr : r ≤ 1/2) (hu : 0 < u) (hu' : 2*u < r)
    (hlo : ∀ w : E, ‖w‖ < 1 → u < scalarFold_ray x w → u*(1-u) < ‖w‖)
    (hhi : ∀ w : E, ‖w‖ < 1 → u*(1+u) < ‖w‖ → u < scalarFold_ray x w)
    (hg : Integrable (scalarFold_gap x r u)) :
    |∫ w, scalarFold_gap x r u w| ≤ 1328*π*(4*π)⁻¹^4*u := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hu4 : u < 1/4 := by linarith
  have hn (ω : sphere (0:E) 1) {q : ℝ} (hq : 0 ≤ q) : ‖q • (ω:E)‖ = q := by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp ω.2,mul_one,Real.norm_of_nonneg hq]
  have hω (ω : sphere (0:E) 1) : ‖(ω:E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hpos (ω : sphere (0:E) 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) : 0 < ‖x + q • (ω:E)‖ := by
    have := norm_sub_norm_le x (-(q • (ω:E)))
    rw [sub_neg_eq_add,norm_neg,hn ω hq] at this
    linarith
  have hroot (ω : sphere (0:E) 1) : ∃ q ∈ Icc (u*(1-u)) (2*u), scalarFold_ray x (q • (ω:E)) = u := by
    have hc : ContinuousOn (fun q : ℝ => scalarFold_ray x (q • (ω:E))) (Icc (u*(1-u)) (2*u)) := by
      unfold scalarFold_ray
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
      have h0 : 0 ≤ q := (mul_nonneg hu.le (by linarith)).trans hq.1
      exact (sqrt_pos.mpr (div_pos (hpos ω h0 (by linarith [hq.2])) hx0)).ne'
    have hle : u*(1-u) ≤ 2*u := by nlinarith
    have h1 : 0 ≤ u*(1-u) := mul_nonneg hu.le (by linarith)
    have ha : scalarFold_ray x ((u*(1-u)) • (ω:E)) ≤ u := by
      by_contra! h
      have := hlo _ (by rw [hn ω h1]; nlinarith) h
      rw [hn ω h1] at this
      exact lt_irrefl _ this
    have hb : u ≤ scalarFold_ray x ((2*u) • (ω:E)) :=
      (hhi _ (by rw [hn ω (by positivity)]; linarith) (by rw [hn ω (by positivity)]; nlinarith)).le
    exact intermediate_value_Icc hle hc ⟨ha,hb⟩
  choose s hs hsu using hroot
  have hs0 (ω) : 0 < s ω := (mul_pos hu (by linarith : 0 < 1-u)).trans_le (hs ω).1
  have hsr (ω) : s ω < r := (hs ω).2.trans_lt hu'
  have hiff (ω : sphere (0:E) 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) : u < scalarFold_ray x (t • (ω:E)) ↔ s ω < t := by
    constructor
    · intro h
      by_contra! hn'
      rcases hn'.eq_or_lt with h1 | h1
      · rw [h1,hsu] at h; exact lt_irrefl _ h
      · have := scalarFold_ray_mono hx (hω ω) ht h1 (by linarith [hsr ω])
        rw [hsu] at this; linarith
    · intro h
      have := scalarFold_ray_mono hx (hω ω) (hs0 ω) h ht'
      rwa [hsu] at this
  have hsm : Measurable s := by
    refine measurable_of_Iio fun q => ?_
    by_cases hq : q ≤ 0
    · have : s ⁻¹' Iio q = ∅ := by
        ext ω; simp only [mem_preimage,mem_Iio,mem_empty_iff_false,iff_false,not_lt]
        exact hq.trans (hs0 ω).le
      rw [this]; exact MeasurableSet.empty
    by_cases hq' : q ≤ 1/2
    · have : s ⁻¹' Iio q = {ω : sphere (0:E) 1 | u < scalarFold_ray x (q • (ω:E))} := by
        ext ω; exact (hiff ω (not_le.mp hq) hq').symm
      rw [this]
      refine measurableSet_lt measurable_const ?_
      unfold scalarFold_ray
      fun_prop
    · have : s ⁻¹' Iio q = univ := by
        ext ω; simp only [mem_preimage,mem_Iio,mem_univ,iff_true]
        linarith [hsr ω,not_le.mp hq']
      rw [this]; exact MeasurableSet.univ
  have hinner (ω : sphere (0:E) 1) : (∫ t in Ioi (0:ℝ), t^2*scalarFold_gap x r u (t • (ω:E))) =
      -∫ t in u..(s ω), radialFourthIntegrand t := by
    let φ := radialFourthIntegrand
    have hφc {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : IntervalIntegrable φ volume b c := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have h0 : 0 < t := (lt_min hb hc).trans_le ht.1
      unfold φ radialFourthIntegrand
      have c1 : ContinuousAt (fun t : ℝ => (4*π)⁻¹^4*exp (-4*t)) t := by fun_prop
      have c2 : ContinuousAt (fun t : ℝ => t^2) t := by fun_prop
      exact (c1.div c2 (pow_pos h0 2).ne').continuousWithinAt
    have hset (b : ℝ) (hb : 0 < b) (hbr : b < r) : IntegrableOn φ (Ioo b r) ∧
        ∫ t in Ioo b r, φ t = ∫ t in b..r, φ t := by
      have h1 := hφc hb (hb.trans hbr)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hbr.le] at h1
      exact ⟨h1,by rw [intervalIntegral.integral_of_le hbr.le,integral_Ioc_eq_integral_Ioo]⟩
    obtain ⟨i1,e1⟩ := hset (s ω) (hs0 ω) (hsr ω)
    obtain ⟨i2,e2⟩ := hset u hu (by linarith)
    have hpt : ∀ t ∈ Ioi (0:ℝ), t^2*scalarFold_gap x r u (t • (ω:E)) =
        (Ioo (s ω) r).indicator φ t - (Ioo u r).indicator φ t := by
      intro t ht
      have ht0 : 0 < t := ht
      unfold scalarFold_gap
      rw [hn ω ht0.le]
      by_cases htr : t < r
      · have h1 := hiff ω ht0 (by linarith)
        rw [ite_eq_left htr]
        have h2 : t^2*yukawaG t^4 = φ t := scalarFold_radial ht0
        by_cases c1 : s ω < t <;> by_cases c2 : u < t <;>
          simp [indicator,h1,c1,c2,htr,h2]
      · simp [indicator,htr]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hsub (b : ℝ) (hb : 0 < b) : Ioo b r ⊆ Ioi 0 := fun t ht => hb.trans ht.1
    have j1 : IntegrableOn ((Ioo (s ω) r).indicator φ) (Ioi 0) := (i1.integrable_indicator measurableSet_Ioo).integrableOn
    have j2 : IntegrableOn ((Ioo u r).indicator φ) (Ioi 0) := (i2.integrable_indicator measurableSet_Ioo).integrableOn
    rw [integral_sub j1 j2,setIntegral_indicator measurableSet_Ioo,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (hsub _ (hs0 ω)),inter_eq_right.mpr (hsub _ hu),e1,e2,
      ← intervalIntegral.integral_add_adjacent_intervals (hφc hu (hs0 ω)) (hφc (hs0 ω) ((hs0 ω).trans (hsr ω)))]
    ring
  rw [scalarFold_polar hg]
  simp only [hinner]
  rw [integral_neg,abs_neg]
  have hmain := Singular.fourth_row_exclusion_discrepancy_toSphere_bound_R3 x (R := ‖x‖) (η := u) hx hu (by linarith)
    (by linarith) rfl s hsm (fun ω => (hs0 ω).le) fun ω => by
      have h1 := hsu ω
      unfold scalarFold_ray at h1
      rwa [hn ω (hs0 ω).le] at h1
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hu.le)
  exact div_le_self (by positivity) (one_le_pow₀ hx)

end Ordered.Profile.Built
end
