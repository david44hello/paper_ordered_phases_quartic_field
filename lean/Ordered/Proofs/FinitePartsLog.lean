-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory Filter Topology Set

/-- Frullani integrand `(exp(-3 a s) - exp(-3 s)) / s` from the proof of `fp:main`. -/
def frullaniIntegrand (a s : ℝ) : ℝ :=
  (Real.exp (-3 * a * s) - Real.exp (-3 * s)) / s

theorem abs_frullaniIntegrand_le_on_Ioc {a s : ℝ} (ha : 0 < a) (hs : s ∈ Ioc (0 : ℝ) 1) :
    |frullaniIntegrand a s| ≤ 3 * |1 - a| + (9 * a ^ 2 + 9) / 2 := by
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hb1 := exp_neg_sub_one_add_bounds (by positivity : 0 ≤ 3 * a * s)
  have hb2 := exp_neg_sub_one_add_bounds (by positivity : 0 ≤ 3 * s)
  have hrew :
      Real.exp (-3 * a * s) - Real.exp (-3 * s) =
        3 * (1 - a) * s +
          ((Real.exp (-(3 * a * s)) - 1 + 3 * a * s) - (Real.exp (-(3 * s)) - 1 + 3 * s)) := by
    have h1 : -3 * a * s = -(3 * a * s) := by ring
    have h2 : -3 * s = -(3 * s) := by ring
    rw [h1, h2]
    ring
  have hnum :
      |Real.exp (-3 * a * s) - Real.exp (-3 * s)| ≤
        (3 * |1 - a| + (9 * a ^ 2 + 9) / 2) * s := by
    rw [hrew]
    have ha1 : |Real.exp (-(3 * a * s)) - 1 + 3 * a * s| ≤ (3 * a * s) ^ 2 / 2 := by
      rw [abs_of_nonneg hb1.1]; exact hb1.2
    have ha2 : |Real.exp (-(3 * s)) - 1 + 3 * s| ≤ (3 * s) ^ 2 / 2 := by
      rw [abs_of_nonneg hb2.1]; exact hb2.2
    have hdiff :
        |(Real.exp (-(3 * a * s)) - 1 + 3 * a * s) - (Real.exp (-(3 * s)) - 1 + 3 * s)| ≤
          ((9 * a ^ 2 + 9) / 2) * s ^ 2 := by
      calc
        |(Real.exp (-(3 * a * s)) - 1 + 3 * a * s) - (Real.exp (-(3 * s)) - 1 + 3 * s)|
          ≤ (3 * a * s) ^ 2 / 2 + (3 * s) ^ 2 / 2 := (abs_sub _ _).trans (add_le_add ha1 ha2)
        _ = ((9 * a ^ 2 + 9) / 2) * s ^ 2 := by ring
    have hlin : |3 * (1 - a) * s| = 3 * |1 - a| * s := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hs0]
    have hss : s ^ 2 ≤ s := by nlinarith
    calc
      |3 * (1 - a) * s +
          ((Real.exp (-(3 * a * s)) - 1 + 3 * a * s) - (Real.exp (-(3 * s)) - 1 + 3 * s))|
        ≤ 3 * |1 - a| * s + ((9 * a ^ 2 + 9) / 2) * s ^ 2 := by
          rw [← hlin]
          exact (abs_add_le _ _).trans (add_le_add_right hdiff _)
      _ ≤ 3 * |1 - a| * s + ((9 * a ^ 2 + 9) / 2) * s := by
          gcongr
      _ = (3 * |1 - a| + (9 * a ^ 2 + 9) / 2) * s := by ring
  unfold frullaniIntegrand
  rw [abs_div, abs_of_pos hs0]
  exact (div_le_iff₀ hs0).mpr hnum

theorem integrableOn_frullaniIntegrand {a : ℝ} (ha : 0 < a) :
    IntegrableOn (frullaniIntegrand a) (Ioi (0 : ℝ)) := by
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  apply IntegrableOn.union
  · refine Integrable.mono'
      (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1)
        (C := 3 * |1 - a| + (9 * a ^ 2 + 9) / 2) (hs := by simp) (hC := by simp)) ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (by
        unfold frullaniIntegrand
        refine ContinuousOn.div (by fun_prop) continuousOn_id (fun s hs => hs.1.ne'))
        measurableSet_Ioc)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact abs_frullaniIntegrand_le_on_Ioc ha hs
  · have hi1 : IntegrableOn (fun s : ℝ => Real.exp ((-3 * a) * s)) (Ioi (1 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) 1
    have hi2 : IntegrableOn (fun s : ℝ => Real.exp ((-3 : ℝ) * s)) (Ioi (1 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 1
    refine Integrable.mono' (hi1.add hi2) ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (by
        unfold frullaniIntegrand
        refine ContinuousOn.div (by fun_prop) continuousOn_id
          (fun s (hs : 1 < s) => by linarith))
        measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      unfold frullaniIntegrand
      have hs0 : 0 < s := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
      have hnum :
          |Real.exp (-3 * a * s) - Real.exp (-3 * s)| ≤
            Real.exp ((-3 * a) * s) + Real.exp ((-3 : ℝ) * s) := by
        calc
          |Real.exp (-3 * a * s) - Real.exp (-3 * s)|
            ≤ |Real.exp (-3 * a * s)| + |Real.exp (-3 * s)| := abs_sub _ _
          _ = Real.exp ((-3 * a) * s) + Real.exp ((-3 : ℝ) * s) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      dsimp only [Pi.add_apply]
      have hpos : 0 ≤ Real.exp ((-3 * a) * s) + Real.exp ((-3 : ℝ) * s) := by positivity
      nlinarith

/-- Exact Frullani log integral `∫_{0}^∞ (e^{-3 a s} - e^{-3 s}) / s ds = -log a` for `a > 0`,
proved by differentiating under the integral sign in `a` and integrating from `1` to `a`. -/
theorem integral_frullani_three {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), frullaniIntegrand a s) = -Real.log a := by
  let Φ : ℝ → ℝ := fun t => (∫ s in Ioi (0 : ℝ), frullaniIntegrand t s) + Real.log t
  have hderiv : ∀ a₀ ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 a₀ := by
    intro a₀ (ha₀ : 0 < a₀)
    set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hball : Metric.ball a₀ (a₀ / 2) ∈ 𝓝 a₀ := Metric.ball_mem_nhds a₀ (half_pos ha₀)
    have hmeas : ∀ᶠ t in 𝓝 a₀, AEStronglyMeasurable (frullaniIntegrand t) μ := by
      filter_upwards [hball] with t ht
      have ht_pos : 0 < t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        linarith
      exact (integrableOn_frullaniIntegrand ht_pos).aestronglyMeasurable
    have hint₀ : Integrable (frullaniIntegrand a₀) μ := integrableOn_frullaniIntegrand ha₀
    let F' : ℝ → ℝ → ℝ := fun t s => -3 * Real.exp ((-3 * t) * s)
    let bound : ℝ → ℝ := fun s => 3 * Real.exp ((-(3 * a₀ / 2)) * s)
    have hF'meas : AEStronglyMeasurable (F' a₀) μ := by
      dsimp [F']; fun_prop
    have hbound_int : Integrable bound μ :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 3
    have hbound_le : ∀ᵐ s ∂μ, ∀ t ∈ Metric.ball a₀ (a₀ / 2), ‖F' t s‖ ≤ bound s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht_low : a₀ / 2 < t := by linarith
      dsimp [F', bound]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h3 : |(-3 : ℝ)| = 3 := by norm_num
      rw [h3]
      gcongr
      nlinarith
    have hdiff : ∀ᵐ s ∂μ, ∀ t ∈ Metric.ball a₀ (a₀ / 2),
        HasDerivAt (fun u => frullaniIntegrand u s) (F' t s) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) t _
      unfold frullaniIntegrand
      dsimp [F']
      have hlin : HasDerivAt (fun u : ℝ => -3 * u * s) (-3 * s) t := by
        convert ((hasDerivAt_id' t).const_mul (-3)).mul_const s using 1
        ring
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-3 * u * s))
          (Real.exp (-3 * t * s) * (-3 * s)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-3 * t * s)).comp t hlin
      have hsub : HasDerivAt (fun u : ℝ => Real.exp (-3 * u * s) - Real.exp (-3 * s))
          (Real.exp (-3 * t * s) * (-3 * s)) t :=
        hexp.sub_const (Real.exp (-3 * s))
      convert hsub.div_const s using 1
      field_simp [hs.ne']
    have hparam :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas hint₀ hF'meas
        hbound_le hbound_int hdiff).2
    have heval : (∫ s, F' a₀ s ∂μ) = -a₀⁻¹ := by
      dsimp [F', μ]
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -3 * a₀ < 0) 0]
      simp
      ring
    rw [heval] at hparam
    convert hparam.add (Real.hasDerivAt_log ha₀.ne') using 1
    ring
  have hmono1 : MonotoneOn Φ (Ioi (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
  have hmono2 : MonotoneOn (fun t => -Φ t) (Ioi (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hderiv t ht).neg.continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hderiv t (interior_subset ht)).neg.differentiableAt.differentiableWithinAt
    · intro t ht
      have hneg : HasDerivAt (fun s => -Φ s) (-0) t := (hderiv t (interior_subset ht)).neg
      rw [hneg.deriv]
      norm_num
  have hΦ1 : Φ 1 = 0 := by
    simp [Φ, frullaniIntegrand]
  have h1mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
  have hamem : a ∈ Ioi (0 : ℝ) := ha
  have hΦa : Φ a = 0 := by
    rcases le_total 1 a with h1a | ha1
    · have hle1 := hmono1 h1mem hamem h1a
      have hle2 := hmono2 h1mem hamem h1a
      dsimp at hle2
      linarith
    · have hle1 := hmono1 hamem h1mem ha1
      have hle2 := hmono2 hamem h1mem ha1
      dsimp at hle2
      linarith
  dsimp [Φ] at hΦa
  linarith

/-- Volume of the unit ball in `ℝ^3` (`EuclideanSpace ℝ (Fin 3)`) is `4 π / 3`. -/
theorem measureReal_unitBall_E3 :
    (volume : Measure E3).real (Metric.ball (0 : E3) 1) = 4 * Real.pi / 3 := by
  have hvol := EuclideanSpace.volume_ball (Fin 3) (0 : E3) 1
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4) * Real.sqrt Real.pi := by
    have h1 : ((3 : ℝ) / 2 + 1) = ((1 : ℝ) / 2 + 1) + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpos : 0 ≤ Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1) := by
    rw [hgamma]
    positivity
  rw [Measure.real, hvol]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  rw [ENNReal.toReal_ofReal hpos, hgamma]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = (Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi) / ((3 / 4) * Real.sqrt Real.pi) := by ring
    _ = 4 * Real.pi / 3 := by
      rw [hsq]
      field_simp [hsqrt_ne]

/-- Radial integration in `ℝ^3`: `∫ w, f ‖w‖ = 4 π ∫_{0}^∞ r^2 f(r) dr`. -/
theorem integral_radial_E3 (f : ℝ → ℝ) :
    (∫ w : E3, f ‖w‖) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) f
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [h, hdim, measureReal_unitBall_E3]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

theorem integrable_radial_E3_iff (f : ℝ → ℝ) :
    Integrable (fun w : E3 => f ‖w‖) ↔ IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioi (0 : ℝ)) := by
  have h := MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E3) (f := f)
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  simpa [hdim, smul_eq_mul] using h

/-- Exact 3D Euclidean Yukawa cubic difference integral `-(log a) / (16 π^2)` for `a > 0`. -/
theorem integrable_euclidean_yukawa_cube_diff {a : ℝ} (ha : 0 < a) (x : E3) :
    Integrable (fun z : E3 =>
      (Real.exp (-3 * a * ‖z - x‖) - Real.exp (-3 * ‖z - x‖)) / (4 * Real.pi * ‖z - x‖) ^ 3) := by
  suffices h0 : Integrable (fun w : E3 =>
      (Real.exp (-3 * a * ‖w‖) - Real.exp (-3 * ‖w‖)) / (4 * Real.pi * ‖w‖) ^ 3) by
    exact h0.comp_sub_right x
  rw [integrable_radial_E3_iff
    (fun r : ℝ => (Real.exp (-3 * a * r) - Real.exp (-3 * r)) / (4 * Real.pi * r) ^ 3)]
  refine IntegrableOn.congr_fun
    ((integrableOn_frullaniIntegrand ha).const_mul (1 / (64 * Real.pi ^ 3)))
    (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  unfold frullaniIntegrand
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hr.ne', hpi]
  ring

theorem integral_euclidean_yukawa_cube_diff {a : ℝ} (ha : 0 < a) (x : E3) :
    (∫ z : E3,
      (Real.exp (-3 * a * ‖z - x‖) - Real.exp (-3 * ‖z - x‖)) / (4 * Real.pi * ‖z - x‖) ^ 3) =
      -Real.log a / (16 * Real.pi ^ 2) := by
  rw [integral_sub_right_eq_self (fun w : E3 =>
    (Real.exp (-3 * a * ‖w‖) - Real.exp (-3 * ‖w‖)) / (4 * Real.pi * ‖w‖) ^ 3) x]
  rw [integral_radial_E3 (fun r : ℝ =>
    (Real.exp (-3 * a * r) - Real.exp (-3 * r)) / (4 * Real.pi * r) ^ 3)]
  have hcongr :
      (∫ r in Ioi (0 : ℝ),
        r ^ 2 * ((Real.exp (-3 * a * r) - Real.exp (-3 * r)) / (4 * Real.pi * r) ^ 3)) =
      (1 / (64 * Real.pi ^ 3)) * ∫ r in Ioi (0 : ℝ), frullaniIntegrand a r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r (hr : 0 < r) => ?_)
    unfold frullaniIntegrand
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hr.ne', hpi]
    ring
  rw [hcongr, integral_frullani_three ha]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

theorem one_sub_inv_sqrt_one_add_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1 - (Real.sqrt (1 + s))⁻¹ ∧ 1 - (Real.sqrt (1 + s))⁻¹ ≤ s / 2 := by
  have h1 : 1 ≤ Real.sqrt (1 + s) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt (1 + s) := lt_of_lt_of_le zero_lt_one h1
  refine ⟨?_, ?_⟩
  · have hinv : (Real.sqrt (1 + s))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · suffices h : 1 - s / 2 ≤ (Real.sqrt (1 + s))⁻¹ by linarith
    rw [← one_div, le_div_iff₀ hpos]
    rcases le_total s 2 with hs2 | hs2
    · have hnn : 0 ≤ 1 - s / 2 := by linarith
      have hsq : ((1 - s / 2) * Real.sqrt (1 + s)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + s)]
        have hident : (1 - s / 2) ^ 2 * (1 + s) = 1 - s ^ 2 * (3 - s) / 4 := by ring
        rw [hident]
        have h3s : 0 ≤ s ^ 2 * (3 - s) / 4 := by
          have : 0 ≤ 3 - s := by linarith
          positivity
        linarith
      nlinarith [mul_nonneg hnn hpos.le, hsq]
    · have hneg : 1 - s / 2 ≤ 0 := by linarith
      have hmul : (1 - s / 2) * Real.sqrt (1 + s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
      linarith

/-- Telescoping step `(b - a) / b^{3/2} ≤ 2 (a^{-1/2} - b^{-1/2})` for `0 < a ≤ b`. -/
theorem sub_div_rpow_three_halves_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ^ ((3 : ℝ) / 2) ≤ 2 * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hrpow : b ^ ((3 : ℝ) / 2) = b * Real.sqrt b := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hb, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hba : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [hba]
  have h1 : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) ≤
      (Real.sqrt b - Real.sqrt a) * (2 * Real.sqrt b) := by
    nlinarith [hsab]
  have h2 : Real.sqrt a * b ≤ b * Real.sqrt b := by
    nlinarith [hsab, hb.le]
  calc
    (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) / (b * Real.sqrt b)
      ≤ (Real.sqrt b - Real.sqrt a) * (2 * Real.sqrt b) / (b * Real.sqrt b) := by
        exact div_le_div_of_nonneg_right h1 (by positivity)
    _ = 2 * (Real.sqrt b - Real.sqrt a) / b := by
        field_simp [hb.ne', hsb.ne']
    _ ≤ 2 * (Real.sqrt b - Real.sqrt a) / (Real.sqrt a * Real.sqrt b) := by
        apply div_le_div_of_nonneg_left (by nlinarith [hsab]) (by positivity)
        nlinarith [Real.sq_sqrt hb.le, hsab, hsa.le]
    _ = 2 * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
        field_simp [hsa.ne', hsb.ne']

theorem resolvent_row_spectral_partial_sum_le {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    (1 / (16 * Real.pi * R ^ 2)) *
        ∑ j ∈ Finset.range N,
          (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2) ≤
      1 / (4 * Real.pi) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  let u : ℕ → ℝ := fun j => 1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2
  have hu_pos : ∀ j : ℕ, 0 < u j := fun j => by
    dsimp [u]; positivity
  have hu_mono : ∀ j : ℕ, u j ≤ u (j + 1) := fun j => by
    dsimp [u]
    push_cast
    gcongr <;> linarith
  have hu_diff : ∀ j : ℕ, u (j + 1) - u j = 2 * ((j : ℝ) + 1) / R ^ 2 := fun j => by
    dsimp [u]
    push_cast
    field_simp [hRpos.ne']
    ring
  have hterm : ∀ k : ℕ,
      (2 * ((k + 1 : ℕ) : ℝ) + 1) / (u (k + 1)) ^ ((3 : ℝ) / 2) ≤
        3 * R ^ 2 * (1 / Real.sqrt (u k) - 1 / Real.sqrt (u (k + 1))) := by
    intro k
    have hnum : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 3 * ((k : ℝ) + 1) := by
      push_cast; linarith
    have hden_pos : 0 < (u (k + 1)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (hu_pos (k + 1)) _
    have h3 : 3 * ((k : ℝ) + 1) = (3 * R ^ 2 / 2) * (u (k + 1) - u k) := by
      rw [hu_diff k]
      field_simp [hRpos.ne']
    calc
      (2 * ((k + 1 : ℕ) : ℝ) + 1) / (u (k + 1)) ^ ((3 : ℝ) / 2)
        ≤ (3 * ((k : ℝ) + 1)) / (u (k + 1)) ^ ((3 : ℝ) / 2) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (3 * R ^ 2 / 2) * ((u (k + 1) - u k) / (u (k + 1)) ^ ((3 : ℝ) / 2)) := by
          rw [h3, mul_div_assoc]
      _ ≤ (3 * R ^ 2 / 2) * (2 * (1 / Real.sqrt (u k) - 1 / Real.sqrt (u (k + 1)))) := by
          exact mul_le_mul_of_nonneg_left
            (sub_div_rpow_three_halves_le (hu_pos k) (hu_mono k)) (by positivity)
      _ = 3 * R ^ 2 * (1 / Real.sqrt (u k) - 1 / Real.sqrt (u (k + 1))) := by ring
  have hsum_le :
      ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) / (u j) ^ ((3 : ℝ) / 2) ≤ 4 * R ^ 2 := by
    cases N with
    | zero =>
      simp
      positivity
    | succ M =>
      rw [Finset.sum_range_succ']
      have h0 : (2 * ((0 : ℕ) : ℝ) + 1) / (u 0) ^ ((3 : ℝ) / 2) = 1 := by
        simp [u]
      rw [h0]
      have htele :
          ∑ k ∈ Finset.range M,
            (1 / Real.sqrt (u k) - 1 / Real.sqrt (u (k + 1))) =
            1 / Real.sqrt (u 0) - 1 / Real.sqrt (u M) := by
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          ring
      have htail :
          ∑ k ∈ Finset.range M,
            (2 * ((k + 1 : ℕ) : ℝ) + 1) / (u (k + 1)) ^ ((3 : ℝ) / 2) ≤ 3 * R ^ 2 := by
        calc
          ∑ k ∈ Finset.range M,
              (2 * ((k + 1 : ℕ) : ℝ) + 1) / (u (k + 1)) ^ ((3 : ℝ) / 2)
            ≤ ∑ k ∈ Finset.range M,
                3 * R ^ 2 * (1 / Real.sqrt (u k) - 1 / Real.sqrt (u (k + 1))) :=
              Finset.sum_le_sum fun k _ => hterm k
          _ = 3 * R ^ 2 * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u M)) := by
              rw [← Finset.mul_sum, htele]
          _ ≤ 3 * R ^ 2 * 1 := by
              have hu0 : Real.sqrt (u 0) = 1 := by simp [u]
              have huM : 0 ≤ 1 / Real.sqrt (u M) := by positivity
              rw [hu0]
              nlinarith
          _ = 3 * R ^ 2 := mul_one _
      linarith
  calc
    (1 / (16 * Real.pi * R ^ 2)) *
        ∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) / (u j) ^ ((3 : ℝ) / 2)
      ≤ (1 / (16 * Real.pi * R ^ 2)) * (4 * R ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (4 * Real.pi) := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hRpos.ne', hpi]
        ring

theorem summable_resolvent_row_spectral {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun j : ℕ =>
      (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine summable_of_sum_range_le (c := 4 * R ^ 2) (fun j => by positivity) (fun N => ?_)
  have h := resolvent_row_spectral_partial_sum_le hR N
  have hfac : 0 < 16 * Real.pi * R ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hfac.le
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hleft :
      (16 * Real.pi * R ^ 2) * ((1 / (16 * Real.pi * R ^ 2)) *
        ∑ j ∈ Finset.range N,
          (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2)) =
        ∑ j ∈ Finset.range N,
          (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2) := by
    field_simp [hRpos.ne', hpi]
  have hright : (16 * Real.pi * R ^ 2) * (1 / (4 * Real.pi)) = 4 * R ^ 2 := by
    field_simp [hpi]
    ring
  linarith

theorem resolvent_row_spectral_tsum_le {R : ℝ} (hR : 1 ≤ R) :
    (1 / (16 * Real.pi * R ^ 2)) *
        ∑' j : ℕ,
          (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2) ≤
      1 / (4 * Real.pi) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsum :
      (∑' j : ℕ,
        (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2)) ≤
        4 * R ^ 2 := by
    refine (summable_resolvent_row_spectral hR).tsum_le_of_sum_range_le fun N => ?_
    have h := resolvent_row_spectral_partial_sum_le hR N
    have hfac : 0 < 16 * Real.pi * R ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h hfac.le
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hleft :
        (16 * Real.pi * R ^ 2) * ((1 / (16 * Real.pi * R ^ 2)) *
          ∑ j ∈ Finset.range N,
            (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2)) =
          ∑ j ∈ Finset.range N,
            (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2) := by
      field_simp [hRpos.ne', hpi]
    have hright : (16 * Real.pi * R ^ 2) * (1 / (4 * Real.pi)) = 4 * R ^ 2 := by
      field_simp [hpi]
      ring
    linarith
  calc
    (1 / (16 * Real.pi * R ^ 2)) *
        ∑' j : ℕ,
          (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2)
      ≤ (1 / (16 * Real.pi * R ^ 2)) * (4 * R ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / (4 * Real.pi) := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hRpos.ne', hpi]
        ring

end Ordered.FiniteParts
