-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature
public import Ordered.Proofs.Singular.ShellIntegrals

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section

noncomputable section

namespace Ordered.Singular

/-!
# Section 19 Continuum Fourth-Row Kernel Estimates, Spectral Row Bounds, and Exclusion Geometry

This module proves the continuum operator, spectral, and 3D singular-integral theorems for the
Section 19 fourth-row comparison (the paper):
1. **Continuum `L^2` Cauchy–Schwarz and `L^2 ∩ L^∞ → L^s` (`2 ≤ s`) row interpolation** on any
   measure space `(α, μ)`, discharging `‖F‖_s ≤ c_s` from `‖U‖_s ≤ c_s`, `‖F‖_2 + ‖U‖_2 ≤ 2 c_2`,
   and `‖F - U‖_∞ ≤ c_0 R^{-2}` on noncompact spaces (`ℝ × S_R^2`).
2. **1D Continuum `L^2(ℝ)` Green Kernel & Spectral Resolvent Increment `(19.1)`**:
   * Exact `L^2(ℝ)` norm `∫_{ℝ} (e^{-ω |t|} / (2ω))^2 dt = 1 / (4 ω^3)`.
   * Time-shift `L^2(ℝ)` increment `∫_{ℝ} (K_ω(t - τ) - K_ω(t))^2 dt ≤ ω^{-3} min(1, ω^2 τ^2)`.
   * Full spherical-harmonic + time spectral `L^2` row-difference series bound `≤ C D` for `R ≥ 1`
     and resulting continuum increment `|U - F - B_R(1)| ≤ C' R^{-2} √D`.
3. **Continuum Fourth-Row Singular Integral Bounds**:
   * Uniform-in-`η` integral bound `|∫_{D > η} (U^4 - F^4 - 4 B_R(1) F^3) dμ| ≤ C_{UF4} R^{-2}`
     using local `√D U^3` integrability on `{D ≤ 1}` and `L^2` control on `{D > 1}`.
   * Uniform-in-`η` `(q, ρ)` cylinder-to-Euclidean 3D comparison on `ℝ³`:
     `|∫_{‖z‖ > η} G(‖z‖)^4 dz - ∫_{‖z‖ > η} w_R(z) G(‖z‖)^4 dz| ≤ (1 / (1024 π^3)) R^{-2}`,
     plus cylinder dominance `∫_{0 < ‖z‖ ≤ 1} w_R(z) √‖z‖ G(‖z‖)^3 dz ≤ 1 / (8 π^2)`.
4. **Scaled-Chart Exclusion Radius Expansion and `S^2` Antipodal Cancellation**:
   * Exact polynomial proof of `s_η(ω) = η + (⟨x, ω⟩ / (2 R^2)) η^2 + O(η^3 / R^2)` from
     `s / √(‖x + s • ω‖ / R) = η`.
   * Full unit-sphere `volume.toSphere` integral bound `O_R(η)` for the radial fourth-row exclusion
     discrepancy between `s > η` and `s > s_η(ω)`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

/-- Coordinate projection measurability on `R3 = EuclideanSpace ℝ (Fin 3)`. -/
theorem measurable_coord_R3 (i : Fin 3) : Measurable (fun z : R3 => z i) :=
  (EuclideanSpace.proj i : StrongDual ℝ R3).measurable

/-! ## 1. Continuum `L^2` Cauchy–Schwarz and `L^2 ∩ L^∞ → L^s` Row Interpolation -/

/-- Continuum `L^2` Cauchy–Schwarz inequality and automatic `L^1` product integrability on any
measure space `(α, μ)`. -/
theorem integrable_and_integral_mul_sq_le_continuum
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ := by
    refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf_meas.mul hg_meas)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    have hsq : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
    have hfa : |f x| ^ 2 = (f x) ^ 2 := sq_abs _
    have hga : |g x| ^ 2 = (g x) ^ 2 := sq_abs _
    linarith
  refine ⟨hfg, ?_⟩
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have h1 : Integrable (fun x => (f x) ^ 2 - 2 * t * (f x * g x)) μ :=
      hf2.sub (hfg.const_mul (2 * t))
    have h2 : Integrable (fun x => t ^ 2 * (g x) ^ 2) μ := hg2.const_mul (t ^ 2)
    have hrew :
        (fun x => (f x - t * g x) ^ 2) =
          fun x => ((f x) ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by
      ext x
      ring
    have hnn : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    rw [hrew, integral_add h1 h2, integral_sub hf2 (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    dsimp [A, B, C]
    linarith
  have hC_nn : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · rw [← hC0, mul_zero]
    by_cases hB0 : B = 0
    · simp [hB0]
    · exfalso
      have hq := hquad ((A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero] at hq
      have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp [hB0]
      linarith
  · have hq := hquad (B / C)
    have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hC_pos)
    rw [mul_zero] at hmul
    have hC_ne : C ≠ 0 := ne_of_gt hC_pos
    have hsimp : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC_ne]
      ring
    linarith

/-- Elementary inequality `(a + b)^s ≤ 2^s (a^s + b^s)` for `a, b, s ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a + b) ^ s ≤ (2 : ℝ) ^ s * (a ^ s + b ^ s) := by
  have hle : a + b ≤ 2 * max a b := by
    rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc
    (a + b) ^ s ≤ (2 * max a b) ^ s := Real.rpow_le_rpow (add_nonneg ha hb) hle hs
    _ = (2 : ℝ) ^ s * (max a b) ^ s := Real.mul_rpow zero_le_two hmax_nn
    _ ≤ (2 : ℝ) ^ s * (a ^ s + b ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two s)
        rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
          linarith [Real.rpow_nonneg hb s]
        · rw [h]
          linarith [Real.rpow_nonneg ha s]

/-- **Continuum `L^2 ∩ L^∞ → L^s` (`s ≥ 2`) Row-Norm Deduction (the paper)**:
on any (possibly infinite-volume) measure space `(α, μ)`, if `0 ≤ F`, `0 ≤ U`, `|F - U| ≤ M_sup`,
`∫ F^2 ≤ c₂^2`, `∫ U^2 ≤ c₂^2`, and `∫ U^s ≤ U_s` (`s ≥ 2`), then `F^s` is integrable and
`∫ F^s ≤ 2^s (U_s + 4 c₂^2 M_sup^{s - 2})`. -/
theorem Lp_row_bound_from_L2_and_sup
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F U : α → ℝ} {s Msup c2 Us : ℝ}
    (hs2 : 2 ≤ s) (hMsup : 0 ≤ Msup)
    (hF_nn : ∀ x, 0 ≤ F x) (hU_nn : ∀ x, 0 ≤ U x)
    (hF_meas : AEStronglyMeasurable F μ)
    (hsup : ∀ x, |F x - U x| ≤ Msup)
    (hF2_int : Integrable (fun x => (F x) ^ 2) μ)
    (hU2_int : Integrable (fun x => (U x) ^ 2) μ)
    (hUs_int : Integrable (fun x => (U x) ^ s) μ)
    (hF2_le : (∫ x, (F x) ^ 2 ∂μ) ≤ c2 ^ 2)
    (hU2_le : (∫ x, (U x) ^ 2 ∂μ) ≤ c2 ^ 2)
    (hUs_le : (∫ x, (U x) ^ s ∂μ) ≤ Us) :
    Integrable (fun x => (F x) ^ s) μ ∧
      (∫ x, (F x) ^ s ∂μ) ≤ (2 : ℝ) ^ s * (Us + 4 * c2 ^ 2 * Msup ^ (s - 2)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_two hs2
  have hs_nn : 0 ≤ s := le_of_lt hs_pos
  have h2F2_int : Integrable (fun x => 2 * (F x) ^ 2) μ := hF2_int.const_mul 2
  have h2U2_int : Integrable (fun x => 2 * (U x) ^ 2) μ := hU2_int.const_mul 2
  have hsum2_int : Integrable (fun x => 2 * (F x) ^ 2 + 2 * (U x) ^ 2) μ :=
    h2F2_int.add h2U2_int
  have htail_int : Integrable (fun x => Msup ^ (s - 2) * (2 * (F x) ^ 2 + 2 * (U x) ^ 2)) μ :=
    hsum2_int.const_mul (Msup ^ (s - 2))
  let dom : α → ℝ := fun x =>
    (2 : ℝ) ^ s * ((U x) ^ s + Msup ^ (s - 2) * (2 * (F x) ^ 2 + 2 * (U x) ^ 2))
  have hdom_int : Integrable dom μ := (hUs_int.add htail_int).const_mul ((2 : ℝ) ^ s)
  have hFs_meas : AEStronglyMeasurable (fun x => (F x) ^ s) μ := by
    have hcont : Continuous (fun y : ℝ => |y| ^ s) :=
      continuous_abs.rpow_const fun _ => Or.inr hs_nn
    have hm : AEStronglyMeasurable (fun x => |F x| ^ s) μ :=
      hcont.comp_aestronglyMeasurable hF_meas
    refine hm.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [abs_of_nonneg (hF_nn x)]
  have hpt : ∀ x, (F x) ^ s ≤ dom x := by
    intro x
    dsimp [dom]
    have hFle : F x ≤ U x + |F x - U x| := by
      have : F x - U x ≤ |F x - U x| := le_abs_self _
      linarith
    have h1 : (F x) ^ s ≤ (2 : ℝ) ^ s * ((U x) ^ s + |F x - U x| ^ s) :=
      le_trans (Real.rpow_le_rpow (hF_nn x) hFle hs_nn)
        (add_rpow_le_two_rpow_mul_add (hU_nn x) (abs_nonneg _) hs_nn)
    have hdiff_s : |F x - U x| ^ s ≤ Msup ^ (s - 2) * (2 * (F x) ^ 2 + 2 * (U x) ^ 2) := by
      by_cases hd0 : |F x - U x| = 0
      · rw [hd0, Real.zero_rpow (ne_of_gt hs_pos)]
        have : 0 ≤ Msup ^ (s - 2) := Real.rpow_nonneg hMsup _
        positivity
      · have hd_pos : 0 < |F x - U x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
        have hsplit : |F x - U x| ^ s = |F x - U x| ^ (s - 2) * |F x - U x| ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hd_pos]
          congr 1
          norm_num
        have hpow_le : |F x - U x| ^ (s - 2) ≤ Msup ^ (s - 2) :=
          Real.rpow_le_rpow (abs_nonneg _) (hsup x) (by linarith)
        have hsq_le : |F x - U x| ^ (2 : ℕ) ≤ 2 * (F x) ^ 2 + 2 * (U x) ^ 2 := by
          rw [sq_abs]
          nlinarith [sq_nonneg (F x + U x)]
        rw [hsplit]
        exact mul_le_mul hpow_le hsq_le (sq_nonneg _) (Real.rpow_nonneg hMsup _)
    calc
      (F x) ^ s ≤ (2 : ℝ) ^ s * ((U x) ^ s + |F x - U x| ^ s) := h1
      _ ≤ (2 : ℝ) ^ s * ((U x) ^ s + Msup ^ (s - 2) * (2 * (F x) ^ 2 + 2 * (U x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiff_s) (Real.rpow_nonneg zero_le_two s)
  have hFs_int : Integrable (fun x => (F x) ^ s) μ := by
    refine Integrable.mono' hdom_int hFs_meas (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hF_nn x) s)]
    exact hpt x
  refine ⟨hFs_int, ?_⟩
  calc
    (∫ x, (F x) ^ s ∂μ) ≤ ∫ x, dom x ∂μ := integral_mono hFs_int hdom_int hpt
    _ = (2 : ℝ) ^ s *
          ((∫ x, (U x) ^ s ∂μ) +
            Msup ^ (s - 2) * (2 * (∫ x, (F x) ^ 2 ∂μ) + 2 * (∫ x, (U x) ^ 2 ∂μ))) := by
        dsimp [dom]
        rw [integral_const_mul, integral_add hUs_int htail_int, integral_const_mul,
          integral_add h2F2_int h2U2_int, integral_const_mul, integral_const_mul]
    _ ≤ (2 : ℝ) ^ s * (Us + Msup ^ (s - 2) * (2 * c2 ^ 2 + 2 * c2 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hUs_le ?_) (Real.rpow_nonneg zero_le_two s)
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg hMsup _)
        · exact mul_le_mul_of_nonneg_left hF2_le zero_le_two
        · exact mul_le_mul_of_nonneg_left hU2_le zero_le_two
    _ = (2 : ℝ) ^ s * (Us + 4 * c2 ^ 2 * Msup ^ (s - 2)) := by ring

/-! ## 2. 1D Continuum `L^2(ℝ)` Green Kernel & Spectral Resolvent Increment `(19.1)` -/

/-- Exact 1D Green kernel `K_ω(t) = e^{-ω |t|} / (2 ω)` of `ω^2 - ∂_t^2` on `ℝ`
(the paper §11 and §19). -/
def lineGreenKernel (ω t : ℝ) : ℝ :=
  Real.exp (-ω * |t|) / (2 * ω)

/-- Two-sided exponential integral on `ℝ`: for `a < 0`, `t ↦ e^{a |t|}` is integrable on `ℝ` with
exact integral `-2 / a`. -/
theorem integrable_and_integral_exp_mul_abs (a : ℝ) (ha : a < 0) :
    Integrable (fun t : ℝ => Real.exp (a * |t|)) (volume : Measure ℝ) ∧
      (∫ t : ℝ, Real.exp (a * |t|)) = -2 / a := by
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun u => Real.exp (a * u))
  have hg_int : Integrable g (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi ha 0)
  have hg_neg_int : Integrable (fun t : ℝ => g (-t)) (volume : Measure ℝ) := hg_int.comp_neg
  have hg_val : (∫ t : ℝ, g t) = -1 / a := by
    dsimp [g]
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi ha 0]
    simp only [mul_zero, Real.exp_zero]
  have hae :
      (fun t : ℝ => g t + g (-t)) =ᵐ[volume] (fun t : ℝ => Real.exp (a * |t|)) := by
    have h0 : (volume : Measure ℝ) ({0} : Set ℝ) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr h0] with t ht
    have ht_ne : t ≠ 0 := ht
    dsimp [g]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have h1 : t ∉ Ioi (0 : ℝ) := not_lt.mpr (le_of_lt hlt)
      have h2 : -t ∈ Ioi (0 : ℝ) := neg_pos.mpr hlt
      simp [h1, h2, abs_of_neg hlt]
    · exact absurd rfl ht_ne
    · have h1 : t ∈ Ioi (0 : ℝ) := hgt
      have h2 : -t ∉ Ioi (0 : ℝ) := not_lt.mpr (by linarith)
      simp [h1, h2, abs_of_pos hgt]
  refine ⟨(hg_int.add hg_neg_int).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add hg_int hg_neg_int, integral_neg_eq_self, hg_val]
  ring

/-- Exact `L^2(ℝ)` norm squared of `lineGreenKernel ω` (`ω > 0`):
`∫_{ℝ} (e^{-ω |t|} / (2 ω))^2 dt = 1 / (4 ω^3)` (the paper §11). -/
theorem integrable_and_integral_lineGreenKernel_sq {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun t : ℝ => (lineGreenKernel ω t) ^ 2) (volume : Measure ℝ) ∧
      (∫ t : ℝ, (lineGreenKernel ω t) ^ 2) = 1 / (4 * ω ^ 3) := by
  have h2ω : -2 * ω < 0 := by linarith
  have hexp := integrable_and_integral_exp_mul_abs (-2 * ω) h2ω
  have hrew :
      (fun t : ℝ => (lineGreenKernel ω t) ^ 2) =
        fun t : ℝ => (1 / (4 * ω ^ 2)) * Real.exp ((-2 * ω) * |t|) := by
    ext t
    unfold lineGreenKernel
    rw [div_pow, ← Real.exp_natCast_mul]
    have harg : ((2 : ℕ) : ℝ) * (-ω * |t|) = (-2 * ω) * |t| := by push_cast; ring
    rw [harg]
    ring
  rw [hrew]
  refine ⟨hexp.1.const_mul _, ?_⟩
  rw [integral_const_mul, hexp.2]
  have hω0 : ω ≠ 0 := ne_of_gt hω
  field_simp [hω0]

/-- Weighted exponential difference bound `|e^{-u} - e^{-v}| ≤ |u - v| (e^{-u} + e^{-v})`
for `u, v ≥ 0`. -/
theorem abs_exp_neg_sub_le_mul_sum {u v : ℝ} (_hu : 0 ≤ u) (_hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| * (Real.exp (-u) + Real.exp (-v)) := by
  have aux : ∀ a b : ℝ, a ≤ b →
      |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * (Real.exp (-a) + Real.exp (-b)) := by
    intro a b hab
    have hdiff_nn : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonneg hdiff_nn, abs_of_nonpos (by linarith : a - b ≤ 0)]
    have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have harg : -a + -(b - a) = -b := by ring
      rw [harg]
    have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
      linarith [Real.add_one_le_exp (-(b - a))]
    rw [hfac]
    calc
      Real.exp (-a) * (1 - Real.exp (-(b - a)))
          ≤ Real.exp (-a) * (b - a) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
      _ ≤ (Real.exp (-a) + Real.exp (-b)) * (b - a) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-b)]) (by linarith)
      _ = -(a - b) * (Real.exp (-a) + Real.exp (-b)) := by ring
  rcases le_total u v with huv | hvu
  · exact aux u v huv
  · rw [abs_sub_comm, abs_sub_comm u v, add_comm (Real.exp (-u))]
    exact aux v u hvu

/-- **Time-Translation `L^2(ℝ)` Increment Bound (the paper §19)**:
for `ω > 0` and any shift `τ ∈ ℝ`,
`∫_{ℝ} (K_ω(t - τ) - K_ω(t))^2 dt ≤ ω^{-3} min(1, ω^2 τ^2)`. -/
theorem lineGreenKernel_shift_L2_sq_bound {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
    Integrable (fun t : ℝ => (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2)
        (volume : Measure ℝ) ∧
      (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) ≤
        ω⁻¹ ^ 3 * min 1 (ω ^ 2 * τ ^ 2) := by
  have hK := integrable_and_integral_lineGreenKernel_sq hω
  have hK_shift_int : Integrable (fun t : ℝ => (lineGreenKernel ω (t - τ)) ^ 2) :=
    hK.1.comp_sub_right τ
  have hK_shift_val : (∫ t : ℝ, (lineGreenKernel ω (t - τ)) ^ 2) = 1 / (4 * ω ^ 3) := by
    rw [integral_sub_right_eq_self (fun t : ℝ => (lineGreenKernel ω t) ^ 2) τ, hK.2]
  have hsum_int :
      Integrable (fun t : ℝ => 2 * (lineGreenKernel ω (t - τ)) ^ 2 + 2 * (lineGreenKernel ω t) ^ 2) :=
    (hK_shift_int.const_mul 2).add (hK.1.const_mul 2)
  have hsum_val :
      (∫ t : ℝ, (2 * (lineGreenKernel ω (t - τ)) ^ 2 + 2 * (lineGreenKernel ω t) ^ 2)) =
        ω⁻¹ ^ 3 := by
    rw [integral_add (hK_shift_int.const_mul 2) (hK.1.const_mul 2),
      integral_const_mul, integral_const_mul, hK_shift_val, hK.2]
    have hω0 : ω ≠ 0 := ne_of_gt hω
    field_simp [hω0]
    ring
  have hmeas :
      AEStronglyMeasurable
        (fun t : ℝ => (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) volume := by
    have hc : Continuous (lineGreenKernel ω) := by
      unfold lineGreenKernel
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).div_const _
    exact (((hc.comp (continuous_id.sub continuous_const)).sub hc).pow 2).aestronglyMeasurable
  have hpt1 : ∀ t : ℝ,
      (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2 ≤
        2 * (lineGreenKernel ω (t - τ)) ^ 2 + 2 * (lineGreenKernel ω t) ^ 2 := by
    intro t
    nlinarith [sq_nonneg (lineGreenKernel ω (t - τ) + lineGreenKernel ω t)]
  have hint :
      Integrable (fun t : ℝ => (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) := by
    refine Integrable.mono' hsum_int hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt1 t
  refine ⟨hint, ?_⟩
  have hbound1 :
      (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) ≤ ω⁻¹ ^ 3 * 1 := by
    rw [mul_one, ← hsum_val]
    exact integral_mono hint hsum_int hpt1
  have hpt2 : ∀ t : ℝ,
      (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2 ≤
        (ω ^ 2 * τ ^ 2) *
          (2 * (lineGreenKernel ω (t - τ)) ^ 2 + 2 * (lineGreenKernel ω t) ^ 2) := by
    intro t
    have hlip :
        |lineGreenKernel ω (t - τ) - lineGreenKernel ω t| ≤
          ω * |τ| * (lineGreenKernel ω (t - τ) + lineGreenKernel ω t) := by
      unfold lineGreenKernel
      rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < 2 * ω)]
      have hexp := abs_exp_neg_sub_le_mul_sum
        (u := ω * |t - τ|) (v := ω * |t|) (by positivity) (by positivity)
      have harg1 : -(ω * |t - τ|) = -ω * |t - τ| := by ring
      have harg2 : -(ω * |t|) = -ω * |t| := by ring
      rw [harg1, harg2] at hexp
      have habs : |(ω * |t - τ|) - (ω * |t|)| ≤ ω * |τ| := by
        rw [← mul_sub, abs_mul, abs_of_pos hω]
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (le_of_lt hω)
        · have h1 := abs_add_le (t - τ) τ
          have h2 : (t - τ) + τ = t := by ring
          rw [h2] at h1
          linarith
        · have h1 := abs_add_le t (-τ)
          have h2 : t + (-τ) = t - τ := by ring
          rw [h2, abs_neg] at h1
          linarith
      have hsum_pos : 0 ≤ Real.exp (-ω * |t - τ|) + Real.exp (-ω * |t|) := by positivity
      have hnum :
          |Real.exp (-ω * |t - τ|) - Real.exp (-ω * |t|)| ≤
            (ω * |τ|) * (Real.exp (-ω * |t - τ|) + Real.exp (-ω * |t|)) :=
        le_trans hexp (mul_le_mul_of_nonneg_right habs hsum_pos)
      calc
        |Real.exp (-ω * |t - τ|) - Real.exp (-ω * |t|)| / (2 * ω)
            ≤ ((ω * |τ|) * (Real.exp (-ω * |t - τ|) + Real.exp (-ω * |t|))) / (2 * ω) :=
              div_le_div_of_nonneg_right hnum (by linarith)
        _ = ω * |τ| *
              (Real.exp (-ω * |t - τ|) / (2 * ω) + Real.exp (-ω * |t|) / (2 * ω)) := by ring
    have hK_nn1 : 0 ≤ lineGreenKernel ω (t - τ) := by unfold lineGreenKernel; positivity
    have hK_nn2 : 0 ≤ lineGreenKernel ω t := by unfold lineGreenKernel; positivity
    have hsq_lip :
        (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2 ≤
          (ω * |τ| * (lineGreenKernel ω (t - τ) + lineGreenKernel ω t)) ^ 2 := by
      rw [← sq_abs (lineGreenKernel ω (t - τ) - lineGreenKernel ω t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    calc
      (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2
          ≤ (ω * |τ|) ^ 2 * (lineGreenKernel ω (t - τ) + lineGreenKernel ω t) ^ 2 := by
            linarith [hsq_lip, show (ω * |τ| * (lineGreenKernel ω (t - τ) + lineGreenKernel ω t)) ^ 2 =
              (ω * |τ|) ^ 2 * (lineGreenKernel ω (t - τ) + lineGreenKernel ω t) ^ 2 by ring]
      _ ≤ (ω ^ 2 * τ ^ 2) *
            (2 * (lineGreenKernel ω (t - τ)) ^ 2 + 2 * (lineGreenKernel ω t) ^ 2) := by
          have hτ2 : (ω * |τ|) ^ 2 = ω ^ 2 * τ ^ 2 := by
            rw [mul_pow, sq_abs]
          rw [hτ2]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (lineGreenKernel ω (t - τ) - lineGreenKernel ω t)]
  have hbound2 :
      (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) ≤
        ω⁻¹ ^ 3 * (ω ^ 2 * τ ^ 2) := by
    calc
      (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2)
          ≤ ∫ t : ℝ, (ω ^ 2 * τ ^ 2) *
              (2 * (lineGreenKernel ω (t - τ)) ^ 2 + 2 * (lineGreenKernel ω t) ^ 2) :=
            integral_mono hint (hsum_int.const_mul _) hpt2
      _ = (ω ^ 2 * τ ^ 2) * ω⁻¹ ^ 3 := by rw [integral_const_mul, hsum_val]
      _ = ω⁻¹ ^ 3 * (ω ^ 2 * τ ^ 2) := mul_comm _ _
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ ω⁻¹ ^ 3)]
  exact le_min hbound1 hbound2

/-- **Combined Time + Spherical-Harmonic Continuum `L^2` Row-Difference Series Bound
(the paper §19)**:
given time separation `τ` and spherical chord/geodesic separation `ℓ` with `τ^2 + ℓ^2 ≤ D^2`
(`D ≥ 0`, `R ≥ 1`), where each spherical harmonic eigenspace `j` contributes addition-theorem
weight `(2j + 1) / (4π R^2)` and spherical evaluation squared relative difference
`≤ c_sph min(1, j(j + 1) ℓ^2 / R^2)`, the total `L^2(ℝ × S_R^2)` squared row difference is at most
`((2 + c_sph) / (2π)) (3 + √3) D`. -/
theorem continuum_spectral_row_L2_diff_bound
    {R τ ℓ D cSph : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D) (hcSph : 0 ≤ cSph)
    (hsep : τ ^ 2 + ℓ ^ 2 ≤ D ^ 2)
    (modeRowDiffSq : ℕ → ℝ)
    (hmode_nn : ∀ j, 0 ≤ modeRowDiffSq j)
    (hmode_le : ∀ j : ℕ,
      let ω := Ordered.Curvature.cylinderFreq R j
      modeRowDiffSq j ≤
        2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
          (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) +
        2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
          (cSph * min 1 ((j : ℝ) * ((j : ℝ) + 1) * ℓ ^ 2 / R ^ 2)) *
          (∫ t : ℝ, (lineGreenKernel ω t) ^ 2)) :
    Summable modeRowDiffSq ∧
      (∑' j : ℕ, modeRowDiffSq j) ≤
        ((4 + cSph) / (8 * Real.pi)) * (2 * (3 + Real.sqrt 3) * D) := by
  have hτ_le : τ ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg ℓ]
  have hℓ_le : ℓ ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg τ]
  let g : ℕ → ℝ := fun j =>
    ((4 + cSph) / (8 * Real.pi)) *
      (((2 * (j : ℝ) + 1) / R ^ 2) * (Ordered.Curvature.cylinderFreq R j)⁻¹ ^ 3 *
        min 1 ((Ordered.Curvature.cylinderFreq R j) ^ 2 * D ^ 2))
  have hstep : ∀ j : ℕ, modeRowDiffSq j ≤ g j := by
    intro j
    set ω := Ordered.Curvature.cylinderFreq R j
    have hω_pos : 0 < ω := Ordered.Curvature.cylinderFreq_pos R j
    have hω_sq : ω ^ 2 = 1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2 :=
      Real.sq_sqrt (le_trans zero_le_one (Ordered.Curvature.one_le_cylinderFreqSq R j))
    have ht_shift := (lineGreenKernel_shift_L2_sq_bound hω_pos τ).2
    have ht_norm := (integrable_and_integral_lineGreenKernel_sq hω_pos).2
    have hmin_t : min 1 (ω ^ 2 * τ ^ 2) ≤ min 1 (ω ^ 2 * D ^ 2) :=
      min_le_min_left 1 (mul_le_mul_of_nonneg_left hτ_le (sq_nonneg ω))
    have hmin_s : min 1 ((j : ℝ) * ((j : ℝ) + 1) * ℓ ^ 2 / R ^ 2) ≤ min 1 (ω ^ 2 * D ^ 2) := by
      refine min_le_min_left 1 ?_
      have hj_le : (j : ℝ) * ((j : ℝ) + 1) / R ^ 2 ≤ ω ^ 2 := by linarith [hω_sq]
      calc
        (j : ℝ) * ((j : ℝ) + 1) * ℓ ^ 2 / R ^ 2
            = ((j : ℝ) * ((j : ℝ) + 1) / R ^ 2) * ℓ ^ 2 := by ring
        _ ≤ ω ^ 2 * D ^ 2 :=
            mul_le_mul hj_le hℓ_le (sq_nonneg ℓ) (sq_nonneg ω)
    have hm := hmode_le j
    dsimp only at hm
    rw [ht_norm] at hm
    have h1 :
        2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
            (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2) ≤
          (1 / (2 * Real.pi)) *
            (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) := by
      have hw : 0 ≤ 2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) := by positivity
      calc
        2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
            (∫ t : ℝ, (lineGreenKernel ω (t - τ) - lineGreenKernel ω t) ^ 2)
            ≤ 2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
                (ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (le_trans ht_shift (mul_le_mul_of_nonneg_left hmin_t (by positivity))) hw
        _ = (1 / (2 * Real.pi)) *
              (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) := by ring
    have h2 :
        2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
            (cSph * min 1 ((j : ℝ) * ((j : ℝ) + 1) * ℓ ^ 2 / R ^ 2)) *
            (1 / (4 * ω ^ 3)) ≤
          (cSph / (8 * Real.pi)) *
            (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) := by
      have hw : 0 ≤ 2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) * cSph * (1 / (4 * ω ^ 3)) := by
        positivity
      calc
        2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) *
            (cSph * min 1 ((j : ℝ) * ((j : ℝ) + 1) * ℓ ^ 2 / R ^ 2)) *
            (1 / (4 * ω ^ 3))
            = (2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) * cSph * (1 / (4 * ω ^ 3))) *
                min 1 ((j : ℝ) * ((j : ℝ) + 1) * ℓ ^ 2 / R ^ 2) := by ring
        _ ≤ (2 * ((2 * (j : ℝ) + 1) / (4 * Real.pi * R ^ 2)) * cSph * (1 / (4 * ω ^ 3))) *
              min 1 (ω ^ 2 * D ^ 2) := mul_le_mul_of_nonneg_left hmin_s hw
        _ = (cSph / (8 * Real.pi)) *
              (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) := by ring
    dsimp [g]
    have hcomb :
        (1 / (2 * Real.pi)) * (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) +
            (cSph / (8 * Real.pi)) *
              (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) =
          ((4 + cSph) / (8 * Real.pi)) *
            (((2 * (j : ℝ) + 1) / R ^ 2) * ω⁻¹ ^ 3 * min 1 (ω ^ 2 * D ^ 2)) := by
      ring
    linarith
  have hg_sum : Summable g := by
    dsimp [g]
    refine Summable.mul_left _ ?_
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      (Ordered.Curvature.summable_and_tsum_resolvent_row_sq hR).1
    · have hω_pos : 0 < Ordered.Curvature.cylinderFreq R j :=
        Ordered.Curvature.cylinderFreq_pos R j
      have hmin : 0 ≤ min 1 ((Ordered.Curvature.cylinderFreq R j) ^ 2 * D ^ 2) :=
        le_min zero_le_one (by positivity)
      positivity
    · have hω_pos : 0 < Ordered.Curvature.cylinderFreq R j :=
        Ordered.Curvature.cylinderFreq_pos R j
      calc
        ((2 * (j : ℝ) + 1) / R ^ 2) * (Ordered.Curvature.cylinderFreq R j)⁻¹ ^ 3 *
            min 1 ((Ordered.Curvature.cylinderFreq R j) ^ 2 * D ^ 2)
            ≤ ((2 * (j : ℝ) + 1) / R ^ 2) * (Ordered.Curvature.cylinderFreq R j)⁻¹ ^ 3 * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = ((2 * (j : ℝ) + 1) / R ^ 2) * (Ordered.Curvature.cylinderFreq R j)⁻¹ ^ 3 := mul_one _
  have hmode_sum : Summable modeRowDiffSq :=
    Summable.of_nonneg_of_le hmode_nn hstep hg_sum
  refine ⟨hmode_sum, ?_⟩
  calc
    (∑' j : ℕ, modeRowDiffSq j) ≤ ∑' j : ℕ, g j :=
      Summable.tsum_le_tsum hstep hmode_sum hg_sum
    _ = ((4 + cSph) / (8 * Real.pi)) *
          ∑' j : ℕ,
            ((2 * (j : ℝ) + 1) / R ^ 2) * (Ordered.Curvature.cylinderFreq R j)⁻¹ ^ 3 *
              min 1 ((Ordered.Curvature.cylinderFreq R j) ^ 2 * D ^ 2) :=
        tsum_mul_left
    _ ≤ ((4 + cSph) / (8 * Real.pi)) * (2 * (3 + Real.sqrt 3) * D) :=
        mul_le_mul_of_nonneg_left
          (Ordered.Curvature.spectral_increment_series_bound hR hD) (by positivity)

/-! ## 3. Continuum Fourth-Row `O(R^{-2})` Integral Bounds (Uniform in `η > 0`) -/

/-- Explicit `R`-independent and `η`-independent constant bounding
`|∫_{D > η} (U^4 - F^4 - 4 B_R(1) F^3) dμ|`. -/
def fourthRowUFConst (c0 c1 cB c2 I52 : ℝ) : ℝ :=
  4 * c1 * (1 + 4 * Real.pi * Real.exp 1 * c0) ^ 3 * I52 +
    4 * (c0 + cB) * (1 / (4 * Real.pi) + c0) * c2 ^ 2 +
    8 * c0 ^ 2 * c2 ^ 2

/-- **Continuum Fourth-Row `U^4 - F^4 - 4 B_R(1) F^3` Integral Bound (the paper)**:
on any measure space `(α, μ)` (e.g. `ℝ × S_R^2`) and any exclusion `S_η = {x | η < D x}` (`η > 0`),
combining `Ordered.Curvature.fourth_row_difference_pointwise_bound` with `F ≤ (1 + 4π e c_0) U` on
`{0 < D ≤ 1}`, `F^3 ≤ (1 / (4π) + c_0) F^2` on `{D > 1}`, `L^2` row bounds, and local `√D U^3`
integrability yields `|∫_{D > η} (U^4 - F^4 - 4 B_R(1) F^3) dμ| ≤ fourthRowUFConst * R^{-2}`
UNIFORMLY in `η > 0`. -/
theorem continuum_fourth_row_UF_integral_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {D F : α → ℝ} {BR1 R η c0 c1 cB c2 I52 : ℝ}
    (hR : 1 ≤ R) (hη : 0 ≤ η)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hcB : 0 ≤ cB) (_hc2 : 0 ≤ c2) (_hI52 : 0 ≤ I52)
    (hD_meas : Measurable D)
    (hF_meas : AEStronglyMeasurable F μ)
    (hF_nn : ∀ x, η < D x → 0 ≤ F x)
    (hBR : |BR1| ≤ cB * R⁻¹ ^ 2)
    (hsup : ∀ x, η < D x → |Ordered.Curvature.yukawaG (D x) - F x| ≤ c0 * R⁻¹ ^ 2)
    (hnear : ∀ x, η < D x → D x ≤ 1 →
      |Ordered.Curvature.yukawaG (D x) - F x - BR1| ≤ c1 * R⁻¹ ^ 2 * Real.sqrt (D x))
    (hF2_int : IntegrableOn (fun x => (F x) ^ 2) {x | η < D x} μ)
    (hU2_int : IntegrableOn (fun x => (Ordered.Curvature.yukawaG (D x)) ^ 2) {x | η < D x} μ)
    (hF2_le : (∫ x in {x | η < D x}, (F x) ^ 2 ∂μ) ≤ c2 ^ 2)
    (hU2_le : (∫ x in {x | η < D x}, (Ordered.Curvature.yukawaG (D x)) ^ 2 ∂μ) ≤ c2 ^ 2)
    (h52_int : IntegrableOn
      (fun x => Real.sqrt (D x) * (Ordered.Curvature.yukawaG (D x)) ^ 3)
      {x | η < D x ∧ D x ≤ 1} μ)
    (h52_le : (∫ x in {x | η < D x ∧ D x ≤ 1},
      Real.sqrt (D x) * (Ordered.Curvature.yukawaG (D x)) ^ 3 ∂μ) ≤ I52) :
    let U : α → ℝ := fun x => Ordered.Curvature.yukawaG (D x)
    IntegrableOn (fun x => (U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3) {x | η < D x} μ ∧
      |∫ x in {x | η < D x}, ((U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3) ∂μ| ≤
        fourthRowUFConst c0 c1 cB c2 I52 * R⁻¹ ^ 2 := by
  intro U
  set Sη : Set α := {x | η < D x}
  set Snear : Set α := {x | η < D x ∧ D x ≤ 1}
  have hSη_meas : MeasurableSet Sη := measurableSet_lt measurable_const hD_meas
  have hSnear_meas : MeasurableSet Snear :=
    hSη_meas.inter (measurableSet_le hD_meas measurable_const)
  have hRinv2_le : R⁻¹ ^ 2 ≤ 1 := by
    have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have h0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hR)
    calc
      R⁻¹ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 := one_pow 2
  set κ1 := 1 + 4 * Real.pi * Real.exp 1 * c0
  set κ2 := 1 / (4 * Real.pi) + c0
  let dom : α → ℝ := fun x =>
    (4 * c1 * κ1 ^ 3 *
        Snear.indicator (fun y => Real.sqrt (D y) * (U y) ^ 3) x +
      4 * (c0 + cB) * κ2 * (F x) ^ 2 +
      4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2)) * R⁻¹ ^ 2
  have hnear_ind_int :
      IntegrableOn (Snear.indicator (fun y => Real.sqrt (D y) * (U y) ^ 3)) Sη μ := by
    rw [integrableOn_indicator_iff hSnear_meas.nullMeasurableSet]
    have hinter : Snear ∩ Sη = Snear := inter_eq_self_of_subset_left fun _ h => h.1
    rwa [hinter]
  have ht1_int :
      IntegrableOn (fun x => 4 * c1 * κ1 ^ 3 *
        Snear.indicator (fun y => Real.sqrt (D y) * (U y) ^ 3) x) Sη μ :=
    hnear_ind_int.const_mul (4 * c1 * κ1 ^ 3)
  have ht2_int :
      IntegrableOn (fun x => 4 * (c0 + cB) * κ2 * (F x) ^ 2) Sη μ :=
    hF2_int.const_mul (4 * (c0 + cB) * κ2)
  have ht12_int :
      IntegrableOn (fun x =>
        4 * c1 * κ1 ^ 3 * Snear.indicator (fun y => Real.sqrt (D y) * (U y) ^ 3) x +
        4 * (c0 + cB) * κ2 * (F x) ^ 2) Sη μ :=
    ht1_int.add ht2_int
  have hFU2_int : IntegrableOn (fun x => (F x) ^ 2 + (U x) ^ 2) Sη μ :=
    hF2_int.add hU2_int
  have ht3_int :
      IntegrableOn (fun x => 4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2)) Sη μ :=
    hFU2_int.const_mul (4 * c0 ^ 2)
  have hdom_int : IntegrableOn dom Sη μ := (ht12_int.add ht3_int).mul_const (R⁻¹ ^ 2)
  have hU_meas : AEStronglyMeasurable U μ := by
    have hm : Measurable U :=
      ((measurable_id.neg.exp).div (measurable_const.mul measurable_id)).comp hD_meas
    exact hm.aestronglyMeasurable
  have hf_meas :
      AEStronglyMeasurable (fun x => (U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3) μ :=
    ((hU_meas.pow 4).sub (hF_meas.pow 4)).sub ((hF_meas.pow 3).const_mul (4 * BR1))
  have hpt : ∀ x ∈ Sη, |(U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3| ≤ dom x := by
    intro x hx
    have hDx_pos : 0 < D x := hη.trans_lt hx
    have hpt0 := Ordered.Curvature.fourth_row_difference_pointwise_bound
      hR (hF_nn x hx) (hsup x hx) hBR (hnear x hx)
    dsimp [dom]
    have hF_le_U_add : F x ≤ U x + c0 := by
      have h1 : F x - U x ≤ c0 * R⁻¹ ^ 2 := (abs_le.mp (hsup x hx)).1 |> fun h => by linarith
      have h2 : c0 * R⁻¹ ^ 2 ≤ c0 * 1 := mul_le_mul_of_nonneg_left hRinv2_le hc0
      linarith
    by_cases hD1 : D x ≤ 1
    · have hmem : x ∈ Snear := ⟨hx, hD1⟩
      simp only [hD1, ↓reduceIte] at hpt0
      simp only [hmem, indicator_of_mem]
      -- On `0 < D x ≤ 1`, `U x ≥ e^{-1} / (4π)`, so `1 ≤ 4π e U x` and `F x ≤ κ1 U x`:
      have hU_ge : Real.exp (-1) / (4 * Real.pi) ≤ U x := by
        dsimp [U]
        unfold Ordered.Curvature.yukawaG
        have hexp_ge : Real.exp (-1) ≤ Real.exp (-D x) := Real.exp_le_exp.mpr (by linarith)
        have hden_le : 4 * Real.pi * D x ≤ 4 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
        calc
          Real.exp (-1) / (4 * Real.pi)
              = Real.exp (-1) / (4 * Real.pi * 1) := by ring
          _ ≤ Real.exp (-1) / (4 * Real.pi * D x) :=
              div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity) hden_le
          _ ≤ Real.exp (-D x) / (4 * Real.pi * D x) :=
              div_le_div_of_nonneg_right hexp_ge (by positivity)
      have hU_pos : 0 < U x := lt_of_lt_of_le (by positivity) hU_ge
      have hone_le : 1 ≤ 4 * Real.pi * Real.exp 1 * U x := by
        have hm := mul_le_mul_of_nonneg_left hU_ge (by positivity : 0 ≤ 4 * Real.pi * Real.exp 1)
        have hcancel : 4 * Real.pi * Real.exp 1 * (Real.exp (-1) / (4 * Real.pi)) = 1 := by
          have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
          have he : Real.exp 1 * Real.exp (-1) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc
            4 * Real.pi * Real.exp 1 * (Real.exp (-1) / (4 * Real.pi))
                = (Real.exp 1 * Real.exp (-1)) * ((4 * Real.pi) / (4 * Real.pi)) := by ring
            _ = 1 := by rw [he, div_self (by positivity)] ; ring
        rwa [hcancel] at hm
      have hF_le_κ1 : F x ≤ κ1 * U x := by
        dsimp [κ1]
        have hc0U : c0 ≤ c0 * (4 * Real.pi * Real.exp 1 * U x) := by
          simpa using mul_le_mul_of_nonneg_left hone_le hc0
        linarith
      have hF3_le : (F x) ^ 3 ≤ κ1 ^ 3 * (U x) ^ 3 := by
        calc
          (F x) ^ 3 ≤ (κ1 * U x) ^ 3 := pow_le_pow_left₀ (hF_nn x hx) hF_le_κ1 3
          _ = κ1 ^ 3 * (U x) ^ 3 := mul_pow _ _ 3
      have hsqrt_F3 :
          4 * c1 * (Real.sqrt (D x) * (F x) ^ 3) ≤
            4 * c1 * κ1 ^ 3 * (Real.sqrt (D x) * (U x) ^ 3) := by
        have hmul := mul_le_mul_of_nonneg_left hF3_le (Real.sqrt_nonneg (D x))
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 4 * c1)
        linarith
      have hextra_nn : 0 ≤ 4 * (c0 + cB) * κ2 * (F x) ^ 2 := by
        dsimp [κ2]
        positivity
      have hmain :
          4 * c1 * (Real.sqrt (D x) * (F x) ^ 3) + 4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2) ≤
            4 * c1 * κ1 ^ 3 * (Real.sqrt (D x) * (U x) ^ 3) +
              4 * (c0 + cB) * κ2 * (F x) ^ 2 +
              4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2) := by
        linarith
      calc
        |(U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3|
            ≤ (4 * c1 * (Real.sqrt (D x) * (F x) ^ 3) +
                4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2)) * R⁻¹ ^ 2 := by linarith [hpt0]
        _ ≤ (4 * c1 * κ1 ^ 3 * (Real.sqrt (D x) * (U x) ^ 3) +
              4 * (c0 + cB) * κ2 * (F x) ^ 2 +
              4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2)) * R⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right hmain (sq_nonneg _)
    · have hnot : x ∉ Snear := fun h => hD1 h.2
      simp only [hD1, ↓reduceIte] at hpt0
      simp only [hnot, not_false_eq_true, indicator_of_notMem, mul_zero, zero_add]
      push Not at hD1
      have hU_le : U x ≤ 1 / (4 * Real.pi) := by
        dsimp [U]
        unfold Ordered.Curvature.yukawaG
        have hexp1 : Real.exp (-D x) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith)
        have hden_ge : 4 * Real.pi * 1 ≤ 4 * Real.pi * D x :=
          mul_le_mul_of_nonneg_left (le_of_lt hD1) (by positivity)
        calc
          Real.exp (-D x) / (4 * Real.pi * D x)
              ≤ 1 / (4 * Real.pi * D x) := div_le_div_of_nonneg_right hexp1 (by positivity)
          _ ≤ 1 / (4 * Real.pi * 1) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
          _ = 1 / (4 * Real.pi) := by ring
      have hF_le_κ2 : F x ≤ κ2 := by dsimp [κ2]; linarith
      have hF3_le : (F x) ^ 3 ≤ κ2 * (F x) ^ 2 := by
        calc
          (F x) ^ 3 = F x * (F x) ^ 2 := by ring
          _ ≤ κ2 * (F x) ^ 2 := mul_le_mul_of_nonneg_right hF_le_κ2 (sq_nonneg _)
      have hfar_le :
          4 * (c0 + cB) * (F x) ^ 3 ≤ 4 * (c0 + cB) * κ2 * (F x) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hF3_le (by positivity : 0 ≤ 4 * (c0 + cB))
        linarith
      calc
        |(U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3|
            ≤ (4 * (c0 + cB) * (F x) ^ 3 +
                4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2)) * R⁻¹ ^ 2 := by linarith [hpt0]
        _ ≤ (4 * (c0 + cB) * κ2 * (F x) ^ 2 +
              4 * c0 ^ 2 * ((F x) ^ 2 + (U x) ^ 2)) * R⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right (add_le_add hfar_le le_rfl) (sq_nonneg _)
  have hint : IntegrableOn (fun x => (U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3) Sη μ := by
    refine Integrable.mono' hdom_int hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem hSη_meas] with x hx
    rw [Real.norm_eq_abs]
    exact hpt x hx
  refine ⟨hint, ?_⟩
  have hind_eq :
      (∫ x in Sη, Snear.indicator (fun y => Real.sqrt (D y) * (U y) ^ 3) x ∂μ) =
        ∫ x in Snear, Real.sqrt (D x) * (U x) ^ 3 ∂μ := by
    rw [setIntegral_indicator hSnear_meas]
    have hinter : Sη ∩ Snear = Snear := inter_eq_self_of_subset_right fun _ h => h.1
    rw [hinter]
  calc
    |∫ x in Sη, ((U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3) ∂μ|
        ≤ ∫ x in Sη, |(U x) ^ 4 - (F x) ^ 4 - 4 * BR1 * (F x) ^ 3| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x in Sη, dom x ∂μ :=
        setIntegral_mono_on hint.abs hdom_int hSη_meas hpt
    _ = (4 * c1 * κ1 ^ 3 * (∫ x in Snear, Real.sqrt (D x) * (U x) ^ 3 ∂μ) +
          4 * (c0 + cB) * κ2 * (∫ x in Sη, (F x) ^ 2 ∂μ) +
          4 * c0 ^ 2 * ((∫ x in Sη, (F x) ^ 2 ∂μ) + (∫ x in Sη, (U x) ^ 2 ∂μ))) * R⁻¹ ^ 2 := by
        dsimp [dom]
        rw [integral_mul_const, integral_add ht12_int ht3_int, integral_add ht1_int ht2_int,
          integral_const_mul, hind_eq, integral_const_mul,
          integral_const_mul, integral_add hF2_int hU2_int]
    _ ≤ (4 * c1 * κ1 ^ 3 * I52 +
          4 * (c0 + cB) * κ2 * c2 ^ 2 +
          4 * c0 ^ 2 * (c2 ^ 2 + c2 ^ 2)) * R⁻¹ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left h52_le (by dsimp [κ1]; positivity)
        · exact mul_le_mul_of_nonneg_left hF2_le (by dsimp [κ2]; positivity)
        · exact mul_le_mul_of_nonneg_left (add_le_add hF2_le hU2_le) (by positivity)
    _ = fourthRowUFConst c0 c1 cB c2 I52 * R⁻¹ ^ 2 := by
        unfold fourthRowUFConst
        dsimp [κ1, κ2]
        ring

/-- Cylindrical `(q, ρ)` pullback weight on `ℝ³` (`q = z₀`, `ρ = √(z₁^2 + z₂^2)`, `D = ‖z‖`,
the paper §11 and §19). -/
def cylPullbackDensity (R : ℝ) (z : R3) : ℝ :=
  if Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2) ≤ 2 * R then
    (Real.sqrt (1 + (z 0) ^ 2 / (4 * R ^ 2)))⁻¹
  else
    0

theorem cylPullbackDensity_bounds (R : ℝ) (z : R3) :
    0 ≤ cylPullbackDensity R z ∧ cylPullbackDensity R z ≤ 1 := by
  unfold cylPullbackDensity
  by_cases h : Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2) ≤ 2 * R
  · simp only [h, ↓reduceIte]
    have hge : 1 ≤ Real.sqrt (1 + (z 0) ^ 2 / (4 * R ^ 2)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ (z 0) ^ 2 / (4 * R ^ 2) by positivity])
    exact ⟨by positivity, inv_le_one_of_one_le₀ hge⟩
  · simp [h]

theorem cylPullbackDensity_measurable (R : ℝ) : Measurable (cylPullbackDensity R) := by
  unfold cylPullbackDensity
  have hc0 : Measurable (fun z : R3 => z 0) := measurable_coord_R3 0
  have hc1 : Measurable (fun z : R3 => z 1) := measurable_coord_R3 1
  have hc2 : Measurable (fun z : R3 => z 2) := measurable_coord_R3 2
  have hρ : Measurable (fun z : R3 => Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)) :=
    ((hc1.pow_const 2).add (hc2.pow_const 2)).sqrt
  have hw : Measurable (fun z : R3 => (Real.sqrt (1 + (z 0) ^ 2 / (4 * R ^ 2)))⁻¹) :=
    ((measurable_const.add ((hc0.pow_const 2).div_const _)).sqrt).inv
  exact Measurable.ite (measurableSet_le hρ measurable_const) hw measurable_const

/-- Uniform-in-`η` cylinder-pullback bound for the near-diagonal fourth-row integral
`∫_{η < ‖z‖ ≤ 1} w_R(z) √‖z‖ G(‖z‖)^3 dz ≤ 1 / (8 π^2)` (discharging `I52 ≤ 1 / (8 π^2)` in
`continuum_fourth_row_UF_integral_bound`). -/
theorem cylPullback_sqrt_yukawaG_cube_bound_R3 (R : ℝ) {η : ℝ} (hη : 0 < η) :
    IntegrableOn
      (fun z : R3 => cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3))
      {z : R3 | η < ‖z‖ ∧ ‖z‖ ≤ 1} ∧
    (∫ z in {z : R3 | η < ‖z‖ ∧ ‖z‖ ≤ 1},
      cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3)) ≤
      1 / (8 * Real.pi ^ 2) := by
  set S : Set R3 := {z : R3 | η < ‖z‖ ∧ ‖z‖ ≤ 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hsub : S ⊆ closedBall (0 : R3) 1 := by
    intro z hz
    simp [mem_closedBall, dist_eq_norm, hz.2]
  have hunit := integrableOn_and_setIntegral_sqrt_div_cube_unitBall_R3 0
  simp only [sub_zero] at hunit
  have hunit_cb : IntegrableOn (fun z : R3 => Real.sqrt ‖z‖ / ‖z‖ ^ 3) (closedBall (0 : R3) 1) :=
    (integrableOn_congr_set_ae (ball_ae_eq_closedBall_R3 0 1)).mp hunit.1
  have hdom_S :
      IntegrableOn (fun z : R3 => (1 / (4 * Real.pi) ^ 3) * (Real.sqrt ‖z‖ / ‖z‖ ^ 3)) S :=
    (hunit_cb.mono_set hsub).const_mul _
  have hf_meas :
      AEStronglyMeasurable
        (fun z : R3 =>
          cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3))
        volume := by
    have hG : Measurable (fun z : R3 => Ordered.Curvature.yukawaG ‖z‖) :=
      ((continuous_norm.measurable.neg.exp).div
        (measurable_const.mul continuous_norm.measurable))
    exact ((cylPullbackDensity_measurable R).mul
      ((continuous_norm.measurable.sqrt).mul (hG.pow_const 3))).aestronglyMeasurable
  have hpt : ∀ z ∈ S,
      0 ≤ cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3) ∧
        cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3) ≤
          (1 / (4 * Real.pi) ^ 3) * (Real.sqrt ‖z‖ / ‖z‖ ^ 3) := by
    intro z hz
    have hnorm_pos : 0 < ‖z‖ := lt_trans hη hz.1
    have hw := cylPullbackDensity_bounds R z
    have hG_nn : 0 ≤ Ordered.Curvature.yukawaG ‖z‖ := by
      unfold Ordered.Curvature.yukawaG
      positivity
    have hG_le : Ordered.Curvature.yukawaG ‖z‖ ≤ 1 / (4 * Real.pi * ‖z‖) := by
      unfold Ordered.Curvature.yukawaG
      have hexp1 : Real.exp (-‖z‖) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      exact div_le_div_of_nonneg_right hexp1 (by positivity)
    refine ⟨mul_nonneg hw.1 (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hG_nn 3)), ?_⟩
    have hG3 : (Ordered.Curvature.yukawaG ‖z‖) ^ 3 ≤ (1 / (4 * Real.pi) ^ 3) * (1 / ‖z‖ ^ 3) := by
      calc
        (Ordered.Curvature.yukawaG ‖z‖) ^ 3
            ≤ (1 / (4 * Real.pi * ‖z‖)) ^ 3 := pow_le_pow_left₀ hG_nn hG_le 3
        _ = (1 / (4 * Real.pi) ^ 3) * (1 / ‖z‖ ^ 3) := by ring
    calc
      cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3)
          ≤ 1 * (Real.sqrt ‖z‖ * ((1 / (4 * Real.pi) ^ 3) * (1 / ‖z‖ ^ 3))) := by
            refine mul_le_mul hw.2 ?_
              (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hG_nn 3)) zero_le_one
            exact mul_le_mul_of_nonneg_left hG3 (Real.sqrt_nonneg _)
      _ = (1 / (4 * Real.pi) ^ 3) * (Real.sqrt ‖z‖ / ‖z‖ ^ 3) := by ring
  have hint :
      IntegrableOn
        (fun z : R3 =>
          cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3))
        S := by
    refine Integrable.mono' hdom_S hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    rw [Real.norm_of_nonneg (hpt z hz).1]
    exact (hpt z hz).2
  refine ⟨hint, ?_⟩
  calc
    (∫ z in S,
        cylPullbackDensity R z * (Real.sqrt ‖z‖ * (Ordered.Curvature.yukawaG ‖z‖) ^ 3))
        ≤ ∫ z in S, (1 / (4 * Real.pi) ^ 3) * (Real.sqrt ‖z‖ / ‖z‖ ^ 3) :=
          setIntegral_mono_on hint hdom_S hS_meas fun z hz => (hpt z hz).2
    _ ≤ ∫ z in closedBall (0 : R3) 1, (1 / (4 * Real.pi) ^ 3) * (Real.sqrt ‖z‖ / ‖z‖ ^ 3) :=
        setIntegral_mono_set (hunit_cb.const_mul _)
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall hsub)
    _ = (1 / (4 * Real.pi) ^ 3) * (8 * Real.pi) := by
        rw [integral_const_mul, ← setIntegral_congr_set (ball_ae_eq_closedBall_R3 0 1), hunit.2]
    _ = 1 / (8 * Real.pi ^ 2) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi0]
        ring

/-- **Continuum 3D `(q, ρ)` Fourth-Row Integral Comparison (the paper)**:
for EVERY `R > 0` and EVERY `η > 0` (uniformly in `η`!), the Euclidean fourth-row integral of `G`
on `{‖z‖ > η} ⊂ ℝ³` and the `(q, ρ)` cylinder-weighted integral of `U^4` on `{D > η}` differ by at
most `(1 / (1024 π^3)) R^{-2}`. -/
theorem q_rho_fourth_row_continuum_integral_bound_R3
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    let Sη : Set R3 := {z : R3 | η < ‖z‖}
    IntegrableOn (fun z : R3 => (Ordered.Curvature.yukawaG ‖z‖) ^ 4) Sη ∧
      IntegrableOn
        (fun z : R3 => cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) Sη ∧
      |(∫ z in Sη, (Ordered.Curvature.yukawaG ‖z‖) ^ 4) -
          (∫ z in Sη, cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4)| ≤
        (1 / (1024 * Real.pi ^ 3)) * R⁻¹ ^ 2 := by
  intro Sη
  have hSη_meas : MeasurableSet Sη :=
    measurableSet_lt measurable_const continuous_norm.measurable
  -- Both `G(‖z‖)^4` and `w_R(z) G(‖z‖)^4` are integrable on `{‖z‖ > η}` since `G(‖z‖)^2 ≤ (4π η)^{-2}`:
  have hG2 := integrable_and_integral_yukawaG_sq_R3 0
  simp only [sub_zero] at hG2
  have hG4_meas : AEStronglyMeasurable (fun z : R3 => (Ordered.Curvature.yukawaG ‖z‖) ^ 4) volume :=
    ((((continuous_norm.measurable.neg.exp).div
      (measurable_const.mul continuous_norm.measurable))).pow_const 4).aestronglyMeasurable
  have hG4_int : IntegrableOn (fun z : R3 => (Ordered.Curvature.yukawaG ‖z‖) ^ 4) Sη := by
    refine Integrable.mono' ((hG2.1.restrict).const_mul (1 / (16 * Real.pi ^ 2 * η ^ 2)))
      hG4_meas.restrict ?_
    filter_upwards [ae_restrict_mem hSη_meas] with z hz
    have hz_gt : η < ‖z‖ := hz
    rw [Real.norm_of_nonneg (by positivity)]
    have hG_le : Ordered.Curvature.yukawaG ‖z‖ ≤ 1 / (4 * Real.pi * η) := by
      unfold Ordered.Curvature.yukawaG
      have hexp1 : Real.exp (-‖z‖) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        Real.exp (-‖z‖) / (4 * Real.pi * ‖z‖)
            ≤ 1 / (4 * Real.pi * ‖z‖) := div_le_div_of_nonneg_right hexp1 (by positivity)
        _ ≤ 1 / (4 * Real.pi * η) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left (le_of_lt hz_gt) (by positivity))
    have hG_nn : 0 ≤ Ordered.Curvature.yukawaG ‖z‖ := by
      unfold Ordered.Curvature.yukawaG
      have : 0 < ‖z‖ := lt_trans hη hz_gt
      positivity
    have hG2_le : (Ordered.Curvature.yukawaG ‖z‖) ^ 2 ≤ 1 / (16 * Real.pi ^ 2 * η ^ 2) := by
      calc
        (Ordered.Curvature.yukawaG ‖z‖) ^ 2
            ≤ (1 / (4 * Real.pi * η)) ^ 2 := pow_le_pow_left₀ hG_nn hG_le 2
        _ = 1 / (16 * Real.pi ^ 2 * η ^ 2) := by ring
    calc
      (Ordered.Curvature.yukawaG ‖z‖) ^ 4
          = (Ordered.Curvature.yukawaG ‖z‖) ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 2 := by ring
      _ ≤ (1 / (16 * Real.pi ^ 2 * η ^ 2)) * (Ordered.Curvature.yukawaG ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hG2_le (sq_nonneg _)
  have hwG4_int :
      IntegrableOn
        (fun z : R3 => cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) Sη := by
    refine Integrable.mono' hG4_int
      (((cylPullbackDensity_measurable R).aestronglyMeasurable.mul hG4_meas)).restrict ?_
    filter_upwards [ae_restrict_mem hSη_meas] with z _
    have hw := cylPullbackDensity_bounds R z
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 (by positivity))]
    exact mul_le_of_le_one_left (by positivity) hw.2
  refine ⟨hG4_int, hwG4_int, ?_⟩
  rw [← integral_sub hG4_int hwG4_int]
  have hmom := integrable_and_integral_norm_sq_yukawaG_pow_four_R3
  -- Notice `‖z‖^2 = (z 0)^2 + (z 1)^2 + (z 2)^2 = q^2 + ρ^2` on `R3`!
  have hnorm_qρ : ∀ z : R3, (z 0) ^ 2 + (Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)) ^ 2 = ‖z‖ ^ 2 := by
    intro z
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hpt : ∀ z : R3,
      0 ≤ (Ordered.Curvature.yukawaG ‖z‖) ^ 4 -
            cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4 ∧
        (Ordered.Curvature.yukawaG ‖z‖) ^ 4 -
            cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4 ≤
          (1 / (4 * R ^ 2)) * (‖z‖ ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) := by
    intro z
    have hqρ := Ordered.Curvature.q_rho_fourth_row_density_error_bound
      (q := z 0) (ρ := Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)) (R := R)
      (val := (Ordered.Curvature.yukawaG ‖z‖) ^ 4)
      hR (Real.sqrt_nonneg _) (by positivity)
    dsimp only at hqρ
    unfold cylPullbackDensity
    rw [hnorm_qρ z] at hqρ
    refine ⟨hqρ.1, ?_⟩
    calc
      (Ordered.Curvature.yukawaG ‖z‖) ^ 4 -
          (if Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2) ≤ 2 * R then
            (Real.sqrt (1 + (z 0) ^ 2 / (4 * R ^ 2)))⁻¹ else 0) *
            (Ordered.Curvature.yukawaG ‖z‖) ^ 4
          ≤ (‖z‖ ^ 2 / (4 * R ^ 2)) * (Ordered.Curvature.yukawaG ‖z‖) ^ 4 := hqρ.2
      _ = (1 / (4 * R ^ 2)) * (‖z‖ ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) := by ring
  have hdiff_nn :
      0 ≤ ∫ z in Sη,
        ((Ordered.Curvature.yukawaG ‖z‖) ^ 4 -
          cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) :=
    setIntegral_nonneg hSη_meas fun z _ => (hpt z).1
  rw [abs_of_nonneg hdiff_nn]
  calc
    (∫ z in Sη,
        ((Ordered.Curvature.yukawaG ‖z‖) ^ 4 -
          cylPullbackDensity R z * (Ordered.Curvature.yukawaG ‖z‖) ^ 4))
        ≤ ∫ z in Sη, (1 / (4 * R ^ 2)) * (‖z‖ ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) :=
          setIntegral_mono (hG4_int.sub hwG4_int) (hmom.1.restrict.const_mul _) fun z => (hpt z).2
    _ ≤ ∫ z : R3, (1 / (4 * R ^ 2)) * (‖z‖ ^ 2 * (Ordered.Curvature.yukawaG ‖z‖) ^ 4) := by
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set (hmom.1.const_mul (1 / (4 * R ^ 2))).integrableOn
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall fun _ _ => mem_univ _)
    _ = (1 / (4 * R ^ 2)) * (1 / (256 * Real.pi ^ 3)) := by
        rw [integral_const_mul, hmom.2]
    _ = (1 / (1024 * Real.pi ^ 3)) * R⁻¹ ^ 2 := by ring

/-! ## 4. Scaled-Chart Exclusion Radius Expansion and `S^2` Antipodal Cancellation -/

/-- **Exact Exclusion Radius Expansion (the paper §19)**:
for `‖x‖ = R` (`R ≥ 1`), `‖ω‖ = 1`, `0 < η ≤ R / 4`, and any `s ≥ 0` satisfying
`s / √(‖x + s • ω‖ / R) = η`, one has `η / 2 ≤ s ≤ 2 η` and
`|s - (η + (⟨x, ω⟩ / (2 R^2)) η^2)| ≤ (79 / R^2) η^3` uniformly in direction `ω`. -/
theorem scaled_chart_exclusion_radius_expansion
    {x ω : R3} {R η s : ℝ}
    (hR : 1 ≤ R) (hη_pos : 0 < η) (hη_le : η ≤ R / 4) (hs_nn : 0 ≤ s)
    (hx : ‖x‖ = R) (hω : ‖ω‖ = 1)
    (hroot : s / Real.sqrt (‖x + s • ω‖ / R) = η) :
    (η / 2 ≤ s ∧ s ≤ 2 * η) ∧
      |s - (η + (@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η ^ 2)| ≤ (79 / R ^ 2) * η ^ 3 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR0 : R ≠ 0 := ne_of_gt hR_pos
  have hnorm_pos : 0 < ‖x + s • ω‖ := by
    by_contra hnot
    push Not at hnot
    have h0 : ‖x + s • ω‖ = 0 := le_antisymm hnot (norm_nonneg _)
    rw [h0, zero_div, Real.sqrt_zero, div_zero] at hroot
    linarith
  set q := ‖x + s • ω‖ / R
  have hq_pos : 0 < q := div_pos hnorm_pos hR_pos
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hs_eq : s = η * Real.sqrt q := by
    have := (div_eq_iff (ne_of_gt hsqrt_pos)).mp hroot
    linarith
  have hs_sq_q : s ^ 2 = η ^ 2 * q := by
    rw [hs_eq, mul_pow, Real.sq_sqrt (le_of_lt hq_pos)]
  have hq_hi1 : q ≤ 1 + s / R := by
    dsimp [q]
    have htri : ‖x + s • ω‖ ≤ R + s := by
      calc
        ‖x + s • ω‖ ≤ ‖x‖ + ‖s • ω‖ := norm_add_le _ _
        _ = R + s := by rw [hx, norm_smul, Real.norm_of_nonneg hs_nn, hω, mul_one]
    calc
      ‖x + s • ω‖ / R ≤ (R + s) / R := div_le_div_of_nonneg_right htri (le_of_lt hR_pos)
      _ = 1 + s / R := by field_simp [hR0]
  have hs_lt_R : s < R := by
    by_contra hge
    push Not at hge
    have h1 : s ^ 2 ≤ η ^ 2 * (2 * s / R) := by
      calc
        s ^ 2 = η ^ 2 * q := hs_sq_q
        _ ≤ η ^ 2 * (1 + s / R) := mul_le_mul_of_nonneg_left hq_hi1 (sq_nonneg η)
        _ ≤ η ^ 2 * (s / R + s / R) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
            have : 1 ≤ s / R := (one_le_div hR_pos).mpr hge
            linarith
        _ = η ^ 2 * (2 * s / R) := by ring
    have hη2 : η ^ 2 ≤ R ^ 2 / 16 := by
      calc
        η ^ 2 ≤ (R / 4) ^ 2 := pow_le_pow_left₀ (le_of_lt hη_pos) hη_le 2
        _ = R ^ 2 / 16 := by ring
    have hs_pos : 0 < s := lt_of_lt_of_le hR_pos hge
    have h2 : s ^ 2 ≤ (R ^ 2 / 16) * (2 * s / R) :=
      le_trans h1 (mul_le_mul_of_nonneg_right hη2 (by positivity))
    have h3 : (R ^ 2 / 16) * (2 * s / R) = (R / 8) * s := by field_simp [hR0]; ring
    rw [h3] at h2
    nlinarith
  have hs_hi : s ≤ 2 * η := by
    have hq2 : q ≤ 2 := by
      have : s / R ≤ 1 := (div_le_one hR_pos).mpr (le_of_lt hs_lt_R)
      linarith
    have hsq : s ^ 2 ≤ (2 * η) ^ 2 := by
      calc
        s ^ 2 = η ^ 2 * q := hs_sq_q
        _ ≤ η ^ 2 * 2 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg η)
        _ ≤ (2 * η) ^ 2 := by nlinarith [sq_nonneg η]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hs_lo : η / 2 ≤ s := by
    have hs_le_R2 : s ≤ R / 2 := by linarith
    have hnorm_lo : R / 2 ≤ ‖x + s • ω‖ := by
      have htri : ‖x‖ ≤ ‖x + s • ω‖ + ‖-(s • ω)‖ := by
        simpa using norm_add_le (x + s • ω) (-(s • ω))
      rw [hx, norm_neg, norm_smul, Real.norm_of_nonneg hs_nn, hω, mul_one] at htri
      linarith
    have hq_lo : 1 / 4 ≤ q := by
      dsimp [q]
      calc
        (1 / 4 : ℝ) ≤ (R / 2) / R := by field_simp [hR0]; norm_num
        _ ≤ ‖x + s • ω‖ / R := div_le_div_of_nonneg_right hnorm_lo (le_of_lt hR_pos)
    have hsq : (η / 2) ^ 2 ≤ s ^ 2 := by
      calc
        (η / 2) ^ 2 = η ^ 2 * (1 / 4) := by ring
        _ ≤ η ^ 2 * q := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg η)
        _ = s ^ 2 := hs_sq_q.symm
    have hle := (abs_le_of_sq_le_sq' hsq hs_nn).2
    -- Wait: `abs_le_of_sq_le_sq'` requires LHS^2 ≤ RHS^2: let's use `Real.sqrt_le_sqrt`!
    have hsqrt_le := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hs_nn] at hsqrt_le
  refine ⟨⟨hs_lo, hs_hi⟩, ?_⟩
  -- Quartic identity: `q^2 = 1 + u` where `u = (2 ⟨x, ω⟩ / R^2) s + s^2 / R^2`, `y = √q = s / η`:
  set y := Real.sqrt q
  set u := (2 * @inner ℝ R3 _ x ω / R ^ 2) * s + s ^ 2 / R ^ 2
  have hy_nn : 0 ≤ y := le_of_lt hsqrt_pos
  have hy_hi : y ≤ 2 := by
    have : η * y ≤ η * 2 := by linarith [hs_eq, hs_hi]
    exact le_of_mul_le_mul_left this hη_pos
  have hq2_eq : q ^ 2 = 1 + u := by
    dsimp [q, u]
    rw [div_pow, norm_add_sq_real, hx, norm_smul, Real.norm_of_nonneg hs_nn, hω, mul_one,
      inner_smul_right]
    field_simp [hR0]
    ring
  have hy4 : y ^ 4 = 1 + u := by
    have hy2 : y ^ 2 = q := Real.sq_sqrt (le_of_lt hq_pos)
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [hy2]
      _ = 1 + u := hq2_eq
  have hpoly : y - (1 + u / 4) = -((y - 1) ^ 2 * (y ^ 2 + 2 * y + 3)) / 4 := by
    have : u = y ^ 4 - 1 := by linarith
    rw [this]
    ring
  have hy_sub_le : |y - 1| ≤ |u| := by
    have hfac : y ^ 4 - 1 = (y - 1) * ((y + 1) * (y ^ 2 + 1)) := by ring
    have hu_eq : u = (y - 1) * ((y + 1) * (y ^ 2 + 1)) := by linarith
    rw [hu_eq, abs_mul]
    have hden_ge : 1 ≤ |(y + 1) * (y ^ 2 + 1)| := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg y]
    simpa using mul_le_mul_of_nonneg_left hden_ge (abs_nonneg (y - 1))
  have hy_rem : |y - (1 + u / 4)| ≤ 3 * u ^ 2 := by
    rw [hpoly, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (y - 1)),
      abs_of_nonneg (by positivity : 0 ≤ y ^ 2 + 2 * y + 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h11 : y ^ 2 + 2 * y + 3 ≤ 12 := by nlinarith
    have h1 : (y - 1) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs (y - 1), ← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) hy_sub_le 2
    calc
      (y - 1) ^ 2 * (y ^ 2 + 2 * y + 3) / 4
          ≤ (u ^ 2 * 12) / 4 :=
            div_le_div_of_nonneg_right
              (mul_le_mul h1 h11 (by positivity) (sq_nonneg u)) (by norm_num)
      _ = 3 * u ^ 2 := by ring
  have hinner_le : |@inner ℝ R3 _ x ω| ≤ R := by
    calc
      |@inner ℝ R3 _ x ω| ≤ ‖x‖ * ‖ω‖ := abs_real_inner_le_norm x ω
      _ = R := by rw [hx, hω, mul_one]
  have hu_le : |u| ≤ (5 / R) * η := by
    dsimp [u]
    calc
      |(2 * @inner ℝ R3 _ x ω / R ^ 2) * s + s ^ 2 / R ^ 2|
          ≤ |(2 * @inner ℝ R3 _ x ω / R ^ 2) * s| + |s ^ 2 / R ^ 2| := abs_add_le _ _
      _ = (2 * |@inner ℝ R3 _ x ω| / R ^ 2) * s + s ^ 2 / R ^ 2 := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hR_pos),
            abs_of_nonneg hs_nn, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / R ^ 2)]
      _ ≤ (2 * R / R ^ 2) * (2 * η) + (2 * η) * (R / 2) / R ^ 2 := by
          have ht1 : (2 * |@inner ℝ R3 _ x ω| / R ^ 2) * s ≤ (2 * R / R ^ 2) * (2 * η) := by
            refine mul_le_mul ?_ hs_hi hs_nn (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
          have ht2 : s ^ 2 / R ^ 2 ≤ (2 * η) * (R / 2) / R ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
            have hsR2 : s ≤ R / 2 := by linarith
            calc
              s ^ 2 = s * s := sq s
              _ ≤ (2 * η) * (R / 2) := mul_le_mul hs_hi hsR2 hs_nn (by positivity)
          linarith
      _ = (5 / R) * η := by field_simp [hR0]; ring
  have hs_sub_η : |s - η| ≤ (5 / R) * η ^ 2 := by
    have : s - η = η * (y - 1) := by dsimp [y] at *; linarith [hs_eq]
    rw [this, abs_mul, abs_of_pos hη_pos]
    calc
      η * |y - 1| ≤ η * |u| := mul_le_mul_of_nonneg_left hy_sub_le (le_of_lt hη_pos)
      _ ≤ η * ((5 / R) * η) := mul_le_mul_of_nonneg_left hu_le (le_of_lt hη_pos)
      _ = (5 / R) * η ^ 2 := by ring
  have hdecomp :
      s - (η + (@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η ^ 2) =
        η * (y - (1 + u / 4)) +
          (@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η * (s - η) +
          (η * s ^ 2) / (4 * R ^ 2) := by
    have h1 : η * (y - (1 + u / 4)) = η * y - η - η * u / 4 := by ring
    rw [h1, ← hs_eq]
    dsimp only [u]
    ring
  rw [hdecomp]
  have hp1 : |η * (y - (1 + u / 4))| ≤ (75 / R ^ 2) * η ^ 3 := by
    rw [abs_mul, abs_of_pos hη_pos]
    have hu2 : u ^ 2 ≤ ((5 / R) * η) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    calc
      η * |y - (1 + u / 4)| ≤ η * (3 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hy_rem (le_of_lt hη_pos)
      _ ≤ η * (3 * ((5 / R) * η) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu2 (by norm_num)) (le_of_lt hη_pos)
      _ = (75 / R ^ 2) * η ^ 3 := by ring
  have hp2 : |(@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η * (s - η)| ≤ (5 / (2 * R ^ 2)) * η ^ 3 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * R ^ 2), abs_of_pos hη_pos]
    have h1 : |@inner ℝ R3 _ x ω| / (2 * R ^ 2) ≤ R / (2 * R ^ 2) :=
      div_le_div_of_nonneg_right hinner_le (by positivity)
    calc
      (|@inner ℝ R3 _ x ω| / (2 * R ^ 2)) * η * |s - η|
          ≤ (R / (2 * R ^ 2)) * η * ((5 / R) * η ^ 2) := by
            refine mul_le_mul ?_ hs_sub_η (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt hη_pos)
      _ = (5 / (2 * R ^ 2)) * η ^ 3 := by field_simp [hR0]
  have hp3 : |(η * s ^ 2) / (4 * R ^ 2)| ≤ (1 / R ^ 2) * η ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hs2 : s ^ 2 ≤ 4 * η ^ 2 := by
      calc
        s ^ 2 ≤ (2 * η) ^ 2 := pow_le_pow_left₀ hs_nn hs_hi 2
        _ = 4 * η ^ 2 := by ring
    calc
      (η * s ^ 2) / (4 * R ^ 2) ≤ (η * (4 * η ^ 2)) / (4 * R ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (le_of_lt hη_pos)) (by positivity)
      _ = (1 / R ^ 2) * η ^ 3 := by ring
  calc
    |η * (y - (1 + u / 4)) + (@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η * (s - η) +
        (η * s ^ 2) / (4 * R ^ 2)|
        ≤ |η * (y - (1 + u / 4))| + |(@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η * (s - η)| +
            |(η * s ^ 2) / (4 * R ^ 2)| := by
          linarith [
            abs_add_le
              (η * (y - (1 + u / 4)) + (@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η * (s - η))
              ((η * s ^ 2) / (4 * R ^ 2)),
            abs_add_le
              (η * (y - (1 + u / 4)))
              ((@inner ℝ R3 _ x ω / (2 * R ^ 2)) * η * (s - η))]
    _ ≤ (75 / R ^ 2) * η ^ 3 + (5 / (2 * R ^ 2)) * η ^ 3 + (1 / R ^ 2) * η ^ 3 :=
        add_le_add (add_le_add hp1 hp2) hp3
    _ ≤ (79 / R ^ 2) * η ^ 3 := by
        calc
          (75 / R ^ 2) * η ^ 3 + (5 / (2 * R ^ 2)) * η ^ 3 + (1 / R ^ 2) * η ^ 3
              = (157 / 2 : ℝ) * (η ^ 3 / R ^ 2) := by ring
          _ ≤ 79 * (η ^ 3 / R ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (79 / R ^ 2) * η ^ 3 := by ring

/-- **Integrated Unit-Sphere Fourth-Row Exclusion Discrepancy Bound (the paper)**:
integrating the radial fourth-row exclusion difference `∫_{η}^{s_η(ω)} (4π)^{-4} e^{-4s} s^{-2} ds`
over `ω ∈ S^2 ⊂ ℝ³` under Mathlib's unit-sphere surface measure `volume.toSphere`, the odd-in-`ω`
leading term `(⟨x, ω⟩ / (2 R^2)) η^2 φ(η)` cancels identically by `toSphere_neg_invariant_R3`, and
the remainder is `O_R(η)` (specifically `≤ (1328 π (4π)^{-4} / R^2) η` for `0 < η ≤ min 1 (R / 4)`). -/
theorem fourth_row_exclusion_discrepancy_toSphere_bound_R3
    (x : R3) {R η : ℝ} (hR : 1 ≤ R) (hη_pos : 0 < η) (hη1 : η ≤ 1) (hηR : η ≤ R / 4)
    (hx : ‖x‖ = R)
    (sη : sphere (0 : R3) 1 → ℝ)
    (hsη_meas : Measurable sη)
    (hsη_nn : ∀ ω, 0 ≤ sη ω)
    (hsη_root : ∀ ω : sphere (0 : R3) 1,
      sη ω / Real.sqrt (‖x + (sη ω) • (ω : R3)‖ / R) = η) :
    |(∫ ω : sphere (0 : R3) 1,
        (∫ s in η..(sη ω), Ordered.Curvature.radialFourthIntegrand s)
        ∂(volume : Measure R3).toSphere)| ≤
      (1328 * Real.pi * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
  set σ := (volume : Measure R3).toSphere
  set φ := Ordered.Curvature.radialFourthIntegrand
  have hneg_cont : Continuous (fun ω : sphere (0 : R3) 1 => -ω) :=
    continuous_subtypeVal.neg.subtype_mk _
  let lead : sphere (0 : R3) 1 → ℝ :=
    fun ω => ((@inner ℝ R3 _ x (ω : R3)) / (2 * R ^ 2)) * η ^ 2 * φ η
  have hlead_cont : Continuous lead := by
    dsimp [lead]
    exact (((continuous_const.inner continuous_subtypeVal).div_const _).mul
      continuous_const).mul continuous_const
  have hlead_int : Integrable lead σ :=
    hlead_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlead_zero : (∫ ω, lead ω ∂σ) = 0 := by
    have hmap := toSphere_neg_invariant_R3
    refine Ordered.Curvature.integral_odd_of_neg_invariant σ hneg_cont.measurable hmap
      hlead_cont.aestronglyMeasurable ?_
    intro ω
    dsimp [lead]
    rw [inner_neg_right]
    ring
  have hs_bounds : ∀ ω : sphere (0 : R3) 1, η / 2 ≤ sη ω ∧ sη ω ≤ 2 * η := by
    intro ω
    have hω_norm : ‖(ω : R3)‖ = 1 := by simp
    exact (scaled_chart_exclusion_radius_expansion hR hη_pos hηR (hsη_nn ω) hx hω_norm
      (hsη_root ω)).1
  have hφ_cont_band : ContinuousOn φ (Icc (η / 2) (2 * η)) := by
    unfold φ Ordered.Curvature.radialFourthIntegrand
    refine ContinuousOn.div ?_ (continuousOn_pow 2) ?_
    · exact continuousOn_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    · intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hη_pos) hs.1
      exact ne_of_gt (sq_pos_of_pos hs_pos)
  have hpt : ∀ ω : sphere (0 : R3) 1,
      |(∫ s in η..(sη ω), φ s) - lead ω| ≤ (332 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
    intro ω
    have hω_norm : ‖(ω : R3)‖ = 1 := by simp
    have hexp := scaled_chart_exclusion_radius_expansion hR hη_pos hηR (hsη_nn ω) hx hω_norm
      (hsη_root ω)
    have hs_lo : η / 2 ≤ sη ω := hexp.1.1
    have hs_hi : sη ω ≤ 2 * η := hexp.1.2
    have hrem : |sη ω - (η + (@inner ℝ R3 _ x (ω : R3) / (2 * R ^ 2)) * η ^ 2)| ≤
        (79 / R ^ 2) * η ^ 3 := hexp.2
    have hinner_le : |@inner ℝ R3 _ x (ω : R3)| ≤ R := by
      calc
        |@inner ℝ R3 _ x (ω : R3)| ≤ ‖x‖ * ‖(ω : R3)‖ := abs_real_inner_le_norm _ _
        _ = R := by rw [hx, hω_norm, mul_one]
    have hs_diff : |sη ω - η| ≤ (3 / R) * η ^ 2 := by
      have hq_pos : 0 < ‖x + (sη ω) • (ω : R3)‖ / R := by
        by_contra hnp
        push Not at hnp
        have h0 : ‖x + (sη ω) • (ω : R3)‖ / R = 0 :=
          le_antisymm hnp (div_nonneg (norm_nonneg _) (by linarith))
        have hr := hsη_root ω
        rw [h0, Real.sqrt_zero, div_zero] at hr
        linarith
      set q := ‖x + (sη ω) • (ω : R3)‖ / R
      have hs_eq : sη ω = η * Real.sqrt q := by
        have := (div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hq_pos))).mp (hsη_root ω)
        linarith
      have hR0 : R ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hR)
      have hq2_sub : |q ^ 2 - 1| ≤ (5 / R) * η := by
        have hq2 : q ^ 2 - 1 =
            (2 * @inner ℝ R3 _ x (ω : R3) / R ^ 2) * sη ω + (sη ω) ^ 2 / R ^ 2 := by
          dsimp [q]
          rw [div_pow, norm_add_sq_real, hx, norm_smul, Real.norm_of_nonneg (hsη_nn ω), hω_norm,
            mul_one, inner_smul_right]
          field_simp [hR0]
          ring
        rw [hq2]
        calc
          |(2 * @inner ℝ R3 _ x (ω : R3) / R ^ 2) * sη ω + (sη ω) ^ 2 / R ^ 2|
              ≤ (2 * |@inner ℝ R3 _ x (ω : R3)| / R ^ 2) * sη ω + (sη ω) ^ 2 / R ^ 2 := by
                refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
                · rw [abs_mul, abs_div, abs_mul, abs_of_pos zero_lt_two,
                    abs_of_pos (by positivity : 0 < R ^ 2), abs_of_nonneg (hsη_nn ω)]
                · rw [abs_of_nonneg (by positivity)]
          _ ≤ (2 * R / R ^ 2) * (2 * η) + (2 * η) * (R / 2) / R ^ 2 := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul
                  (div_le_div_of_nonneg_right (by linarith) (sq_nonneg R))
                  hs_hi (hsη_nn ω) (by positivity)
              · refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
                calc
                  (sη ω) ^ 2 = sη ω * sη ω := sq _
                  _ ≤ (2 * η) * (R / 2) :=
                    mul_le_mul hs_hi (by linarith) (hsη_nn ω) (by positivity)
          _ = (5 / R) * η := by field_simp [hR0]; ring
      have hden_ge : (5 / 3 : ℝ) ≤ (Real.sqrt q + 1) * (q + 1) := by
        have hsqrt_ge : 1 / 2 ≤ Real.sqrt q := by
          have : η * (1 / 2) ≤ η * Real.sqrt q := by linarith [hs_lo, hs_eq]
          exact le_of_mul_le_mul_left this hη_pos
        have hq_ge : 1 / 4 ≤ q := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hsqrt_ge 2
          rw [Real.sq_sqrt (le_of_lt hq_pos)] at this
          linarith
        nlinarith
      have hsqrt_sub : |Real.sqrt q - 1| ≤ (3 / R) * η := by
        have hfac : q ^ 2 - 1 = (Real.sqrt q - 1) * ((Real.sqrt q + 1) * (q + 1)) := by
          have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (le_of_lt hq_pos)
          nlinarith
        have hpos_den : 0 ≤ (Real.sqrt q + 1) * (q + 1) := by positivity
        have habs : |q ^ 2 - 1| = |Real.sqrt q - 1| * ((Real.sqrt q + 1) * (q + 1)) := by
          rw [hfac, abs_mul, abs_of_nonneg hpos_den]
        have hle : |Real.sqrt q - 1| * (5 / 3) ≤ (5 / R) * η := by
          calc
            |Real.sqrt q - 1| * (5 / 3)
                ≤ |Real.sqrt q - 1| * ((Real.sqrt q + 1) * (q + 1)) :=
                  mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
            _ = |q ^ 2 - 1| := habs.symm
            _ ≤ (5 / R) * η := hq2_sub
        calc
          |Real.sqrt q - 1| = (3 / 5 : ℝ) * (|Real.sqrt q - 1| * (5 / 3)) := by ring
          _ ≤ (3 / 5 : ℝ) * ((5 / R) * η) := mul_le_mul_of_nonneg_left hle (by norm_num)
          _ = (3 / R) * η := by ring
      have hsub : sη ω - η = η * (Real.sqrt q - 1) := by linarith [hs_eq]
      rw [hsub, abs_mul, abs_of_pos hη_pos]
      calc
        η * |Real.sqrt q - 1| ≤ η * ((3 / R) * η) :=
            mul_le_mul_of_nonneg_left hsqrt_sub (le_of_lt hη_pos)
        _ = (3 / R) * η ^ 2 := by ring
    have huIcc_sub : uIcc η (sη ω) ⊆ Icc (η / 2) (2 * η) := by
      intro s hs
      rw [mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hint_φ : IntervalIntegrable φ volume η (sη ω) :=
      (hφ_cont_band.mono huIcc_sub).intervalIntegrable
    have hint_const : IntervalIntegrable (fun _ : ℝ => φ η) volume η (sη ω) :=
      intervalIntegrable_const
    have hsplit_int :
        (∫ s in η..(sη ω), φ s) - lead ω =
          (∫ s in η..(sη ω), (φ s - φ η)) +
            (sη ω - (η + (@inner ℝ R3 _ x (ω : R3) / (2 * R ^ 2)) * η ^ 2)) * φ η := by
      have h1 :
          (∫ s in η..(sη ω), φ s) =
            (∫ s in η..(sη ω), (φ s - φ η)) + (sη ω - η) * φ η := by
        rw [intervalIntegral.integral_sub hint_φ hint_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [h1]
      dsimp [lead]
      ring
    rw [hsplit_int]
    have hvar_le :
        |∫ s in η..(sη ω), (φ s - φ η)| ≤ (252 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
      have hC_bound : ∀ s ∈ uIoc η (sη ω),
          ‖φ s - φ η‖ ≤ 28 * (4 * Real.pi)⁻¹ ^ 4 * |sη ω - η| / η ^ 3 := by
        intro s hs
        rw [Real.norm_eq_abs]
        have hs_uIcc : s ∈ uIcc η (sη ω) := uIoc_subset_uIcc hs
        have hs_in : η / 2 ≤ s ∧ s ≤ 2 * η := huIcc_sub hs_uIcc
        have hs_dist : |s - η| ≤ |sη ω - η| := by
          rw [mem_uIcc] at hs_uIcc
          rcases hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
        calc
          |φ s - φ η|
              ≤ 28 * (4 * Real.pi)⁻¹ ^ 4 * |s - η| / η ^ 3 :=
                Ordered.Curvature.radialFourthIntegrand_band_variation_bound
                  hη_pos hη1 hs_in.1 hs_in.2
          _ ≤ 28 * (4 * Real.pi)⁻¹ ^ 4 * |sη ω - η| / η ^ 3 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hs_dist (by positivity))
                (pow_nonneg (le_of_lt hη_pos) 3)
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hC_bound
      rw [Real.norm_eq_abs] at hint_norm
      have hη0 : η ≠ 0 := ne_of_gt hη_pos
      calc
        |∫ s in η..(sη ω), (φ s - φ η)|
            ≤ (28 * (4 * Real.pi)⁻¹ ^ 4 * |sη ω - η| / η ^ 3) * |sη ω - η| := hint_norm
        _ = (28 * (4 * Real.pi)⁻¹ ^ 4 / η ^ 3) * |sη ω - η| ^ 2 := by ring
        _ ≤ (28 * (4 * Real.pi)⁻¹ ^ 4 / η ^ 3) * ((3 / R) * η ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) hs_diff 2) (by positivity)
        _ = (252 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
            field_simp [hη0]
            norm_num
    have hφη_le : |φ η| ≤ (4 * Real.pi)⁻¹ ^ 4 / η ^ 2 := by
      unfold φ Ordered.Curvature.radialFourthIntegrand
      rw [abs_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-4 * η) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        (4 * Real.pi)⁻¹ ^ 4 * Real.exp (-4 * η) / η ^ 2
            ≤ (4 * Real.pi)⁻¹ ^ 4 * 1 / η ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (sq_nonneg η)
        _ = (4 * Real.pi)⁻¹ ^ 4 / η ^ 2 := by ring
    have hrem_le :
        |(sη ω - (η + (@inner ℝ R3 _ x (ω : R3) / (2 * R ^ 2)) * η ^ 2)) * φ η| ≤
          (79 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
      rw [abs_mul]
      have hη0 : η ≠ 0 := ne_of_gt hη_pos
      calc
        |sη ω - (η + (@inner ℝ R3 _ x (ω : R3) / (2 * R ^ 2)) * η ^ 2)| * |φ η|
            ≤ ((79 / R ^ 2) * η ^ 3) * ((4 * Real.pi)⁻¹ ^ 4 / η ^ 2) :=
              mul_le_mul hrem hφη_le (abs_nonneg _) (by positivity)
        _ = (79 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
            field_simp [hη0]
    calc
      |(∫ s in η..(sη ω), (φ s - φ η)) +
          (sη ω - (η + (@inner ℝ R3 _ x (ω : R3) / (2 * R ^ 2)) * η ^ 2)) * φ η|
          ≤ |∫ s in η..(sη ω), (φ s - φ η)| +
              |(sη ω - (η + (@inner ℝ R3 _ x (ω : R3) / (2 * R ^ 2)) * η ^ 2)) * φ η| :=
            abs_add_le _ _
      _ ≤ (252 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η +
            (79 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := add_le_add hvar_le hrem_le
      _ = 331 * ((4 * Real.pi)⁻¹ ^ 4 / R ^ 2 * η) := by ring
      _ ≤ 332 * ((4 * Real.pi)⁻¹ ^ 4 / R ^ 2 * η) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (332 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by ring
  -- Measurability and integrability of `ω ↦ ∫ s in η..(sη ω), φ s` on the finite-measure sphere:
  let Φ : ℝ → ℝ := fun u => ∫ s in η..u, φ s
  have hΦ_cont : ContinuousOn Φ (Icc (η / 2) (2 * η)) := by
    refine Metric.continuousOn_iff.mpr ?_
    intro u hu ε hε
    set Mφ := 4 * (4 * Real.pi)⁻¹ ^ 4 / η ^ 2
    have hMφ_pos : 0 < Mφ := by dsimp [Mφ]; positivity
    refine ⟨ε / Mφ, div_pos hε hMφ_pos, fun v hv huv => ?_⟩
    rw [Real.dist_eq] at huv ⊢
    have hη_mem : η ∈ Icc (η / 2) (2 * η) := ⟨by linarith, by linarith⟩
    have hu_sub : uIcc η u ⊆ Icc (η / 2) (2 * η) :=
      uIcc_subset_Icc ⟨hη_mem.1, hη_mem.2⟩ hu
    have hv_sub : uIcc η v ⊆ Icc (η / 2) (2 * η) :=
      uIcc_subset_Icc ⟨hη_mem.1, hη_mem.2⟩ hv
    have huv_sub : uIcc v u ⊆ Icc (η / 2) (2 * η) :=
      uIcc_subset_Icc hv hu
    have hi1 : IntervalIntegrable φ volume η v := (hφ_cont_band.mono hv_sub).intervalIntegrable
    have hi2 : IntervalIntegrable φ volume v u := (hφ_cont_band.mono huv_sub).intervalIntegrable
    have hadj : Φ u - Φ v = ∫ s in v..u, φ s := by
      dsimp [Φ]
      have h := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      linarith
    rw [abs_sub_comm, hadj]
    have hbound : ∀ s ∈ uIoc v u, ‖φ s‖ ≤ Mφ := by
      intro s hs
      have hs_band : s ∈ Icc (η / 2) (2 * η) := huv_sub (uIoc_subset_uIcc hs)
      unfold φ Ordered.Curvature.radialFourthIntegrand
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp [Mφ]
      have hexp1 : Real.exp (-4 * s) ≤ 1 := by
        rw [← Real.exp_zero]
        have : 0 ≤ s := le_trans (le_of_lt (half_pos hη_pos)) hs_band.1
        exact Real.exp_le_exp.mpr (by linarith)
      have hs2_ge : (η / 2) ^ 2 ≤ s ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (half_pos hη_pos)) hs_band.1 2
      calc
        (4 * Real.pi)⁻¹ ^ 4 * Real.exp (-4 * s) / s ^ 2
            ≤ (4 * Real.pi)⁻¹ ^ 4 * 1 / (η / 2) ^ 2 := by
              refine le_trans
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (sq_nonneg s)) ?_
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs2_ge
        _ = 4 * (4 * Real.pi)⁻¹ ^ 4 / η ^ 2 := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hle
    rw [abs_sub_comm] at huv
    calc
      |∫ s in v..u, φ s| ≤ Mφ * |u - v| := hle
      _ < Mφ * (ε / Mφ) := mul_lt_mul_of_pos_left huv hMφ_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hMφ_pos)
  let sη_sub : sphere (0 : R3) 1 → Icc (η / 2) (2 * η) := fun ω => ⟨sη ω, hs_bounds ω⟩
  have hsη_sub_meas : Measurable sη_sub := hsη_meas.subtype_mk
  have hΦs_meas : Measurable (fun ω => Φ (sη ω)) :=
    (hΦ_cont.domRestrict.measurable).comp hsη_sub_meas
  have hdiff_int : Integrable (fun ω => Φ (sη ω) - lead ω) σ := by
    refine Integrable.mono' (integrable_const ((332 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η))
      (hΦs_meas.sub hlead_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hpt ω
  have hΦs_int : Integrable (fun ω => Φ (sη ω)) σ :=
    (hdiff_int.add hlead_int).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)
  have heq : (∫ ω, Φ (sη ω) ∂σ) = ∫ ω, (Φ (sη ω) - lead ω) ∂σ := by
    rw [integral_sub hΦs_int hlead_int, hlead_zero, sub_zero]
  change |∫ ω, Φ (sη ω) ∂σ| ≤ _
  rw [heq]
  calc
    |∫ ω, (Φ (sη ω) - lead ω) ∂σ|
        ≤ ∫ ω, |Φ (sη ω) - lead ω| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : sphere (0 : R3) 1, ((332 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η) ∂σ :=
        integral_mono hdiff_int.abs (integrable_const _) hpt
    _ = σ.real univ * ((332 * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η) := by
        rw [integral_const, smul_eq_mul]
    _ = (1328 * Real.pi * (4 * Real.pi)⁻¹ ^ 4 / R ^ 2) * η := by
        rw [toSphere_real_univ_R3]
        ring

end Ordered.Singular

end
