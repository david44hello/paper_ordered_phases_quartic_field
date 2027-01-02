-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Ordered.Proofs.FinitePartsLog
public import Ordered.Proofs.FinitePartsCylinder
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Std.Tactic.BVDecide.Normalize.Prop

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Pointwise ENNReal

/-- Axis decomposition `ℝ^3 ≃ᵐ ℝ × ℝ^2` splitting the `0`-th coordinate from the remaining plane. -/
def splitE3 : E3 ≃ᵐ (ℝ × E2) :=
  ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).toMeasurableEquiv.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv)

theorem splitE3_fst (v : E3) : (splitE3 v).1 = v.ofLp 0 :=
  rfl

theorem splitE3_snd_apply (v : E3) (j : Fin 2) : ((splitE3 v).2).ofLp j = v.ofLp j.succ :=
  rfl

theorem norm_sq_eq_splitE3 (v : E3) :
    ‖v‖ ^ 2 = (splitE3 v).1 ^ 2 + ‖(splitE3 v).2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two,
    splitE3_fst, splitE3_snd_apply, splitE3_snd_apply]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Real.norm_eq_abs, sq_abs]
  ring

theorem measurePreserving_splitE3 :
    MeasurePreserving splitE3 (volume : Measure E3) ((volume : Measure ℝ).prod (volume : Measure E2)) := by
  dsimp [splitE3]
  have h1 : MeasurePreserving (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).toMeasurableEquiv
      (volume : Measure E3) volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.toMeasurableEquiv)
      (volume.prod volume) ((volume : Measure ℝ).prod (volume : Measure E2)) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact h3.comp (h2.comp h1)

theorem volume_ball_E2 {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E2) (Metric.ball (0 : E2) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hdim : Module.finrank ℝ E2 = 2 * 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [InnerProductSpace.volume_ball_of_dim_even hdim (0 : E2) r, finrank_euclideanSpace_fin]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 2)]
  ring_nf

theorem volume_closedBall_E2 {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure E2) (Metric.closedBall (0 : E2) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [addHaar_closedBall_eq_addHaar_ball, volume_ball_E2 hr]

/-- Polar cap area on `S_1^2`: `σ_1 {ω | s ≤ ω_0} = 2 π (1 - s)` for `0 < s < 1`. -/
theorem unitSphereMeasure_cap_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    unitSphereMeasure {ω : UnitSphere3 | s ≤ (ω : E3).ofLp 0} =
      ENNReal.ofReal (2 * Real.pi * (1 - s)) := by
  let S : Set UnitSphere3 := {ω : UnitSphere3 | s ≤ (ω : E3).ofLp 0}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const ((PiLp.continuous_ofLp 2 _).measurable.comp
      measurable_subtypeVal |> fun hm => (measurable_pi_apply (0 : Fin 3)).comp hm)
  unfold unitSphereMeasure
  rw [Measure.toSphere_apply' _ hS_meas, finrank_euclideanSpace_fin]
  let K : Set E3 := Ioo (0 : ℝ) 1 • ((↑) '' S)
  have hK_char : K = {v : E3 | ‖v‖ < 1 ∧ s * ‖v‖ ≤ v.ofLp 0 ∧ 0 < v.ofLp 0} := by
    ext v
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨ω, hωS, rfl⟩, rfl⟩
      have hnorm : ‖r • (ω : E3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
      have hv0 : (r • (ω : E3)).ofLp 0 = r * (ω : E3).ofLp 0 := rfl
      change s ≤ (ω : E3).ofLp 0 at hωS
      refine ⟨by linarith, ?_, ?_⟩
      · rw [hnorm, hv0]; nlinarith [hr0.le, hωS]
      · rw [hv0]; exact mul_pos hr0 (lt_of_lt_of_le hs0 hωS)
    · rintro ⟨hv1, hsv, hv0⟩
      have hnorm_pos : 0 < ‖v‖ := by
        by_contra h
        have hvz : v = 0 := norm_le_zero_iff.mp (not_lt.mp h)
        subst hvz
        simp at hv0
      refine ⟨‖v‖, ⟨hnorm_pos, hv1⟩, ‖v‖⁻¹ • v, ?_, smul_inv_smul₀ hnorm_pos.ne' v⟩
      refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_, rfl⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      · change s ≤ ‖v‖⁻¹ * v.ofLp 0
        exact (le_inv_mul_iff₀ hnorm_pos).mpr (by linarith)
  let Q : Set (ℝ × E2) :=
    {p : ℝ × E2 | p.1 ∈ Ioo (0 : ℝ) 1 ∧
      p.2 ∈ Metric.ball (0 : E2) (Real.sqrt (1 - p.1 ^ 2)) ∩
        Metric.closedBall (0 : E2) (Real.sqrt (1 - s ^ 2) / s * p.1)}
  have hQ_meas : MeasurableSet Q := by
    have hm1 : MeasurableSet {p : ℝ × E2 | p.1 ∈ Ioo (0 : ℝ) 1} :=
      measurable_fst measurableSet_Ioo
    have hm2 : MeasurableSet {p : ℝ × E2 | ‖p.2‖ < Real.sqrt (1 - p.1 ^ 2)} :=
      measurableSet_lt measurable_snd.norm (by fun_prop)
    have hm3 : MeasurableSet {p : ℝ × E2 | ‖p.2‖ ≤ Real.sqrt (1 - s ^ 2) / s * p.1} :=
      measurableSet_le measurable_snd.norm (by fun_prop)
    convert hm1.inter (hm2.inter hm3) using 1
    ext ⟨t, w⟩
    simp [Q, Metric.mem_ball, Metric.mem_closedBall]
  have hpre : splitE3 ⁻¹' Q = K := by
    rw [hK_char]
    ext v
    have hnsq := norm_sq_eq_splitE3 v
    set t := (splitE3 v).1
    set w := (splitE3 v).2
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
    simp only [mem_preimage, Q, mem_ofPred_eq, mem_Ioo, mem_inter_iff, Metric.mem_ball,
      Metric.mem_closedBall, dist_zero_right, ← splitE3_fst v]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hw1, hw2⟩
      change 0 < t at ht0
      change t < 1 at ht1
      change ‖w‖ < Real.sqrt (1 - t ^ 2) at hw1
      change ‖w‖ ≤ Real.sqrt (1 - s ^ 2) / s * t at hw2
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
      have hw1_sq : ‖w‖ ^ 2 < 1 - t ^ 2 := by
        have h : ‖w‖ ^ 2 < (Real.sqrt (1 - t ^ 2)) ^ 2 := by nlinarith [hw1, norm_nonneg w]
        rwa [Real.sq_sqrt h1t] at h
      have hw2_sq : ‖w‖ ^ 2 ≤ (1 - s ^ 2) / s ^ 2 * t ^ 2 := by
        have h : ‖w‖ ^ 2 ≤ (Real.sqrt (1 - s ^ 2) / s * t) ^ 2 := by nlinarith [hw2, norm_nonneg w]
        have hsq : (Real.sqrt (1 - s ^ 2) / s * t) ^ 2 = (1 - s ^ 2) / s ^ 2 * t ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt h1s]
        rwa [hsq] at h
      have hnorm_lt : ‖v‖ < 1 := by
        have hsq : ‖v‖ ^ 2 < 1 ^ 2 := by linarith
        nlinarith [norm_nonneg v]
      have hsv : s * ‖v‖ ≤ t := by
        have hsq : (s * ‖v‖) ^ 2 ≤ t ^ 2 := by
          rw [mul_pow, hnsq]
          have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
          have hmul := mul_le_mul_of_nonneg_left hw2_sq (by positivity : 0 ≤ s ^ 2)
          have hrhs : s ^ 2 * ((1 - s ^ 2) / s ^ 2 * t ^ 2) = (1 - s ^ 2) * t ^ 2 := by
            field_simp [hs2_ne]
          linarith
        nlinarith [mul_nonneg hs0.le (norm_nonneg v)]
      exact ⟨hnorm_lt, hsv, ht0⟩
    · rintro ⟨hv1, hsv, ht0⟩
      have hsq1 : t ^ 2 + ‖w‖ ^ 2 < 1 := by
        rw [← hnsq]
        nlinarith [norm_nonneg v]
      have ht1 : t < 1 := by nlinarith [sq_nonneg ‖w‖]
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
      have hw1 : ‖w‖ < Real.sqrt (1 - t ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg w)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hw2 : ‖w‖ ≤ Real.sqrt (1 - s ^ 2) / s * t := by
        have hsq_sv : s ^ 2 * (t ^ 2 + ‖w‖ ^ 2) ≤ t ^ 2 := by
          rw [← hnsq, ← mul_pow]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg hs0.le (norm_nonneg v)), abs_of_pos ht0]
            exact hsv)
        have hw_sq : ‖w‖ ^ 2 ≤ (Real.sqrt (1 - s ^ 2) / s * t) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt h1s]
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs0)]
          linarith
        have hr_nn : 0 ≤ Real.sqrt (1 - s ^ 2) / s * t := by positivity
        nlinarith [norm_nonneg w]
      exact ⟨⟨ht0, ht1⟩, hw1, hw2⟩
  have hvolK : (volume : Measure E3) K = ((volume : Measure ℝ).prod (volume : Measure E2)) Q := by
    rw [← hpre, measurePreserving_splitE3.measure_preimage hQ_meas.nullMeasurableSet]
  rw [hvolK, Measure.prod_apply hQ_meas]
  let g : ℝ → ℝ := fun t =>
    if t ∈ Ioo (0 : ℝ) s then Real.pi * ((1 - s ^ 2) / s ^ 2 * t ^ 2)
    else if t ∈ Ico s 1 then Real.pi * (1 - t ^ 2)
    else 0
  have hslice : ∀ t : ℝ,
      (volume : Measure E2) (Prod.mk t ⁻¹' Q) = ENNReal.ofReal (g t) := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
      have hset : Prod.mk t ⁻¹' Q =
          Metric.ball (0 : E2) (Real.sqrt (1 - t ^ 2)) ∩
            Metric.closedBall (0 : E2) (Real.sqrt (1 - s ^ 2) / s * t) := by
        ext w; simp [Q, ht0, ht1]
      rw [hset]
      by_cases hts : t < s
      · have hsub :
            Metric.closedBall (0 : E2) (Real.sqrt (1 - s ^ 2) / s * t) ⊆
              Metric.ball (0 : E2) (Real.sqrt (1 - t ^ 2)) := by
          intro w hw
          rw [Metric.mem_closedBall, dist_zero_right] at hw
          rw [Metric.mem_ball, dist_zero_right]
          have hlt_r : Real.sqrt (1 - s ^ 2) / s * t < Real.sqrt (1 - t ^ 2) := by
            have hsq_lt : (Real.sqrt (1 - s ^ 2) / s * t) ^ 2 < (Real.sqrt (1 - t ^ 2)) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt h1s, Real.sq_sqrt h1t]
              rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hs0)]
              nlinarith
            nlinarith [Real.sqrt_nonneg (1 - t ^ 2),
              show 0 ≤ Real.sqrt (1 - s ^ 2) / s * t by positivity]
          exact lt_of_le_of_lt hw hlt_r
        rw [inter_eq_right.mpr hsub, volume_closedBall_E2 (by positivity)]
        have hmem : t ∈ Ioo (0 : ℝ) s := ⟨ht0, hts⟩
        simp only [g, hmem, ↓reduceIte]
        congr 2
        rw [mul_pow, div_pow, Real.sq_sqrt h1s]
      · have hst : s ≤ t := not_lt.mp hts
        have hsub :
            Metric.ball (0 : E2) (Real.sqrt (1 - t ^ 2)) ⊆
              Metric.closedBall (0 : E2) (Real.sqrt (1 - s ^ 2) / s * t) := by
          intro w hw
          rw [Metric.mem_ball, dist_zero_right] at hw
          rw [Metric.mem_closedBall, dist_zero_right]
          have hle_r : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - s ^ 2) / s * t := by
            have hsq_le : (Real.sqrt (1 - t ^ 2)) ^ 2 ≤ (Real.sqrt (1 - s ^ 2) / s * t) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt h1s, Real.sq_sqrt h1t]
              rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs0)]
              nlinarith
            nlinarith [Real.sqrt_nonneg (1 - t ^ 2),
              show 0 ≤ Real.sqrt (1 - s ^ 2) / s * t by positivity]
          exact hw.le.trans hle_r
        rw [inter_eq_left.mpr hsub, volume_ball_E2 (Real.sqrt_nonneg _), Real.sq_sqrt h1t]
        have hnmem : t ∉ Ioo (0 : ℝ) s := fun h => not_lt.mpr hst h.2
        have hmem2 : t ∈ Ico s 1 := ⟨hst, ht1⟩
        simp only [g, hnmem, hmem2, ↓reduceIte]
    · have hemp : Prod.mk t ⁻¹' Q = ∅ := by
        ext w
        simp only [mem_preimage, Q, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩
        exact ht h1
      have hn1 : t ∉ Ioo (0 : ℝ) s := fun h => ht ⟨h.1, h.2.trans hs1⟩
      have hn2 : t ∉ Ico s 1 := fun h => ht ⟨lt_of_lt_of_le hs0 h.1, h.2⟩
      rw [hemp, measure_empty]
      simp only [g, hn1, hn2, ↓reduceIte, ENNReal.ofReal_zero]
  simp_rw [hslice]
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    dsimp [g]
    split_ifs with h1 h2
    · have : 0 ≤ 1 - s ^ 2 := by nlinarith
      positivity
    · have : 0 ≤ 1 - t ^ 2 := by nlinarith [h2.1, h2.2, hs0]
      positivity
    · exact le_rfl
  have hg1_int : IntegrableOn (fun t : ℝ => Real.pi * ((1 - s ^ 2) / s ^ 2 * t ^ 2)) (Ioo 0 s) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hg2_int : IntegrableOn (fun t : ℝ => Real.pi * (1 - t ^ 2)) (Ico s 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
  have hg_eq : ∀ t : ℝ, g t =
      (Ioo (0 : ℝ) s).indicator (fun t => Real.pi * ((1 - s ^ 2) / s ^ 2 * t ^ 2)) t +
      (Ico s 1).indicator (fun t => Real.pi * (1 - t ^ 2)) t := by
    intro t
    dsimp [g]
    by_cases h1 : t ∈ Ioo (0 : ℝ) s
    · have h2 : t ∉ Ico s 1 := fun h => not_lt.mpr h.1 h1.2
      simp [h1, h2]
    · by_cases h2 : t ∈ Ico s 1
      · simp [h1, h2]
      · simp [h1, h2]
  have hg_int : Integrable g := by
    have hfun : g = fun t =>
        (Ioo (0 : ℝ) s).indicator (fun t => Real.pi * ((1 - s ^ 2) / s ^ 2 * t ^ 2)) t +
        (Ico s 1).indicator (fun t => Real.pi * (1 - t ^ 2)) t := funext hg_eq
    rw [hfun]
    exact (integrable_indicator_iff measurableSet_Ioo |>.mpr hg1_int).add
      (integrable_indicator_iff measurableSet_Ico |>.mpr hg2_int)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)]
  have hint_val : (∫ t : ℝ, g t) = 2 * Real.pi / 3 * (1 - s) := by
    simp_rw [hg_eq]
    rw [integral_add (integrable_indicator_iff measurableSet_Ioo |>.mpr hg1_int)
      (integrable_indicator_iff measurableSet_Ico |>.mpr hg2_int),
      integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ico,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0.le,
      Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs1.le]
    have hi1 : (∫ t in (0 : ℝ)..s, Real.pi * ((1 - s ^ 2) / s ^ 2 * t ^ 2)) =
        Real.pi * ((1 - s ^ 2) / s ^ 2) * (s ^ 3 / 3) := by
      have hrew : (fun t : ℝ => Real.pi * ((1 - s ^ 2) / s ^ 2 * t ^ 2)) =
          fun t : ℝ => (Real.pi * ((1 - s ^ 2) / s ^ 2)) * t ^ 2 := by ext t; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hi2 : (∫ t in s..(1 : ℝ), Real.pi * (1 - t ^ 2)) =
        Real.pi * ((1 - s) - (1 - s ^ 3) / 3) := by
      have hsub : (∫ t in s..(1 : ℝ), (1 - t ^ 2)) =
          (∫ _ in s..(1 : ℝ), (1 : ℝ)) - ∫ t in s..(1 : ℝ), t ^ 2 :=
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_pow 2).intervalIntegrable s 1)
      rw [intervalIntegral.integral_const_mul, hsub, intervalIntegral.integral_const,
        integral_pow]
      simp [smul_eq_mul]
      ring
    rw [hi1, hi2]
    field_simp [hs0.ne']
    ring
  rw [hint_val]
  have h3 : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

theorem unitSphereMeasure_ioi_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    unitSphereMeasure {ω : UnitSphere3 | u < (ω : E3).ofLp 0} =
      ENNReal.ofReal (2 * Real.pi * (1 - u)) := by
  let seq : ℕ → ℝ := fun n => u + (1 - u) / ((n : ℝ) + 2)
  have hseq_bounds : ∀ n : ℕ, 0 < seq n ∧ seq n < 1 := by
    intro n
    dsimp [seq]
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (1 - u) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hlt : (1 - u) / ((n : ℝ) + 2) < 1 - u := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  let A : ℕ → Set UnitSphere3 := fun n => {ω : UnitSphere3 | seq n ≤ (ω : E3).ofLp 0}
  have hmono : Monotone A := by
    intro m n hmn ω hω
    change seq n ≤ (ω : E3).ofLp 0
    have hseq_anti : seq n ≤ seq m := by
      dsimp [seq]
      gcongr
    exact hseq_anti.trans hω
  have hiUnion : (⋃ n : ℕ, A n) = {ω : UnitSphere3 | u < (ω : E3).ofLp 0} := by
    ext ω
    simp only [mem_iUnion, A, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : 0 < (1 - u) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      dsimp [seq] at hn
      linarith
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 - u) / ((ω : E3).ofLp 0 - u))
      refine ⟨n, ?_⟩
      dsimp [seq]
      have hdiff : 0 < (ω : E3).ofLp 0 - u := by linarith
      have hn' : (1 - u) / ((ω : E3).ofLp 0 - u) < (n : ℝ) + 2 := by linarith
      have hdiv : (1 - u) / ((n : ℝ) + 2) < (ω : E3).ofLp 0 - u :=
        (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hdiff).mp hn' |> fun h => by linarith)
      linarith
  have ht1 : Tendsto (unitSphereMeasure ∘ A) atTop
      (𝓝 (unitSphereMeasure {ω : UnitSphere3 | u < (ω : E3).ofLp 0})) := by
    rw [← hiUnion]
    exact tendsto_measure_iUnion_atTop hmono
  have hval : unitSphereMeasure ∘ A =
      fun n : ℕ => ENNReal.ofReal (2 * Real.pi * (1 - seq n)) :=
    funext fun n => unitSphereMeasure_cap_pos (hseq_bounds n).1 (hseq_bounds n).2
  have ht2 : Tendsto (unitSphereMeasure ∘ A) atTop
      (𝓝 (ENNReal.ofReal (2 * Real.pi * (1 - u)))) := by
    rw [hval]
    refine (ENNReal.continuous_ofReal.tendsto (2 * Real.pi * (1 - u))).comp ?_
    have hinv : Tendsto (fun n : ℕ => (1 - u) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_t : Tendsto seq atTop (𝓝 u) := by
      have h := tendsto_const_nhds (x := u).add hinv
      rw [add_zero] at h
      exact h
    have hlin : Tendsto (fun n : ℕ => 2 * Real.pi * (1 - seq n)) atTop
        (𝓝 (2 * Real.pi * (1 - u))) :=
      (tendsto_const_nhds.sub hseq_t).const_mul (2 * Real.pi)
    exact hlin
  exact tendsto_nhds_unique ht1 ht2

/-- Archimedes' hat-box theorem on `S_1^2`: the pushforward of `σ_1` by any coordinate `ω_0` is
`2 π` times Lebesgue measure on `[-1, 1]`. -/
theorem map_coord0_unitSphereMeasure :
    unitSphereMeasure.map (fun ω : UnitSphere3 => (ω : E3).ofLp 0) =
      (ENNReal.ofReal (2 * Real.pi)) • (volume.restrict (Icc (-1 : ℝ) 1)) := by
  have hmeas_c0 : Measurable fun ω : UnitSphere3 => (ω : E3).ofLp 0 :=
    (measurable_pi_apply (0 : Fin 3)).comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_subtypeVal)
  apply Measure.ext_of_Ici
  intro s
  rw [Measure.map_apply hmeas_c0 measurableSet_Ici, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ici]
  have hcoord_bounds : ∀ ω : UnitSphere3, -1 ≤ (ω : E3).ofLp 0 ∧ (ω : E3).ofLp 0 ≤ 1 := by
    intro ω
    have hnsq := norm_sq_eq_splitE3 (ω : E3)
    rw [mem_sphere_zero_iff_norm.mp ω.2, splitE3_fst] at hnsq
    have hsq : ((ω : E3).ofLp 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖(splitE3 (ω : E3)).2‖]
    exact ⟨by nlinarith, by nlinarith⟩
  by_cases hs_gt1 : 1 < s
  · have hemp1 : (fun ω : UnitSphere3 => (ω : E3).ofLp 0) ⁻¹' Ici s = ∅ := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_empty_iff_false, iff_false]
      linarith [(hcoord_bounds ω).2]
    have hemp2 : Ici s ∩ Icc (-1 : ℝ) 1 = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith
    simp [hemp1, hemp2]
  push Not at hs_gt1
  by_cases hs_le_neg1 : s ≤ -1
  · have huniv : (fun ω : UnitSphere3 => (ω : E3).ofLp 0) ⁻¹' Ici s = univ := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      linarith [(hcoord_bounds ω).1]
    have hinter : Ici s ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 :=
      inter_eq_right.mpr fun t ht => le_trans hs_le_neg1 ht.1
    rw [huniv, hinter, Real.volume_Icc, unitSphereMeasure_univ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  push Not at hs_le_neg1
  have hinter : Ici s ∩ Icc (-1 : ℝ) 1 = Icc s 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩
  rw [hinter, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  rcases lt_trichotomy s 1 with hs_lt1 | rfl | hs_gt
  · rcases lt_or_ge 0 s with hs_pos | hs_nonpos
    · exact unitSphereMeasure_cap_pos hs_pos hs_lt1
    · -- Case `-1 < s ≤ 0`: complement of `{ω | ω_0 < s}` using reflection `ω ↦ -ω`
      let L : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
      have hcompl :
          ((fun ω : UnitSphere3 => (ω : E3).ofLp 0) ⁻¹' Ici s) =
            {ω : UnitSphere3 | (ω : E3).ofLp 0 < s}ᶜ := by
        ext ω; simp
      have hlt_meas : MeasurableSet {ω : UnitSphere3 | (ω : E3).ofLp 0 < s} :=
        measurableSet_lt hmeas_c0 measurable_const
      have hrefl :
          {ω : UnitSphere3 | (ω : E3).ofLp 0 < s} =
            (linearIsometrySphereEquiv 1 L) ⁻¹' {ω : UnitSphere3 | -s < (ω : E3).ofLp 0} := by
        ext ω
        have hLapp : (L (ω : E3)).ofLp 0 = -((ω : E3).ofLp 0) := rfl
        change (ω : E3).ofLp 0 < s ↔ -s < (L (ω : E3)).ofLp 0
        rw [hLapp]
        constructor <;> intro h <;> linarith
      have hsub_val :
          unitSphereMeasure {ω : UnitSphere3 | (ω : E3).ofLp 0 < s} =
            ENNReal.ofReal (2 * Real.pi * (1 + s)) := by
        rw [hrefl,
          (measurePreserving_unitSphereEquiv L).measure_preimage_emb
            (linearIsometrySphereEquiv 1 L).measurableEmbedding,
          unitSphereMeasure_ioi_nonneg (by linarith) (by linarith)]
        congr 1; ring
      have hpos_sub : 0 ≤ 2 * Real.pi * (1 + s) :=
        mul_nonneg (by positivity) (by linarith)
      rw [hcompl, measure_compl hlt_meas (measure_ne_top _ _), unitSphereMeasure_univ, hsub_val,
        ← ENNReal.ofReal_sub _ hpos_sub]
      congr 1; ring
  · -- Case `s = 1`: upper bound by `s_n = 1 - 1 / (n + 2) → 1`
    simp only [sub_self, mul_zero, ENNReal.ofReal_zero]
    apply nonpos_iff_eq_zero.mp
    have ha_t :
        Tendsto (fun _ : ℕ => unitSphereMeasure ((fun ω : UnitSphere3 => (ω : E3).ofLp 0) ⁻¹' Ici 1))
          atTop (𝓝 (unitSphereMeasure ((fun ω : UnitSphere3 => (ω : E3).ofLp 0) ⁻¹' Ici 1))) :=
      tendsto_const_nhds
    have hf_t :
        Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.pi * (1 - (1 - 1 / ((n : ℝ) + 2)))))
          atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlin : Tendsto (fun n : ℕ => 2 * Real.pi * (1 - (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
        have hmul := hinv.const_mul (2 * Real.pi)
        rw [mul_zero] at hmul
        have hfun : (fun n : ℕ => 2 * Real.pi * (1 - (1 - 1 / ((n : ℝ) + 2)))) =
            fun n : ℕ => 2 * Real.pi * (1 / ((n : ℝ) + 2)) := by
          ext n; ring
        rwa [hfun]
      have hof : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      rw [← hof]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hlin
    refine le_of_tendsto_of_tendsto' ha_t hf_t fun n => ?_
    have hn0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hn1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [← unitSphereMeasure_cap_pos hn0 hn1]
    refine measure_mono fun (ω : UnitSphere3) hω => ?_
    change 1 ≤ (ω : E3).ofLp 0 at hω
    change 1 - 1 / ((n : ℝ) + 2) ≤ (ω : E3).ofLp 0
    linarith
  · linarith

/-- Rotation-covariant Archimedes' hat-box theorem on `S_1^2` along any unit axis `e ∈ S_1^2`. -/
theorem map_inner_unitSphereMeasure (e : UnitSphere3) :
    unitSphereMeasure.map (fun ω : UnitSphere3 => inner ℝ (e : E3) (ω : E3)) =
      (ENNReal.ofReal (2 * Real.pi)) • (volume.restrict (Icc (-1 : ℝ) 1)) := by
  let e₀ : E3 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he_norm : ‖(e : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  let L : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((e : E3) - e₀))ᗮ.reflection
  have hLe : L (e : E3) = e₀ := Submodule.reflection_sub (he_norm.trans he₀_norm.symm)
  have hcomp :
      (fun ω : UnitSphere3 => inner ℝ (e : E3) (ω : E3)) =
        (fun u : UnitSphere3 => (u : E3).ofLp 0) ∘ (linearIsometrySphereEquiv 1 L) := by
    ext ω
    dsimp [linearIsometrySphereEquiv]
    rw [← L.inner_map_map (e : E3) (ω : E3), hLe]
    simp [e₀, PiLp.inner_apply]
  have hmeas_c0 : Measurable fun u : UnitSphere3 => (u : E3).ofLp 0 :=
    (measurable_pi_apply (0 : Fin 3)).comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_subtypeVal)
  rw [hcomp, ← Measure.map_map hmeas_c0 (linearIsometrySphereEquiv 1 L).measurable,
    (measurePreserving_unitSphereEquiv L).map_eq, map_coord0_unitSphereMeasure]

/-- Chordal distance pushforward on `S_R^2`: `y ↦ ‖x - y‖` pushes `σ_R` to `2 π ρ dρ` on `(0, 2 R)`. -/
theorem map_norm_sub_sphereMeasure {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    (sphereMeasure R).map (fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖) =
      (volume.restrict (Ioo (0 : ℝ) (2 * R))).withDensity
        (fun ρ : ℝ => ENNReal.ofReal (2 * Real.pi * ρ)) := by
  let e : UnitSphere3 := (unitSphereToSphere R hR).symm x
  have hx_eq : (x : E3) = R • (e : E3) :=
    congrArg Subtype.val ((unitSphereToSphere R hR).apply_symm_apply x).symm
  have hmeas_d : Measurable fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖ := by
    exact (continuous_const.sub continuous_subtypeVal).norm.measurable
  simp only [sphereMeasure, hR, ↓reduceDIte]
  rw [Measure.map_smul, Measure.map_map hmeas_d (unitSphereToSphere R hR).measurable]
  · have hchord :
        (fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖) ∘ (unitSphereToSphere R hR) =
          (fun t : ℝ => R * Real.sqrt (2 * (1 - t))) ∘
            (fun ω : UnitSphere3 => inner ℝ (e : E3) (ω : E3)) := by
      ext ω
      dsimp [unitSphereToSphere]
      have he1 : ‖(e : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
      have hω1 : ‖(ω : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      have hsq : ‖(e : E3) - (ω : E3)‖ ^ 2 = 2 * (1 - inner ℝ (e : E3) (ω : E3)) := by
        rw [norm_sub_sq_real, he1, hω1]
        ring
      rw [hx_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
        ← Real.sqrt_sq (norm_nonneg ((e : E3) - (ω : E3))), hsq]
    have hmeas_psi : Measurable fun t : ℝ => R * Real.sqrt (2 * (1 - t)) := by fun_prop
    have hmeas_in : Measurable fun ω : UnitSphere3 => inner ℝ (e : E3) (ω : E3) :=
      (Continuous.inner continuous_const continuous_subtypeVal).measurable
    rw [hchord, ← Measure.map_map hmeas_psi hmeas_in, map_inner_unitSphereMeasure e,
      Measure.map_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    · ext s hs
      rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas_psi hs,
        Measure.restrict_apply (hmeas_psi hs),
        withDensity_apply _ hs, Measure.restrict_restrict hs]
      let φ : ℝ → ℝ := fun ρ => 1 - ρ ^ 2 / (2 * R ^ 2)
      let U : Set ℝ := s ∩ Ioo (0 : ℝ) (2 * R)
      have hU_meas : MeasurableSet U := hs.inter measurableSet_Ioo
      have himg : φ '' U = (fun t : ℝ => R * Real.sqrt (2 * (1 - t))) ⁻¹' s ∩ Ioo (-1 : ℝ) 1 := by
        ext t
        constructor
        · rintro ⟨ρ, ⟨hρs, hρ0, hρ2⟩, rfl⟩
          have ht_bounds : -1 < 1 - ρ ^ 2 / (2 * R ^ 2) ∧ 1 - ρ ^ 2 / (2 * R ^ 2) < 1 := by
            have h1 : 0 < ρ ^ 2 / (2 * R ^ 2) := by positivity
            have h2 : ρ ^ 2 / (2 * R ^ 2) < 2 := by
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
            exact ⟨by linarith, by linarith⟩
          refine ⟨?_, ht_bounds⟩
          change R * Real.sqrt (2 * (1 - (1 - ρ ^ 2 / (2 * R ^ 2)))) ∈ s
          have hsimp : R * Real.sqrt (2 * (1 - (1 - ρ ^ 2 / (2 * R ^ 2)))) = ρ := by
            have harg : 2 * (1 - (1 - ρ ^ 2 / (2 * R ^ 2))) = (ρ / R) ^ 2 := by
              field_simp [hR.ne']
              ring
            rw [harg, Real.sqrt_sq (div_nonneg hρ0.le hR.le), mul_div_cancel₀ _ hR.ne']
          rwa [hsimp]
        · rintro ⟨hts, ht1, ht2⟩
          let ρ := R * Real.sqrt (2 * (1 - t))
          refine ⟨ρ, ⟨hts, ?_, ?_⟩, ?_⟩
          · have : 0 < 2 * (1 - t) := by linarith
            dsimp [ρ]; positivity
          · dsimp [ρ]
            have hlt : Real.sqrt (2 * (1 - t)) < 2 :=
              calc
                Real.sqrt (2 * (1 - t)) < Real.sqrt 4 :=
                  Real.sqrt_lt_sqrt (by linarith) (by linarith)
                _ = 2 := by norm_num
            nlinarith
          · dsimp [φ, ρ]
            have h1t : 0 ≤ 2 * (1 - t) := by linarith
            rw [mul_pow, Real.sq_sqrt h1t]
            field_simp [hR.ne']
            ring
      rw [← himg]
      have hderiv : ∀ ρ ∈ U, HasDerivWithinAt φ (-ρ / R ^ 2) U ρ := by
        intro ρ _
        dsimp [φ]
        have hd : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / (2 * R ^ 2)) (-ρ / R ^ 2) ρ := by
          have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / (2 * R ^ 2)) (ρ / R ^ 2) ρ := by
            convert (hasDerivAt_pow 2 ρ).div_const (2 * R ^ 2) using 1
            field_simp [hR.ne']
            ring
          convert (hasDerivAt_const ρ (1 : ℝ)).sub h1 using 1
          ring
        exact hd.hasDerivWithinAt
      have hinj : InjOn φ U := by
        intro ρ₁ h₁ ρ₂ h₂ heq
        dsimp [φ] at heq
        have hsq : ρ₁ ^ 2 = ρ₂ ^ 2 := by
          have hdiv : ρ₁ ^ 2 / (2 * R ^ 2) = ρ₂ ^ 2 / (2 * R ^ 2) := by linarith
          exact (div_left_inj₀ (by positivity : (2 * R ^ 2) ≠ 0)).mp hdiv
        nlinarith [h₁.2.1, h₂.2.1]
      have hvol_img :
          volume (φ '' U) = ∫⁻ ρ in U, ENNReal.ofReal (|-ρ / R ^ 2|) * 1 := by
        simpa using lintegral_image_eq_lintegral_abs_deriv_mul hU_meas hderiv hinj (fun _ => 1)
      rw [hvol_img, ← lintegral_const_mul'' _ (by fun_prop)]
      refine setLIntegral_congr_fun hU_meas fun ρ hρ => ?_
      have hρ0 : 0 < ρ := hρ.2.1
      have habs : |-ρ / R ^ 2| = ρ / R ^ 2 := by
        rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      rw [mul_one, habs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hR.ne']
    · exact hmeas_psi.aemeasurable
  · exact hmeas_d.aemeasurable

/-- Time change of variables `q = 2 R sinh(τ / (2 R))` pushes `dτ` to `dq / √(1 + q^2 / (4 R^2))`. -/
theorem map_two_mul_sinh_volume {R : ℝ} (hR : 0 < R) :
    volume.map (fun τ : ℝ => 2 * R * Real.sinh (τ / (2 * R))) =
      volume.withDensity (fun q : ℝ => ENNReal.ofReal (1 / Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)))) := by
  let ψ : ℝ → ℝ := fun τ => 2 * R * Real.sinh (τ / (2 * R))
  have hψ_meas : Measurable ψ := by dsimp [ψ]; fun_prop
  have hψ_surj : Function.Surjective ψ := by
    intro q
    let y := q / (2 * R)
    have hy_pos : 0 < y + Real.sqrt (1 + y ^ 2) := by
      have hlt : |y| < Real.sqrt (1 + y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
      linarith [neg_abs_le y]
    refine ⟨2 * R * Real.log (y + Real.sqrt (1 + y ^ 2)), ?_⟩
    dsimp [ψ]
    have harg : 2 * R * Real.log (y + Real.sqrt (1 + y ^ 2)) / (2 * R) =
        Real.log (y + Real.sqrt (1 + y ^ 2)) := by
      field_simp [hR.ne']
    rw [harg, Real.sinh_eq, Real.exp_neg, Real.exp_log hy_pos]
    have hprod : (y + Real.sqrt (1 + y ^ 2)) * (Real.sqrt (1 + y ^ 2) - y) = 1 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2)]
    have hinv : (y + Real.sqrt (1 + y ^ 2))⁻¹ = Real.sqrt (1 + y ^ 2) - y :=
      inv_eq_of_mul_eq_one_right hprod
    rw [hinv]
    dsimp [y]
    field_simp [hR.ne']
    ring
  have hψ_inj : Function.Injective ψ := by
    intro τ₁ τ₂ h12
    dsimp [ψ] at h12
    have hsinh : Real.sinh (τ₁ / (2 * R)) = Real.sinh (τ₂ / (2 * R)) :=
      mul_left_cancel₀ (by positivity : 2 * R ≠ 0) h12
    have hdiv : τ₁ / (2 * R) = τ₂ / (2 * R) := Real.sinh_injective hsinh
    exact (div_left_inj₀ (by positivity : 2 * R ≠ 0)).mp hdiv
  ext s hs
  rw [Measure.map_apply hψ_meas hs, withDensity_apply _ hs]
  have himg : ψ '' (ψ ⁻¹' s) = s := hψ_surj.image_preimage s
  conv_rhs => rw [← himg]
  have hderiv : ∀ τ ∈ ψ ⁻¹' s, HasDerivWithinAt ψ (Real.cosh (τ / (2 * R))) (ψ ⁻¹' s) τ := by
    intro τ _
    dsimp [ψ]
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * R)) (1 / (2 * R)) τ := by
      simpa using (hasDerivAt_id' τ).div_const (2 * R)
    have h2 : HasDerivAt (fun t : ℝ => Real.sinh (t / (2 * R)))
        (Real.cosh (τ / (2 * R)) * (1 / (2 * R))) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (τ / (2 * R))).comp τ h1
    have h3 : HasDerivAt (fun t : ℝ => 2 * R * Real.sinh (t / (2 * R)))
        (Real.cosh (τ / (2 * R))) τ := by
      convert h2.const_mul (2 * R) using 1
      field_simp [hR.ne']
    exact h3.hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (hψ_meas hs) hderiv hψ_inj.injOn
    (fun q => ENNReal.ofReal (1 / Real.sqrt (1 + q ^ 2 / (4 * R ^ 2))))]
  have hcongr :
      (∫⁻ τ in ψ ⁻¹' s,
        ENNReal.ofReal (|Real.cosh (τ / (2 * R))|) *
          ENNReal.ofReal (1 / Real.sqrt (1 + (ψ τ) ^ 2 / (4 * R ^ 2)))) =
        ∫⁻ _ in ψ ⁻¹' s, (1 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun (hψ_meas hs) fun τ _ => ?_
    have hc_pos : 0 < Real.cosh (τ / (2 * R)) := Real.cosh_pos _
    have hpsq : 1 + (ψ τ) ^ 2 / (4 * R ^ 2) = Real.cosh (τ / (2 * R)) ^ 2 := by
      dsimp [ψ]
      have h1 : (2 * R * Real.sinh (τ / (2 * R))) ^ 2 / (4 * R ^ 2) =
          Real.sinh (τ / (2 * R)) ^ 2 := by
        field_simp [hR.ne']
        ring
      rw [h1]
      linarith [Real.cosh_sq_sub_sinh_sq (τ / (2 * R))]
    rw [abs_of_pos hc_pos, hpsq, Real.sqrt_sq hc_pos.le, ← ENNReal.ofReal_mul hc_pos.le,
      mul_one_div_cancel hc_pos.ne', ENNReal.ofReal_one]
  rw [hcongr, setLIntegral_one]

theorem map_q_rho_cylMeasure {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    (cylMeasure R).map
        (fun p : ℝ × Sphere3 R => (2 * R * Real.sinh (p.1 / (2 * R)), ‖(x : E3) - (p.2 : E3)‖)) =
      (volume.prod (volume.restrict (Ioo (0 : ℝ) (2 * R)))).withDensity
        (fun qr : ℝ × ℝ =>
          ENNReal.ofReal (2 * Real.pi * qr.2 / Real.sqrt (1 + qr.1 ^ 2 / (4 * R ^ 2)))) := by
  unfold cylMeasure
  have hm1 : Measurable fun τ : ℝ => 2 * R * Real.sinh (τ / (2 * R)) := by fun_prop
  have hm2 : Measurable fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖ :=
    (continuous_const.sub continuous_subtypeVal).norm.measurable
  have hprod :
      (volume.prod (sphereMeasure R)).map
          (Prod.map (fun τ : ℝ => 2 * R * Real.sinh (τ / (2 * R)))
            (fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖)) =
        (volume.map (fun τ : ℝ => 2 * R * Real.sinh (τ / (2 * R)))).prod
          ((sphereMeasure R).map (fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖)) :=
    (Measure.map_prod_map volume (sphereMeasure R) hm1 hm2).symm
  change (volume.prod (sphereMeasure R)).map
      (Prod.map (fun τ : ℝ => 2 * R * Real.sinh (τ / (2 * R)))
        (fun y : Sphere3 R => ‖(x : E3) - (y : E3)‖)) = _
  rw [hprod, map_two_mul_sinh_volume hR, map_norm_sub_sphereMeasure hR x,
    prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  ext ⟨q, ρ⟩
  by_cases hρ : 0 ≤ ρ
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have hρ_neg : 2 * Real.pi * ρ ≤ 0 := by nlinarith [Real.pi_pos]
    have hdiv_neg : 2 * Real.pi * ρ / Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hρ_neg (Real.sqrt_nonneg _)
    rw [ENNReal.ofReal_of_nonpos hρ_neg, ENNReal.ofReal_of_nonpos hdiv_neg, mul_zero]

/-- Cylindrical `(q, ρ)` pushforward of Lebesgue measure on `ℝ^3`:
`dw = 2 π ρ dρ dq` on `ℝ × (0, ∞)`. -/
theorem map_q_rho_volume_E3 :
    (volume : Measure E3).map (fun w : E3 => ((splitE3 w).1, ‖(splitE3 w).2‖)) =
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        (fun qr : ℝ × ℝ => ENNReal.ofReal (2 * Real.pi * qr.2)) := by
  have hcomp :
      (fun w : E3 => ((splitE3 w).1, ‖(splitE3 w).2‖)) =
        (Prod.map id (fun u : E2 => ‖u‖)) ∘ splitE3 := rfl
  have hm_norm : Measurable fun u : E2 => ‖u‖ := continuous_norm.measurable
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap hm_norm) splitE3.measurable,
    measurePreserving_splitE3.map_eq,
    ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure E2) measurable_id hm_norm,
    Measure.map_id]
  have hmap2 :
      (volume : Measure E2).map (fun u : E2 => ‖u‖) =
        (volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun ρ : ℝ => ENNReal.ofReal (2 * Real.pi * ρ)) := by
    ext s hs
    rw [Measure.map_apply hm_norm hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs]
    have h0 : (volume : Measure E2) ((fun u : E2 => ‖u‖) ⁻¹' s) =
        (volume : Measure E2) (((fun u : E2 => ‖u‖) ⁻¹' s) \ {(0 : E2)}) :=
      (measure_sdiff_null (measure_singleton (0 : E2))).symm
    rw [h0]
    let S2 : Set ({(0 : E2)}ᶜ : Set E2) := {z : ({(0 : E2)}ᶜ : Set E2) | ‖z.1‖ ∈ s}
    have hS2_meas : MeasurableSet S2 := (hm_norm.comp measurable_subtypeVal) hs
    have himg2 : Subtype.val '' S2 = ((fun u : E2 => ‖u‖) ⁻¹' s) \ {(0 : E2)} := by
      ext u
      simp only [S2, mem_image, Subtype.exists, mem_compl_iff, mem_singleton_iff,
        Set.mem_sdiff, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨z, hz0, hzs, hzu⟩ => ⟨hzu ▸ hzs, hzu ▸ hz0⟩,
        fun ⟨hus, hu0⟩ => ⟨u, hu0, hus, rfl⟩⟩
    have hcomap :
        (volume : Measure E2) (((fun u : E2 => ‖u‖) ⁻¹' s) \ {(0 : E2)}) =
          ((volume : Measure E2).comap Subtype.val) S2 := by
      rw [← himg2,
        (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E2)).compl).comap_apply]
    rw [hcomap]
    have hdim2 : Module.finrank ℝ E2 - 1 = 1 := by
      rw [finrank_euclideanSpace_fin]
    have hmp2 := (volume : Measure E2).measurePreserving_homeomorphUnitSphereProd
    rw [hdim2] at hmp2
    have hpre2 :
        S2 = (homeomorphUnitSphereProd E2) ⁻¹' (univ ×ˢ ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' s)) := by
      ext z
      simp [S2, homeomorphUnitSphereProd_apply_snd_coe]
    rw [hpre2,
      hmp2.measure_preimage_emb (homeomorphUnitSphereProd E2).measurableEmbedding,
      Measure.prod_prod, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      volume_ball_E2 zero_le_one, Measure.volumeIoiPow,
      withDensity_apply _ (measurable_subtypeVal hs),
      setLIntegral_subtype measurableSet_Ioi _ (fun a : ℝ => ENNReal.ofReal (a ^ 1))]
    have himg_ioi : Subtype.val '' ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' s) = s ∩ Ioi (0 : ℝ) := by
      ext r
      simp [and_comm]
    rw [himg_ioi]
    have h2pi : ((2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.pi * 1 ^ 2) =
        ENNReal.ofReal (2 * Real.pi) := by
      have h2 : ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [h2pi, ← lintegral_const_mul'' _ (by fun_prop)]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun ρ hρ => ?_
    have hρ0 : 0 < ρ := hρ.2
    rw [pow_one, ← ENNReal.ofReal_mul (by positivity)]
  rw [hmap2, prod_withDensity_right (by fun_prop)]

end Ordered.FiniteParts
