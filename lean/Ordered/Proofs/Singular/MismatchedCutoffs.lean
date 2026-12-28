-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature
public import Ordered.Proofs.Singular.ShellIntegrals
public import Ordered.Proofs.Singular.FourthRowContinuum
public import Ordered.Proofs.Singular.TriangleNormalTail

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section

noncomputable section

namespace Ordered.Singular

open MeasureTheory Set Metric
open scoped ENNReal Pointwise symmDiff

/-! ## 1. Smooth Scaled-Chart & Cylinder Edge-Threshold Relative `O_R(m)` Bounds -/

def scaledChartMap (R : ℝ) (z : R3) : R3 :=
  Real.exp (z 0 / R) • sphereExpMap R z

/-- **Exact Two-Point Scaled-Chart Chord Identity**:
for `R > 0` and `z, w ∈ ℝ³`,
`‖scaledChartMap R z - scaledChartMap R w‖ = exp((z₀ + w₀) / (2 R)) * cylNormalDist R z w`. -/
theorem scaledChartMap_dist_eq_exp_mul_cylNormalDist {R : ℝ} (hR : 0 < R) (z w : R3) :
    ‖scaledChartMap R z - scaledChartMap R w‖ =
      Real.exp ((z 0 + w 0) / (2 * R)) * cylNormalDist R z w := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hyz : ‖sphereExpMap R z‖ = R := norm_sphereExpMap hR z
  have hyw : ‖sphereExpMap R w‖ = R := norm_sphereExpMap hR w
  have hfactor :
      scaledChartMap R z - scaledChartMap R w =
        Real.exp (w 0 / R) •
          (Real.exp ((z 0 - w 0) / R) • sphereExpMap R z - sphereExpMap R w) := by
    unfold scaledChartMap
    rw [smul_sub, smul_smul, ← Real.exp_add]
    have harg : w 0 / R + (z 0 - w 0) / R = z 0 / R := by ring
    rw [harg]
  have hchord := Ordered.Curvature.chart_chord_sq_eq_dilation_mul_cylinder_sq
    (x := sphereExpMap R w) (y := sphereExpMap R z) (R := R) (τ := z 0 - w 0) hyw hyz
  dsimp only at hchord
  have hsq :
      ‖scaledChartMap R z - scaledChartMap R w‖ ^ 2 =
        (Real.exp ((z 0 + w 0) / (2 * R)) * cylNormalDist R z w) ^ 2 := by
    rw [hfactor, norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), mul_pow, hchord]
    unfold cylNormalDist
    rw [norm_sub_rev (sphereExpMap R w) (sphereExpMap R z), mul_pow,
      Real.sq_sqrt (by positivity), ← mul_assoc]
    congr 1
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (le_of_lt (Real.exp_pos _)) (cylNormalDist_nonneg R z w))] at hsqrt

/-- Relative `O_R(m)` threshold error and two-sided comparability for cylinder chord distances
`cylNormalDist R z w` on `{max ‖z‖ ‖w‖ ≤ R / 2}` (`R ≥ 1`). -/
theorem cylNormalDist_threshold_bounds {R : ℝ} (hR : 1 ≤ R) (z w : R3) :
    (max ‖z‖ ‖w‖ ≤ 1 / 2 →
      |cylNormalDist R z w - ‖z - w‖| ≤ (3 / (2 * R ^ 2)) * max ‖z‖ ‖w‖ * ‖z - w‖) ∧
    (max ‖z‖ ‖w‖ ≤ R / 2 →
      (1 / 2) * ‖z - w‖ ≤ cylNormalDist R z w ∧ cylNormalDist R z w ≤ 2 * ‖z - w‖) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨fun hm_half => ?_, fun hm_R2 => ?_⟩
  · have hm_R2 : max ‖z‖ ‖w‖ ≤ R / 2 := by linarith
    have hrel := cylinder_normal_chord_rel_error hR_pos z w hm_R2
    set m := max ‖z‖ ‖w‖
    have hm1 : m ≤ 1 := by linarith
    have hm2_le : m ^ 2 ≤ m := by
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg z) (le_max_left _ _)
      nlinarith
    calc
      |cylNormalDist R z w - ‖z - w‖|
          ≤ (3 / 2) * (m / R) ^ 2 * ‖z - w‖ := hrel
      _ = (3 / (2 * R ^ 2)) * m ^ 2 * ‖z - w‖ := by ring
      _ ≤ (3 / (2 * R ^ 2)) * m * ‖z - w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm2_le (by positivity)) (norm_nonneg _)
  · have hrel := cylinder_normal_chord_rel_error hR_pos z w hm_R2
    have hmR : max ‖z‖ ‖w‖ / R ≤ 1 / 2 := by
      calc
        max ‖z‖ ‖w‖ / R ≤ (R / 2) / R := div_le_div_of_nonneg_right hm_R2 (le_of_lt hR_pos)
        _ = 1 / 2 := by field_simp [ne_of_gt hR_pos]
    have herr_le : (3 / 2) * (max ‖z‖ ‖w‖ / R) ^ 2 * ‖z - w‖ ≤ (1 / 2) * ‖z - w‖ := by
      have hmR_nn : 0 ≤ max ‖z‖ ‖w‖ / R :=
        div_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) (le_of_lt hR_pos)
      have h1 : (3 / 2 : ℝ) * (max ‖z‖ ‖w‖ / R) ^ 2 ≤ 3 / 8 := by nlinarith
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have habs := abs_le.mp (le_trans hrel herr_le)
    exact ⟨by linarith [habs.1], by linarith [habs.2, norm_nonneg (z - w)]⟩

theorem scaledChartMap_threshold_bounds {R : ℝ} (hR : 1 ≤ R) (z w : R3) :
    (max ‖z‖ ‖w‖ ≤ 1 / 2 →
      |‖scaledChartMap R z - scaledChartMap R w‖ - ‖z - w‖| ≤
        (4 / R) * max ‖z‖ ‖w‖ * ‖z - w‖) ∧
    (max ‖z‖ ‖w‖ ≤ R / 2 →
      (1 / 4) * ‖z - w‖ ≤ ‖scaledChartMap R z - scaledChartMap R w‖ ∧
        ‖scaledChartMap R z - scaledChartMap R w‖ ≤ 4 * ‖z - w‖) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [scaledChartMap_dist_eq_exp_mul_cylNormalDist hR_pos z w]
  set m := max ‖z‖ ‖w‖
  set u := (z 0 + w 0) / (2 * R)
  have hu_abs : |u| ≤ m / R := by
    have hz0 : |z 0| ≤ ‖z‖ := by
      rw [EuclideanSpace.norm_eq]
      have hsq : |z 0| ^ 2 ≤ ∑ i : Fin 3, ‖z i‖ ^ 2 := by
        rw [Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (abs_nonneg _)] at hs
    have hw0 : |w 0| ≤ ‖w‖ := by
      rw [EuclideanSpace.norm_eq]
      have hsq : |w 0| ^ 2 ≤ ∑ i : Fin 3, ‖w i‖ ^ 2 := by
        rw [Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (abs_nonneg _)] at hs
    dsimp [u]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * R)]
    have hnum : |z 0 + w 0| ≤ 2 * m := by
      calc
        |z 0 + w 0| ≤ |z 0| + |w 0| := abs_add_le _ _
        _ ≤ ‖z‖ + ‖w‖ := add_le_add hz0 hw0
        _ ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * m := by ring
    calc
      |z 0 + w 0| / (2 * R) ≤ (2 * m) / (2 * R) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = m / R := by field_simp [ne_of_gt hR_pos]
  -- Helper: for `|u| ≤ 1 / 2`, `1 / 2 ≤ exp u ≤ 2` and `|exp u - 1| ≤ 2 |u|`:
  have hexp_half : |u| ≤ 1 / 2 →
      (1 / 2 ≤ Real.exp u ∧ Real.exp u ≤ 2) ∧ |Real.exp u - 1| ≤ 2 * |u| := by
    intro hu_le
    have h1 : ∀ t : ℝ, |t| ≤ 1 / 2 → Real.exp t ≤ 2 := by
      intro t ht
      have h1t : (1 - t) * Real.exp t ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right
          (show 1 - t ≤ Real.exp (-t) by linarith [Real.add_one_le_exp (-t)])
          (le_of_lt (Real.exp_pos t))
        have hc : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rwa [hc] at hm
      have ht_hi : t ≤ 1 / 2 := (abs_le.mp ht).2
      nlinarith [Real.exp_pos t]
    have hexp_hi : Real.exp u ≤ 2 := h1 u hu_le
    have hexp_lo : 1 / 2 ≤ Real.exp u := by
      have hneg : Real.exp (-u) ≤ 2 := h1 (-u) (by rwa [abs_neg])
      have hprod : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos u]
    refine ⟨⟨hexp_lo, hexp_hi⟩, ?_⟩
    rcases le_total 0 u with hu0 | hu0
    · have hge1 : 1 ≤ Real.exp u := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hu0
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hu0]
      have h1u : (1 - u) * Real.exp u ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right
          (show 1 - u ≤ Real.exp (-u) by linarith [Real.add_one_le_exp (-u)])
          (le_of_lt (Real.exp_pos u))
        have hc : Real.exp (-u) * Real.exp u = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rwa [hc] at hm
      -- `exp u - 1 ≤ u * exp u ≤ 2 u`!
      nlinarith
    · have hle1 : Real.exp u ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hu0
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonpos hu0]
      have hge := Real.add_one_le_exp u
      linarith
  have hcyl := cylNormalDist_threshold_bounds hR z w
  refine ⟨fun hm_half => ?_, fun hm_R2 => ?_⟩
  · have hu_le : |u| ≤ 1 / 2 := by
      have : m / R ≤ 1 / 2 := by
        calc
          m / R ≤ (1 / 2) / 1 := div_le_div₀ (by positivity) hm_half zero_lt_one hR
          _ = 1 / 2 := by norm_num
      exact le_trans hu_abs this
    have he := hexp_half hu_le
    have hc1 := hcyl.1 hm_half
    have hsplit :
        Real.exp u * cylNormalDist R z w - ‖z - w‖ =
          Real.exp u * (cylNormalDist R z w - ‖z - w‖) + (Real.exp u - 1) * ‖z - w‖ := by
      ring
    rw [hsplit]
    have hp1 : |Real.exp u * (cylNormalDist R z w - ‖z - w‖)| ≤ (2 / R) * m * ‖z - w‖ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos u)]
      have hm_R2 : m ≤ R / 2 := by linarith
      have hrel := cylinder_normal_chord_rel_error hR_pos z w hm_R2
      have hmR_half : m / R ≤ 1 / 2 := by
        calc
          m / R ≤ (R / 2) / R := div_le_div_of_nonneg_right hm_R2 (le_of_lt hR_pos)
          _ = 1 / 2 := by field_simp [ne_of_gt hR_pos]
      have h1 : |cylNormalDist R z w - ‖z - w‖| ≤ (3 / (4 * R)) * m * ‖z - w‖ := by
        calc
          |cylNormalDist R z w - ‖z - w‖|
              ≤ (3 / 2) * (m / R) ^ 2 * ‖z - w‖ := hrel
          _ = (3 / 2) * (m / R) * ((m / R) * ‖z - w‖) := by ring
          _ ≤ (3 / 2) * (1 / 2) * ((m / R) * ‖z - w‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmR_half (by norm_num))
                (mul_nonneg (by positivity) (norm_nonneg _))
          _ = (3 / (4 * R)) * m * ‖z - w‖ := by ring
      calc
        Real.exp u * |cylNormalDist R z w - ‖z - w‖|
            ≤ 2 * ((3 / (4 * R)) * m * ‖z - w‖) :=
              mul_le_mul he.1.2 h1 (abs_nonneg _) zero_le_two
        _ = (3 / 2) * ((m / R) * ‖z - w‖) := by ring
        _ ≤ 2 * ((m / R) * ‖z - w‖) := by
            have hnn : 0 ≤ (m / R) * ‖z - w‖ :=
              mul_nonneg (div_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) (le_of_lt hR_pos))
                (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = (2 / R) * m * ‖z - w‖ := by ring
    have hp2 : |(Real.exp u - 1) * ‖z - w‖| ≤ (2 / R) * m * ‖z - w‖ := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc
        |Real.exp u - 1| * ‖z - w‖
            ≤ (2 * |u|) * ‖z - w‖ := mul_le_mul_of_nonneg_right he.2 (norm_nonneg _)
        _ ≤ (2 * (m / R)) * ‖z - w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_abs zero_le_two) (norm_nonneg _)
        _ = (2 / R) * m * ‖z - w‖ := by ring
    calc
      |Real.exp u * (cylNormalDist R z w - ‖z - w‖) + (Real.exp u - 1) * ‖z - w‖|
          ≤ |Real.exp u * (cylNormalDist R z w - ‖z - w‖)| + |(Real.exp u - 1) * ‖z - w‖| :=
            abs_add_le _ _
      _ ≤ (2 / R) * m * ‖z - w‖ + (2 / R) * m * ‖z - w‖ := add_le_add hp1 hp2
      _ = (4 / R) * m * ‖z - w‖ := by ring
  · have hmR : m / R ≤ 1 / 2 := by
      calc
        m / R ≤ (R / 2) / R := div_le_div_of_nonneg_right hm_R2 (le_of_lt hR_pos)
        _ = 1 / 2 := by field_simp [ne_of_gt hR_pos]
    have he := (hexp_half (le_trans hu_abs hmR)).1
    have hc2 := hcyl.2 hm_R2
    refine ⟨?_, ?_⟩
    · calc
        (1 / 4) * ‖z - w‖ = (1 / 2) * ((1 / 2) * ‖z - w‖) := by ring
        _ ≤ Real.exp u * cylNormalDist R z w :=
          mul_le_mul he.1 hc2.1 (by positivity) (by positivity)
    · calc
        Real.exp u * cylNormalDist R z w ≤ 2 * (2 * ‖z - w‖) :=
          mul_le_mul he.2 hc2.2 (cylNormalDist_nonneg R z w) zero_le_two
        _ = 4 * ‖z - w‖ := by ring

/-- **Unit-Shell Radial Band Bound on Edge 1 (`a ≤ ‖z‖ ≤ b`)**:
for ALL `0 ≤ a ≤ b` (simultaneously covering bands close to `z = 0` and thresholds separated from `0`),
`∫_{p ∈ unitShell6D : a ≤ ‖p.1‖ ≤ b} 1 / (‖p.1‖^2 ‖p.2‖^2 ‖p.1 - p.2‖^2) ≤ 2048 π^2 (b - a)`. -/
theorem unitShell6D_band1_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let B1 : Set (R3 × R3) := {p | p ∈ unitShell6D ∧ a ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ b}
    IntegrableOn triSingKernel B1 (volume : Measure (R3 × R3)) ∧
      (∫ p in B1, triSingKernel p) ≤ 2048 * Real.pi ^ 2 * (b - a) := by
  intro B1
  have hn1 : Measurable (fun p : R3 × R3 => ‖p.1‖) :=
    (continuous_norm.comp continuous_fst).measurable
  have hB1_meas : MeasurableSet B1 :=
    (shell6D_measurable 1).inter
      ((measurableSet_le measurable_const hn1).inter (measurableSet_le hn1 measurable_const))
  have hB1_int : IntegrableOn triSingKernel B1 :=
    integrableOn_and_setIntegral_triSingKernel_unitShell6D.1.mono_set fun _ h => h.1
  refine ⟨hB1_int, ?_⟩
  let Rab : Set R3 := {z : R3 | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  have hRab_meas : MeasurableSet Rab :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hRab_inv := integrableOn_and_setIntegral_inv_sq_radialBand_R3 0 ha hab
  simp only [sub_zero] at hRab_inv
  let Sfar : Set R3 := {z : R3 | 1 / 4 < ‖z‖ ∧ ‖z‖ ≤ 1}
  have hSfar_meas : MeasurableSet Sfar :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  let dom : R3 × R3 → ℝ := fun p =>
    Rab.indicator (fun z => 1 / ‖z‖ ^ 2) p.1 *
      (closedBall (0 : R3) 1).indicator
        (fun w =>
          64 + Sfar.indicator (fun z => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2)) p.1) p.2
  have hdom_meas : Measurable dom := by
    have hf1 : Measurable (fun p : R3 × R3 => Rab.indicator (fun z => 1 / ‖z‖ ^ 2) p.1) :=
      ((measurable_const.div (continuous_norm.measurable.pow_const 2)).indicator hRab_meas).comp
        measurable_fst
    have hinner : Measurable (fun p : R3 × R3 =>
        64 + Sfar.indicator (fun z => 32 * (1 / ‖p.2‖ ^ 2 + 1 / ‖p.2 - z‖ ^ 2)) p.1) := by
      have hfn : Measurable (fun p : R3 × R3 => 32 * (1 / ‖p.2‖ ^ 2 + 1 / ‖p.2 - p.1‖ ^ 2)) :=
        measurable_const.mul
          ((measurable_const.div (((continuous_norm.comp continuous_snd).measurable).pow_const 2)).add
            (measurable_const.div ((((continuous_snd.sub continuous_fst).norm).measurable).pow_const 2)))
      have hset : MeasurableSet (Sfar ×ˢ (univ : Set R3)) := hSfar_meas.prod MeasurableSet.univ
      have heq :
          (fun p : R3 × R3 =>
            64 + Sfar.indicator (fun z => 32 * (1 / ‖p.2‖ ^ 2 + 1 / ‖p.2 - z‖ ^ 2)) p.1) =
          fun p =>
            64 + (Sfar ×ˢ (univ : Set R3)).indicator
              (fun q => 32 * (1 / ‖q.2‖ ^ 2 + 1 / ‖q.2 - q.1‖ ^ 2)) p := by
        ext ⟨z, w⟩
        by_cases hz : z ∈ Sfar <;> simp [hz]
      rw [heq]
      exact measurable_const.add (hfn.indicator hset)
    have hset2 : MeasurableSet ((univ : Set R3) ×ˢ closedBall (0 : R3) 1) :=
      MeasurableSet.univ.prod measurableSet_closedBall
    have hm2 :
        Measurable (fun p : R3 × R3 =>
          (closedBall (0 : R3) 1).indicator
            (fun w =>
              64 + Sfar.indicator (fun z => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2)) p.1) p.2) := by
      have heq2 :
          (fun p : R3 × R3 =>
            (closedBall (0 : R3) 1).indicator
              (fun w =>
                64 + Sfar.indicator (fun z => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2)) p.1) p.2) =
          ((univ : Set R3) ×ˢ closedBall (0 : R3) 1).indicator
            (fun p =>
              64 + Sfar.indicator (fun z => 32 * (1 / ‖p.2‖ ^ 2 + 1 / ‖p.2 - z‖ ^ 2)) p.1) := by
        ext ⟨z, w⟩
        by_cases hw : w ∈ closedBall (0 : R3) 1 <;> simp [hw]
      rw [heq2]
      exact hinner.indicator hset2
    exact hf1.mul hm2
  have hdom_nn : ∀ p, 0 ≤ dom p := by
    intro ⟨z, w⟩
    dsimp [dom]
    refine mul_nonneg (indicator_nonneg (fun _ _ => by positivity) z) ?_
    refine indicator_nonneg (fun w' _ => ?_) w
    refine add_nonneg (by norm_num) (indicator_nonneg (fun _ _ => by positivity) z)
  have hdom_row : ∀ z : R3,
      Integrable (fun w : R3 => dom (z, w)) (volume : Measure R3) ∧
        (∫ w : R3, dom (z, w)) ≤ (512 * Real.pi) * Rab.indicator (fun u => 1 / ‖u‖ ^ 2) z := by
    intro z
    set cz := Rab.indicator (fun u : R3 => 1 / ‖u‖ ^ 2) z
    have hcz_nn : 0 ≤ cz := indicator_nonneg (fun _ _ => by positivity) z
    have hw0 := integrableOn_and_setIntegral_inv_sq_closedBall_R3 0 zero_le_one
    simp only [sub_zero] at hw0
    have hc64 : IntegrableOn (fun _ : R3 => (64 : ℝ)) (closedBall (0 : R3) 1) :=
      integrableOn_const measure_closedBall_lt_top.ne
    by_cases hz_far : z ∈ Sfar
    · have hsub_z2 : closedBall (0 : R3) 1 ⊆ closedBall z 2 := by
        intro w hw
        have hw_n : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
        simp only [mem_closedBall, dist_eq_norm]
        calc
          ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
          _ ≤ 2 := by linarith [hz_far.2]
      have hwz2 := integrableOn_and_setIntegral_inv_sq_closedBall_R3 z zero_le_two
      have hwz1 : IntegrableOn (fun w : R3 => 1 / ‖w - z‖ ^ 2) (closedBall (0 : R3) 1) :=
        hwz2.1.mono_set hsub_z2
      have hwsum_cb :
          IntegrableOn (fun w' : R3 => 1 / ‖w'‖ ^ 2 + 1 / ‖w' - z‖ ^ 2) (closedBall (0 : R3) 1) :=
        hw0.1.add hwz1
      have hw32_cb :
          IntegrableOn (fun w' : R3 => 32 * (1 / ‖w'‖ ^ 2 + 1 / ‖w' - z‖ ^ 2))
            (closedBall (0 : R3) 1) :=
        hwsum_cb.const_mul 32
      have hcb_int :
          IntegrableOn (fun w' : R3 => 64 + 32 * (1 / ‖w'‖ ^ 2 + 1 / ‖w' - z‖ ^ 2))
            (closedBall (0 : R3) 1) :=
        hc64.add hw32_cb
      have hrow_eq :
          (fun w : R3 => dom (z, w)) =
            fun w => cz * (closedBall (0 : R3) 1).indicator
              (fun w' => 64 + 32 * (1 / ‖w'‖ ^ 2 + 1 / ‖w' - z‖ ^ 2)) w := by
        ext w
        dsimp [dom, cz]
        simp [hz_far]
      rw [hrow_eq]
      refine ⟨((integrable_indicator_iff measurableSet_closedBall).mpr hcb_int).const_mul cz, ?_⟩
      rw [integral_const_mul, integral_indicator measurableSet_closedBall,
        integral_add hc64 hw32_cb, setIntegral_const, smul_eq_mul,
        volume_real_closedBall_R3 0 zero_le_one, integral_const_mul,
        integral_add hw0.1 hwz1, hw0.2]
      have hwz_le : (∫ w in closedBall (0 : R3) 1, 1 / ‖w - z‖ ^ 2) ≤ 8 * Real.pi := by
        calc
          (∫ w in closedBall (0 : R3) 1, 1 / ‖w - z‖ ^ 2)
              ≤ ∫ w in closedBall z 2, 1 / ‖w - z‖ ^ 2 :=
                setIntegral_mono_set hwz2.1 (Filter.Eventually.of_forall fun _ => by positivity)
                  (Filter.Eventually.of_forall hsub_z2)
          _ = 8 * Real.pi := by linarith [hwz2.2]
      have hval_le :
          4 * Real.pi / 3 * 1 ^ 3 * 64 + 32 * (4 * Real.pi * 1 + ∫ w in closedBall 0 1, 1 / ‖w - z‖ ^ 2) ≤
            512 * Real.pi := by
        linarith [Real.pi_pos, hwz_le]
      calc
        cz * (4 * Real.pi / 3 * 1 ^ 3 * 64 +
              32 * (4 * Real.pi * 1 + ∫ w in closedBall 0 1, 1 / ‖w - z‖ ^ 2))
            ≤ cz * (512 * Real.pi) := mul_le_mul_of_nonneg_left hval_le hcz_nn
        _ = (512 * Real.pi) * cz := mul_comm _ _
    · have hrow_eq :
          (fun w : R3 => dom (z, w)) =
            fun w => cz * (closedBall (0 : R3) 1).indicator (fun _ => (64 : ℝ)) w := by
        ext w
        dsimp [dom, cz]
        simp [hz_far]
      rw [hrow_eq]
      refine ⟨((integrable_indicator_iff measurableSet_closedBall).mpr hc64).const_mul cz, ?_⟩
      rw [integral_const_mul, integral_indicator measurableSet_closedBall, setIntegral_const,
        smul_eq_mul, volume_real_closedBall_R3 0 zero_le_one]
      have hval_le : 4 * Real.pi / 3 * 1 ^ 3 * 64 ≤ 512 * Real.pi := by linarith [Real.pi_pos]
      calc
        cz * (4 * Real.pi / 3 * 1 ^ 3 * 64)
            ≤ cz * (512 * Real.pi) := mul_le_mul_of_nonneg_left hval_le hcz_nn
        _ = (512 * Real.pi) * cz := mul_comm _ _
  have hcap_int :
      Integrable (fun z : R3 => (512 * Real.pi) * Rab.indicator (fun u => 1 / ‖u‖ ^ 2) z) :=
    ((integrable_indicator_iff hRab_meas).mpr hRab_inv.1).const_mul _
  have hdom_int : Integrable dom ((volume : Measure R3).prod volume) := by
    rw [integrable_prod_iff hdom_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => (hdom_row z).1, ?_⟩
    refine Integrable.mono' hcap_int hdom_meas.aestronglyMeasurable.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun z => ?_)
    have heq : (∫ w : R3, ‖dom (z, w)‖) = ∫ w : R3, dom (z, w) :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => Real.norm_of_nonneg (hdom_nn (z, w)))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    exact (hdom_row z).2
  have hpt : ∀ p : R3 × R3, B1.indicator triSingKernel p ≤ dom p := by
    intro ⟨z, w⟩
    by_cases hp : (z, w) ∈ B1
    · rcases hp with ⟨⟨hlo, hhi⟩, hza, hzb⟩
      have hz_Rab : z ∈ Rab := ⟨hza, hzb⟩
      have hz1 : ‖z‖ ≤ 1 := le_trans (le_max_left _ _) hhi
      have hw1 : ‖w‖ ≤ 1 := le_trans (le_max_right _ _) hhi
      have hw_cb : w ∈ closedBall (0 : R3) 1 := by simp [mem_closedBall, dist_eq_norm, hw1]
      have hp' : (z, w) ∈ B1 := ⟨⟨hlo, hhi⟩, hza, hzb⟩
      simp only [hp', indicator_of_mem, dom, hz_Rab, hw_cb]
      unfold triSingKernel
      dsimp only
      by_cases hz4 : 1 / 4 < ‖z‖
      · have hz_far : z ∈ Sfar := ⟨hz4, hz1⟩
        simp only [hz_far, indicator_of_mem]
        have hsep := separated_centers_inv_sq_pointwise_le w 0 z
          (by norm_num : (0 : ℝ) < 1 / 4)
          (by rw [zero_sub, norm_neg]; exact le_of_lt hz4)
        simp only [sub_zero] at hsep
        have hrev : ‖z - w‖ ^ 2 = ‖w - z‖ ^ 2 := by rw [norm_sub_rev]
        rw [hrev]
        have h32 : 1 / (‖w‖ ^ 2 * ‖w - z‖ ^ 2) ≤ 64 + 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2) := by
          have : (2 / (1 / 4 : ℝ) ^ 2) = 32 := by norm_num
          rw [this] at hsep
          linarith
        calc
          1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖w - z‖ ^ 2)
              = (1 / ‖z‖ ^ 2) * (1 / (‖w‖ ^ 2 * ‖w - z‖ ^ 2)) := by ring
          _ ≤ (1 / ‖z‖ ^ 2) * (64 + 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h32 (by positivity)
      · have hz_not_far : z ∉ Sfar := fun hc => hz4 hc.1
        simp only [hz_not_far, not_false_eq_true, indicator_of_notMem, add_zero]
        push Not at hz4
        have hw_half : 1 / 2 < ‖w‖ := by
          rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩
          · linarith
          · linarith
        have hzw_quarter : 1 / 4 < ‖z - w‖ := by
          have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
            calc
              ‖w‖ = ‖z + (w - z)‖ := by abel_nf
              _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          rw [norm_sub_rev z w]
          linarith
        have hw_inv : 1 / ‖w‖ ^ 2 ≤ 4 := by
          have : (1 / 4 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
          exact le_trans (one_div_le_one_div_of_le (by norm_num) this) (by norm_num)
        have hzw_inv : 1 / ‖z - w‖ ^ 2 ≤ 16 := by
          have : (1 / 16 : ℝ) ≤ ‖z - w‖ ^ 2 := by nlinarith
          exact le_trans (one_div_le_one_div_of_le (by norm_num) this) (by norm_num)
        have h64 : 1 / (‖w‖ ^ 2 * ‖z - w‖ ^ 2) ≤ 64 := by
          calc
            1 / (‖w‖ ^ 2 * ‖z - w‖ ^ 2) = (1 / ‖w‖ ^ 2) * (1 / ‖z - w‖ ^ 2) := by ring
            _ ≤ 4 * 16 := mul_le_mul hw_inv hzw_inv (by positivity) (by norm_num)
            _ = 64 := by norm_num
        calc
          1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)
              = (1 / ‖z‖ ^ 2) * (1 / (‖w‖ ^ 2 * ‖z - w‖ ^ 2)) := by ring
          _ ≤ (1 / ‖z‖ ^ 2) * 64 := mul_le_mul_of_nonneg_left h64 (by positivity)
    · simp only [hp, not_false_eq_true, indicator_of_notMem]
      exact hdom_nn (z, w)
  rw [← integral_indicator hB1_meas]
  calc
    (∫ p, B1.indicator triSingKernel p)
        ≤ ∫ p, dom p ∂((volume : Measure R3).prod volume) :=
          integral_mono ((integrable_indicator_iff hB1_meas).mpr hB1_int) hdom_int hpt
    _ = ∫ z : R3, (∫ w : R3, dom (z, w)) := integral_prod dom hdom_int
    _ ≤ ∫ z : R3, (512 * Real.pi) * Rab.indicator (fun u => 1 / ‖u‖ ^ 2) z :=
        integral_mono hdom_int.integral_prod_left hcap_int fun z => (hdom_row z).2
    _ = (512 * Real.pi) * (∫ z in Rab, 1 / ‖z‖ ^ 2) := by
        rw [integral_const_mul, integral_indicator hRab_meas]
    _ = 2048 * Real.pi ^ 2 * (b - a) := by
        rw [hRab_inv.2]
        ring

/-- **Unit-Shell Radial Band Bound on Edge 2 (`a ≤ ‖w‖ ≤ b`)**:
by `Prod.swap` symmetry, `∫_{p ∈ unitShell6D : a ≤ ‖p.2‖ ≤ b} triSingKernel p ≤ 2048 π^2 (b - a)`. -/
theorem unitShell6D_band2_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let B2 : Set (R3 × R3) := {p | p ∈ unitShell6D ∧ a ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ b}
    IntegrableOn triSingKernel B2 (volume : Measure (R3 × R3)) ∧
      (∫ p in B2, triSingKernel p) ≤ 2048 * Real.pi ^ 2 * (b - a) := by
  intro B2
  let B1 : Set (R3 × R3) := {p | p ∈ unitShell6D ∧ a ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ b}
  have hb1 := unitShell6D_band1_bound ha hab
  have hn1 : Measurable (fun p : R3 × R3 => ‖p.1‖) :=
    (continuous_norm.comp continuous_fst).measurable
  have hB1_meas : MeasurableSet B1 :=
    (shell6D_measurable 1).inter
      ((measurableSet_le measurable_const hn1).inter (measurableSet_le hn1 measurable_const))
  have hB2_eq : B2 = Prod.swap ⁻¹' B1 := by
    ext ⟨z, w⟩
    simp only [B1, B2, unitShell6D, shell6D, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk,
      max_comm ‖w‖ ‖z‖]
  have hB2_meas : MeasurableSet B2 := by
    rw [hB2_eq]
    exact hB1_meas.preimage measurable_swap
  have hB2_int : IntegrableOn triSingKernel B2 :=
    integrableOn_and_setIntegral_triSingKernel_unitShell6D.1.mono_set fun _ h => h.1
  refine ⟨hB2_int, ?_⟩
  have hind_swap : B2.indicator triSingKernel = (B1.indicator triSingKernel) ∘ Prod.swap := by
    ext ⟨z, w⟩
    have hmem : (z, w) ∈ B2 ↔ (w, z) ∈ B1 := by rw [hB2_eq]; rfl
    have hsym : triSingKernel (z, w) = triSingKernel (w, z) := by
      unfold triSingKernel; dsimp only; rw [norm_sub_rev z w]; ring
    by_cases h : (z, w) ∈ B2
    · simp [h, hmem.mp h, hsym]
    · have h' : (w, z) ∉ B1 := fun hc => h (hmem.mpr hc)
      simp [h, h']
  rw [← integral_indicator hB2_meas, hind_swap]
  change (∫ p, (B1.indicator triSingKernel) p.swap ∂((volume : Measure R3).prod volume)) ≤ _
  rw [integral_prod_swap, integral_indicator hB1_meas]
  exact hb1.2

/-- **Unit-Shell Radial Band Bound on Edge 3 (`a ≤ ‖z - w‖ ≤ b`)**:
for ALL `0 ≤ a ≤ b`, `∫_{p ∈ unitShell6D : a ≤ ‖p.1 - p.2‖ ≤ b} triSingKernel p ≤ 1024 π^2 (b - a)`. -/
theorem unitShell6D_band3_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let B3 : Set (R3 × R3) := {p | p ∈ unitShell6D ∧ a ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ b}
    IntegrableOn triSingKernel B3 (volume : Measure (R3 × R3)) ∧
      (∫ p in B3, triSingKernel p) ≤ 1024 * Real.pi ^ 2 * (b - a) := by
  intro B3
  have hn12 : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖) :=
    ((continuous_fst.sub continuous_snd).norm).measurable
  have hB3_meas : MeasurableSet B3 :=
    (shell6D_measurable 1).inter
      ((measurableSet_le measurable_const hn12).inter (measurableSet_le hn12 measurable_const))
  have hB3_int : IntegrableOn triSingKernel B3 :=
    integrableOn_and_setIntegral_triSingKernel_unitShell6D.1.mono_set fun _ h => h.1
  refine ⟨hB3_int, ?_⟩
  -- Build two Fubini dominators on `{1/2 < ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ a ≤ ‖z - w‖ ≤ b}`:
  -- `domA` covers `‖w‖ ≥ 1/4` (`triSingKernel ≤ 64 / ‖w - z‖^2`, integrate `w` then `z`);
  -- `domB` covers `‖w‖ < 1/4` (`triSingKernel ≤ (4 / ‖w‖^2) * (1 / ‖z - w‖^2)`, integrate `z` then `w`).
  let Band2 : Set (R3 × R3) := {p | a ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ b}
  have hBand2_meas : MeasurableSet Band2 :=
    (measurableSet_le measurable_const hn12).inter (measurableSet_le hn12 measurable_const)
  let domA : R3 × R3 → ℝ := fun p =>
    (closedBall (0 : R3) 1).indicator (fun _ => (64 : ℝ)) p.1 *
      Band2.indicator (fun q => 1 / ‖q.2 - q.1‖ ^ 2) p
  have hdomA_meas : Measurable domA :=
    ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      ((measurable_const.div ((((continuous_snd.sub continuous_fst).norm).measurable).pow_const 2)).indicator
        hBand2_meas)
  have hdomA_nn : ∀ p, 0 ≤ domA p := fun p =>
    mul_nonneg (indicator_nonneg (fun _ _ => by norm_num) p.1)
      (indicator_nonneg (fun _ _ => by positivity) p)
  have hdomA_row : ∀ z : R3,
      Integrable (fun w : R3 => domA (z, w)) (volume : Measure R3) ∧
        (∫ w : R3, domA (z, w)) =
          (closedBall (0 : R3) 1).indicator (fun _ => 256 * Real.pi * (b - a)) z := by
    intro z
    have hband_z := integrableOn_and_setIntegral_inv_sq_radialBand_R3 z ha hab
    have hset_z : {w : R3 | a ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ b} = {w : R3 | (z, w) ∈ Band2} := by
      ext w
      simp [Band2, norm_sub_rev z w]
    have hmeas_z : MeasurableSet {w : R3 | a ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ b} :=
      (measurableSet_le measurable_const ((continuous_id.sub continuous_const).norm).measurable).inter
        (measurableSet_le ((continuous_id.sub continuous_const).norm).measurable measurable_const)
    by_cases hz : z ∈ closedBall (0 : R3) 1
    · have hrow_eq :
          (fun w : R3 => domA (z, w)) =
            fun w => 64 * {w' : R3 | a ≤ ‖w' - z‖ ∧ ‖w' - z‖ ≤ b}.indicator
              (fun w' => 1 / ‖w' - z‖ ^ 2) w := by
        ext w
        dsimp [domA]
        simp only [hz, indicator_of_mem]
        by_cases hw : a ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ b
        · have hw' : (z, w) ∈ Band2 := by simpa [Band2, norm_sub_rev z w] using hw
          simp [hw, hw']
        · have hw' : (z, w) ∉ Band2 := by simpa [Band2, norm_sub_rev z w] using hw
          simp [hw, hw']
      rw [hrow_eq]
      refine ⟨((integrable_indicator_iff hmeas_z).mpr hband_z.1).const_mul 64, ?_⟩
      rw [integral_const_mul, integral_indicator hmeas_z, hband_z.2]
      simp only [hz, indicator_of_mem]
      ring
    · have hrow_eq : (fun w : R3 => domA (z, w)) = fun _ => 0 := by
        ext w; dsimp [domA]; simp [hz]
      rw [hrow_eq]
      exact ⟨integrable_zero _ _ _, by simp [hz]⟩
  have hdomA_int : Integrable domA ((volume : Measure R3).prod volume) := by
    rw [integrable_prod_iff hdomA_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => (hdomA_row z).1, ?_⟩
    have hcap : Integrable ((closedBall (0 : R3) 1).indicator (fun _ => 256 * Real.pi * (b - a))) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine hcap.congr (Filter.Eventually.of_forall fun z => ?_)
    have heq : (∫ w : R3, ‖domA (z, w)‖) = ∫ w : R3, domA (z, w) :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => Real.norm_of_nonneg (hdomA_nn (z, w)))
    rw [ ← (hdomA_row z).2, ← heq]
  have hdomA_val : (∫ p, domA p ∂((volume : Measure R3).prod volume)) = (1024 / 3) * Real.pi ^ 2 * (b - a) := by
    rw [integral_prod domA hdomA_int]
    have hc : (fun z : R3 => ∫ w : R3, domA (z, w)) =
        (closedBall (0 : R3) 1).indicator (fun _ => 256 * Real.pi * (b - a)) := by
      ext z; exact (hdomA_row z).2
    rw [hc, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      volume_real_closedBall_R3 0 zero_le_one]
    ring
  -- `domB` via `integrable_prod_iff'` + `integral_prod_symm`:
  let domB : R3 × R3 → ℝ := fun p =>
    (closedBall (0 : R3) 1).indicator (fun w => 4 / ‖w‖ ^ 2) p.2 *
      Band2.indicator (fun q => 1 / ‖q.1 - q.2‖ ^ 2) p
  have hdomB_meas : Measurable domB :=
    (((measurable_const.div (continuous_norm.measurable.pow_const 2)).indicator
      measurableSet_closedBall).comp measurable_snd).mul
      ((measurable_const.div (hn12.pow_const 2)).indicator hBand2_meas)
  have hdomB_nn : ∀ p, 0 ≤ domB p := fun p =>
    mul_nonneg (indicator_nonneg (fun _ _ => by positivity) p.2)
      (indicator_nonneg (fun _ _ => by positivity) p)
  have hdomB_col : ∀ w : R3,
      Integrable (fun z : R3 => domB (z, w)) (volume : Measure R3) ∧
        (∫ z : R3, domB (z, w)) =
          (4 * Real.pi * (b - a)) * (closedBall (0 : R3) 1).indicator (fun u => 4 / ‖u‖ ^ 2) w := by
    intro w
    have hband_w := integrableOn_and_setIntegral_inv_sq_radialBand_R3 w ha hab
    have hmeas_w : MeasurableSet {z : R3 | a ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ b} :=
      (measurableSet_le measurable_const ((continuous_id.sub continuous_const).norm).measurable).inter
        (measurableSet_le ((continuous_id.sub continuous_const).norm).measurable measurable_const)
    set cw := (closedBall (0 : R3) 1).indicator (fun u : R3 => 4 / ‖u‖ ^ 2) w
    have hcol_eq :
        (fun z : R3 => domB (z, w)) =
          fun z => cw * {z' : R3 | a ≤ ‖z' - w‖ ∧ ‖z' - w‖ ≤ b}.indicator
            (fun z' => 1 / ‖z' - w‖ ^ 2) z := by
      ext z
      dsimp [domB, cw]
      by_cases hz : a ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ b
      · have hz' : (z, w) ∈ Band2 := hz
        simp [hz, hz']
      · have hz' : (z, w) ∉ Band2 := hz
        simp [hz, hz']
    rw [hcol_eq]
    refine ⟨((integrable_indicator_iff hmeas_w).mpr hband_w.1).const_mul cw, ?_⟩
    rw [integral_const_mul, integral_indicator hmeas_w, hband_w.2]
    ring
  have hw_inv0 := integrableOn_and_setIntegral_inv_sq_closedBall_R3 0 zero_le_one
  simp only [sub_zero] at hw_inv0
  have hw4_int : Integrable ((closedBall (0 : R3) 1).indicator (fun u : R3 => 4 / ‖u‖ ^ 2)) := by
    have h4 : (fun u : R3 => 4 / ‖u‖ ^ 2) = fun u => 4 * (1 / ‖u‖ ^ 2) := by ext u; ring
    rw [h4]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr (hw_inv0.1.const_mul 4)
  have hdomB_int : Integrable domB ((volume : Measure R3).prod volume) := by
    rw [integrable_prod_iff' hdomB_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun w => (hdomB_col w).1, ?_⟩
    refine (hw4_int.const_mul (4 * Real.pi * (b - a))).congr (Filter.Eventually.of_forall fun w => ?_)
    have heq : (∫ z : R3, ‖domB (z, w)‖) = ∫ z : R3, domB (z, w) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => Real.norm_of_nonneg (hdomB_nn (z, w)))
    dsimp only
    rw [← (hdomB_col w).2, ← heq]
  have hdomB_val : (∫ p, domB p ∂((volume : Measure R3).prod volume)) = 64 * Real.pi ^ 2 * (b - a) := by
    rw [integral_prod_symm domB hdomB_int]
    have hc : (fun w : R3 => ∫ z : R3, domB (z, w)) =
        fun w => (4 * Real.pi * (b - a)) *
          (closedBall (0 : R3) 1).indicator (fun u => 4 / ‖u‖ ^ 2) w := by
      ext w; exact (hdomB_col w).2
    have h4 : (fun u : R3 => 4 / ‖u‖ ^ 2) = fun u => 4 * (1 / ‖u‖ ^ 2) := by ext u; ring
    rw [hc, integral_const_mul, integral_indicator measurableSet_closedBall, h4,
      integral_const_mul, hw_inv0.2]
    ring
  -- Dominate `B3.indicator triSingKernel` by `(domA + domB) + (domA + domB) ∘ Prod.swap`:
  let domL : R3 × R3 → ℝ := fun p => domA p + domB p
  have hdomL_int : Integrable domL ((volume : Measure R3).prod volume) := hdomA_int.add hdomB_int
  have hdomL_nn : ∀ p, 0 ≤ domL p := fun p => add_nonneg (hdomA_nn p) (hdomB_nn p)
  have hpt_half : ∀ z w : R3,
      1 / 2 < ‖z‖ → ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → a ≤ ‖z - w‖ → ‖z - w‖ ≤ b →
        triSingKernel (z, w) ≤ domL (z, w) := by
    intro z w hz_lo hz_hi hw_hi ha_zw hb_zw
    have hz_cb : z ∈ closedBall (0 : R3) 1 := by simp [mem_closedBall, dist_eq_norm, hz_hi]
    have hw_cb : w ∈ closedBall (0 : R3) 1 := by simp [mem_closedBall, dist_eq_norm, hw_hi]
    have hband : (z, w) ∈ Band2 := ⟨ha_zw, hb_zw⟩
    have hz_inv : 1 / ‖z‖ ^ 2 ≤ 4 := by
      have : (1 / 4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
      exact le_trans (one_div_le_one_div_of_le (by norm_num) this) (by norm_num)
    by_cases hw4 : 1 / 4 ≤ ‖w‖
    · have hw_inv : 1 / ‖w‖ ^ 2 ≤ 16 := by
        have : (1 / 16 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
        exact le_trans (one_div_le_one_div_of_le (by norm_num) this) (by norm_num)
      have hA : triSingKernel (z, w) ≤ domA (z, w) := by
        dsimp [domA, triSingKernel]
        simp only [hz_cb, hband, indicator_of_mem, norm_sub_rev w z]
        have h64 : (1 / ‖z‖ ^ 2) * (1 / ‖w‖ ^ 2) ≤ 64 := by
          calc
            (1 / ‖z‖ ^ 2) * (1 / ‖w‖ ^ 2) ≤ 4 * 16 :=
              mul_le_mul hz_inv hw_inv (by positivity) (by norm_num)
            _ = 64 := by norm_num
        calc
          1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)
              = ((1 / ‖z‖ ^ 2) * (1 / ‖w‖ ^ 2)) * (1 / ‖z - w‖ ^ 2) := by ring
          _ ≤ 64 * (1 / ‖z - w‖ ^ 2) := mul_le_mul_of_nonneg_right h64 (by positivity)
      dsimp [domL]
      linarith [hdomB_nn (z, w)]
    · have hB : triSingKernel (z, w) ≤ domB (z, w) := by
        dsimp [domB, triSingKernel]
        simp only [hw_cb, hband, indicator_of_mem]
        calc
          1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)
              = (1 / ‖z‖ ^ 2) * ((1 / ‖w‖ ^ 2) * (1 / ‖z - w‖ ^ 2)) := by ring
          _ ≤ 4 * ((1 / ‖w‖ ^ 2) * (1 / ‖z - w‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hz_inv (by positivity)
          _ = (4 / ‖w‖ ^ 2) * (1 / ‖z - w‖ ^ 2) := by ring
      dsimp [domL]
      linarith [hdomA_nn (z, w)]
  have hpt_B3 : ∀ p : R3 × R3, B3.indicator triSingKernel p ≤ domL p + domL p.swap := by
    intro ⟨z, w⟩
    by_cases hp : (z, w) ∈ B3
    · rcases hp with ⟨⟨hlo, hhi⟩, ha_zw, hb_zw⟩
      have hp' : (z, w) ∈ B3 := ⟨⟨hlo, hhi⟩, ha_zw, hb_zw⟩
      simp only [hp', indicator_of_mem, Prod.swap_prod_mk]
      have hz1 : ‖z‖ ≤ 1 := le_trans (le_max_left _ _) hhi
      have hw1 : ‖w‖ ≤ 1 := le_trans (le_max_right _ _) hhi
      rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hlo
        have h1 := hpt_half z w hlo hz1 hw1 ha_zw hb_zw
        linarith [hdomL_nn (w, z)]
      · rw [hm] at hlo
        have ha_wz : a ≤ ‖w - z‖ := by rwa [norm_sub_rev]
        have hb_wz : ‖w - z‖ ≤ b := by rwa [norm_sub_rev]
        have h2 := hpt_half w z hlo hw1 hz1 ha_wz hb_wz
        have hsym : triSingKernel (z, w) = triSingKernel (w, z) := by
          unfold triSingKernel; dsimp only; rw [norm_sub_rev z w]; ring
        rw [hsym]
        linarith [hdomL_nn (z, w)]
    · simp only [hp, not_false_eq_true, indicator_of_notMem]
      exact add_nonneg (hdomL_nn (z, w)) (hdomL_nn (w, z))
  have hdomL_swap : Integrable (fun p : R3 × R3 => domL p.swap) ((volume : Measure R3).prod volume) :=
    hdomL_int.swap
  rw [← integral_indicator hB3_meas]
  calc
    (∫ p, B3.indicator triSingKernel p)
        ≤ ∫ p, (domL p + domL p.swap) ∂((volume : Measure R3).prod volume) :=
          integral_mono ((integrable_indicator_iff hB3_meas).mpr hB3_int)
            (hdomL_int.add hdomL_swap) hpt_B3
    _ = 2 * ((∫ p, domA p ∂((volume : Measure R3).prod volume)) +
          (∫ p, domB p ∂((volume : Measure R3).prod volume))) := by
        rw [integral_add hdomL_int hdomL_swap, integral_prod_swap]
        dsimp [domL]
        rw [integral_add hdomA_int hdomB_int]
        ring
    _ = (2432 / 3) * Real.pi ^ 2 * (b - a) := by
        rw [hdomA_val, hdomB_val]
        ring
    _ ≤ 1024 * Real.pi ^ 2 * (b - a) := by
        have hnn : 0 ≤ Real.pi ^ 2 * (b - a) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith

/-! ## 3. Smooth-Chart Mismatched Cutoffs on Dyadic Shells, Far Region, and `η ↓ 0` Limit -/

/-- Euclidean three-edge triangle cutoff set `{(z, w) ∈ ℝ³ × ℝ³ | ‖z‖ > η ∧ ‖w‖ > η ∧ ‖z - w‖ > η}`. -/
def eucTriCutoff (η : ℝ) : Set (R3 × R3) :=
  {p | η < ‖p.1‖ ∧ η < ‖p.2‖ ∧ η < ‖p.1 - p.2‖}

/-- Smooth chart/cylinder three-edge triangle cutoff set `{(z, w) | d₁ > η ∧ d₂ > η ∧ d₃ > η}`. -/
def chartTriCutoff (d1 d2 d3 : R3 × R3 → ℝ) (η : ℝ) : Set (R3 × R3) :=
  {p | η < d1 p ∧ η < d2 p ∧ η < d3 p}

theorem eucTriCutoff_measurable (η : ℝ) : MeasurableSet (eucTriCutoff η) :=
  (measurableSet_lt measurable_const (continuous_norm.comp continuous_fst).measurable).inter
    ((measurableSet_lt measurable_const (continuous_norm.comp continuous_snd).measurable).inter
      (measurableSet_lt measurable_const ((continuous_fst.sub continuous_snd).norm).measurable))

theorem chartTriCutoff_measurable {d1 d2 d3 : R3 × R3 → ℝ}
    (hd1 : Measurable d1) (hd2 : Measurable d2) (hd3 : Measurable d3) (η : ℝ) :
    MeasurableSet (chartTriCutoff d1 d2 d3 η) :=
  (measurableSet_lt measurable_const hd1).inter
    ((measurableSet_lt measurable_const hd2).inter (measurableSet_lt measurable_const hd3))

structure SmoothChartEdgeCutoffs
    (d1 d2 d3 : R3 × R3 → ℝ) (Ω_dom : Set (R3 × R3)) (CR r0 cLo cHi : ℝ) : Prop where
  hr0_pos : 0 < r0
  hCR_nn : 0 ≤ CR
  hCR_r0 : CR * r0 ≤ 1 / 2
  hcLo_pos : 0 < cLo
  hcLo_le1 : cLo ≤ 1
  hcHi_ge1 : 1 ≤ cHi
  hd1_meas : Measurable d1
  hd2_meas : Measurable d2
  hd3_meas : Measurable d3
  hΩ_meas : MeasurableSet Ω_dom
  hnear_sub : {p : R3 × R3 | max ‖p.1‖ ‖p.2‖ ≤ r0} ⊆ Ω_dom
  hrel1 : ∀ p, max ‖p.1‖ ‖p.2‖ ≤ r0 → |d1 p - ‖p.1‖| ≤ CR * max ‖p.1‖ ‖p.2‖ * ‖p.1‖
  hrel2 : ∀ p, max ‖p.1‖ ‖p.2‖ ≤ r0 → |d2 p - ‖p.2‖| ≤ CR * max ‖p.1‖ ‖p.2‖ * ‖p.2‖
  hrel3 : ∀ p, max ‖p.1‖ ‖p.2‖ ≤ r0 → |d3 p - ‖p.1 - p.2‖| ≤ CR * max ‖p.1‖ ‖p.2‖ * ‖p.1 - p.2‖
  hcomp1 : ∀ p ∈ Ω_dom, cLo * ‖p.1‖ ≤ d1 p ∧ d1 p ≤ cHi * ‖p.1‖
  hcomp2 : ∀ p ∈ Ω_dom, cLo * ‖p.2‖ ≤ d2 p ∧ d2 p ≤ cHi * ‖p.2‖
  hcomp3 : ∀ p ∈ Ω_dom, cLo * ‖p.1 - p.2‖ ≤ d3 p ∧ d3 p ≤ cHi * ‖p.1 - p.2‖

/-- Concrete constructor verifying `SmoothChartEdgeCutoffs` for cylinder chord distances
`cylNormalDist R` on `{max ‖z‖ ‖w‖ ≤ R / 2}` for all `R ≥ 1` (`CR = 3 / (2 R^2)`, `r0 = 1 / 3`,
`cLo = 1 / 2`, `cHi = 2`). -/
theorem smoothChartEdgeCutoffs_cylNormalDist {R : ℝ} (hR : 1 ≤ R) :
    SmoothChartEdgeCutoffs
      (fun p => cylNormalDist R p.1 0)
      (fun p => cylNormalDist R p.2 0)
      (fun p => cylNormalDist R p.1 p.2)
      {p : R3 × R3 | max ‖p.1‖ ‖p.2‖ ≤ R / 2}
      (3 / (2 * R ^ 2)) (1 / 3) (1 / 2) 2 := by
  have hm_meas : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  refine
    { hr0_pos := by norm_num
      hCR_nn := by positivity
      hCR_r0 := by
        have : 1 ≤ R ^ 2 := by nlinarith
        have hdiv : 1 / (2 * R ^ 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
        have hrew : (3 / (2 * R ^ 2)) * (1 / 3) = 1 / (2 * R ^ 2) := by ring
        rw [hrew]
        exact hdiv
      hcLo_pos := by norm_num
      hcLo_le1 := by norm_num
      hcHi_ge1 := by norm_num
      hd1_meas := cylNormalDist_fst_zero_measurable R
      hd2_meas := cylNormalDist_snd_zero_measurable R
      hd3_meas := cylNormalDist_measurable R
      hΩ_meas := measurableSet_le hm_meas measurable_const
      hnear_sub := fun p hp => by dsimp at hp ⊢; linarith
      hrel1 := fun p hp => by
        have h := (cylNormalDist_threshold_bounds hR p.1 0).1
          (by simp [norm_zero]; exact le_trans (le_max_left ‖p.1‖ ‖p.2‖) (by linarith [hp]))
        simp only [sub_zero, norm_zero, max_eq_left (norm_nonneg p.1)] at h
        exact le_trans h (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) (by positivity)) (norm_nonneg _))
      hrel2 := fun p hp => by
        have h := (cylNormalDist_threshold_bounds hR p.2 0).1
          (by simp [norm_zero]; exact le_trans (le_max_right ‖p.1‖ ‖p.2‖) (by linarith [hp]))
        simp only [sub_zero, norm_zero, max_eq_left (norm_nonneg p.2)] at h
        exact le_trans h (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (by positivity)) (norm_nonneg _))
      hrel3 := fun p hp => (cylNormalDist_threshold_bounds hR p.1 p.2).1 (by linarith)
      hcomp1 := fun p hp => by
        have h := (cylNormalDist_threshold_bounds hR p.1 0).2
          (by simp [norm_zero]; exact le_trans (le_max_left _ _) hp)
        simpa [sub_zero] using h
      hcomp2 := fun p hp => by
        have h := (cylNormalDist_threshold_bounds hR p.2 0).2
          (by simp [norm_zero]; exact le_trans (le_max_right _ _) hp)
        simpa [sub_zero] using h
      hcomp3 := fun p hp => (cylNormalDist_threshold_bounds hR p.1 p.2).2 hp }

private theorem scaledChartMap_dist_comp_measurable {α : Type*} [MeasurableSpace α]
    {R : ℝ} (hR : 0 < R) {f g : α → R3} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : α => ‖scaledChartMap R (f x) - scaledChartMap R (g x)‖) := by
  have heq :
      (fun x : α => ‖scaledChartMap R (f x) - scaledChartMap R (g x)‖) =
        fun x => Real.exp (((f x) 0 + (g x) 0) / (2 * R)) * cylNormalDist R (f x) (g x) := by
    ext x
    exact scaledChartMap_dist_eq_exp_mul_cylNormalDist hR (f x) (g x)
  rw [heq]
  have hexp_m : Measurable (fun x : α => Real.exp (((f x) 0 + (g x) 0) / (2 * R))) :=
    ((((measurable_coord_R3 0).comp hf).add
      ((measurable_coord_R3 0).comp hg)).div_const (2 * R)).exp
  exact hexp_m.mul (cylNormalDist_comp_measurable hf hg)

/-- Concrete constructor verifying `SmoothChartEdgeCutoffs` for physical scaled-chart chord distances
`‖scaledChartMap R z - scaledChartMap R w‖` on `{max ‖z‖ ‖w‖ ≤ R / 2}` for all `R ≥ 1`
(`CR = 4 / R`, `r0 = 1 / 8`, `cLo = 1 / 4`, `cHi = 4`). -/
theorem smoothChartEdgeCutoffs_scaledChartMap {R : ℝ} (hR : 1 ≤ R) :
    SmoothChartEdgeCutoffs
      (fun p => ‖scaledChartMap R p.1 - scaledChartMap R 0‖)
      (fun p => ‖scaledChartMap R p.2 - scaledChartMap R 0‖)
      (fun p => ‖scaledChartMap R p.1 - scaledChartMap R p.2‖)
      {p : R3 × R3 | max ‖p.1‖ ‖p.2‖ ≤ R / 2}
      (4 / R) (1 / 8) (1 / 4) 4 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hm_meas : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  refine
    { hr0_pos := by norm_num
      hCR_nn := by positivity
      hCR_r0 := by
        have hdiv : (1 / 2 : ℝ) / R ≤ 1 / 2 :=
          (div_le_iff₀ hR_pos).mpr (by linarith)
        have hrew : (4 / R) * (1 / 8) = (1 / 2 : ℝ) / R := by ring
        rw [hrew]
        exact hdiv
      hcLo_pos := by norm_num
      hcLo_le1 := by norm_num
      hcHi_ge1 := by norm_num
      hd1_meas := scaledChartMap_dist_comp_measurable hR_pos measurable_fst measurable_const
      hd2_meas := scaledChartMap_dist_comp_measurable hR_pos measurable_snd measurable_const
      hd3_meas := scaledChartMap_dist_comp_measurable hR_pos measurable_fst measurable_snd
      hΩ_meas := measurableSet_le hm_meas measurable_const
      hnear_sub := fun p hp => by dsimp at hp ⊢; linarith
      hrel1 := fun p hp => by
        have h := (scaledChartMap_threshold_bounds hR p.1 0).1
          (by simp [norm_zero]; exact le_trans (le_max_left ‖p.1‖ ‖p.2‖) (by linarith [hp]))
        simp only [sub_zero, norm_zero, max_eq_left (norm_nonneg p.1)] at h
        exact le_trans h (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) (by positivity)) (norm_nonneg _))
      hrel2 := fun p hp => by
        have h := (scaledChartMap_threshold_bounds hR p.2 0).1
          (by simp [norm_zero]; exact le_trans (le_max_right ‖p.1‖ ‖p.2‖) (by linarith [hp]))
        simp only [sub_zero, norm_zero, max_eq_left (norm_nonneg p.2)] at h
        exact le_trans h (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (by positivity)) (norm_nonneg _))
      hrel3 := fun p hp => (scaledChartMap_threshold_bounds hR p.1 p.2).1 (by linarith)
      hcomp1 := fun p hp => by
        have h := (scaledChartMap_threshold_bounds hR p.1 0).2
          (by simp [norm_zero]; exact le_trans (le_max_left _ _) hp)
        simpa [sub_zero] using h
      hcomp2 := fun p hp => by
        have h := (scaledChartMap_threshold_bounds hR p.2 0).2
          (by simp [norm_zero]; exact le_trans (le_max_right _ _) hp)
        simpa [sub_zero] using h
      hcomp3 := fun p hp => (scaledChartMap_threshold_bounds hR p.1 p.2).2 hp }

theorem mismatched_cutoff_shell_bounds
    {d1 d2 d3 : R3 × R3 → ℝ} {Ω_dom : Set (R3 × R3)} {CR r0 cLo cHi : ℝ}
    (hc : SmoothChartEdgeCutoffs d1 d2 d3 Ω_dom CR r0 cLo cHi)
    {r η : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ r0) (hη_pos : 0 < η) :
    let Δ : Set (R3 × R3) :=
      (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ shell6D r
    IntegrableOn euclideanTriangleIntegrand Δ (volume : Measure (R3 × R3)) ∧
      (3 * r < η → Δ = ∅) ∧
      (∫ p in Δ, euclideanTriangleIntegrand p) ≤
        ((40960 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR) * r ∧
      (∫ p in Δ, euclideanTriangleIntegrand p) ≤
        ((13654 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR) * η := by
  intro Δ
  have hr0 : r ≠ 0 := ne_of_gt hr_pos
  have hΔ_meas : MeasurableSet Δ :=
    ((chartTriCutoff_measurable hc.hd1_meas hc.hd2_meas hc.hd3_meas η).symmDiff
      (eucTriCutoff_measurable η)).inter (shell6D_measurable r)
  -- Since `Δ ⊆ shell6D r ⊆ {r / 2 < max ‖p.1‖ ‖p.2‖}`, `euclideanTriangleIntegrand` is integrable on `Δ`!
  have htail_r2 := (integrableOn_and_euclidean_triangle_exponential_tail_R3 (half_pos hr_pos)).1
  have hΔ_int : IntegrableOn euclideanTriangleIntegrand Δ :=
    htail_r2.mono_set fun _ hp => hp.2.1
  set ε := CR * r
  have hε_nn : 0 ≤ ε := mul_nonneg hc.hCR_nn (le_of_lt hr_pos)
  have hε_half : ε ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hr_le hc.hCR_nn) hc.hCR_r0
  set θ := η / r
  have hθ_pos : 0 < θ := div_pos hη_pos hr_pos
  set a := θ / (1 + ε)
  set b := θ / (1 - ε)
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_left (le_of_lt hθ_pos) (by linarith) (by linarith)
  have hba_le : b - a ≤ (8 / 3) * ε * θ := by
    dsimp [a, b]
    have h1p : 1 + ε ≠ 0 := by linarith
    have h1m : 1 - ε ≠ 0 := by linarith
    have h1e2 : 1 - ε ^ 2 ≠ 0 := by nlinarith
    have hdiff : θ / (1 - ε) - θ / (1 + ε) = (2 * ε * θ) / (1 - ε ^ 2) := by
      field_simp [h1p, h1m, h1e2]; ring
    rw [hdiff]
    have hden : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith
    calc
      (2 * ε * θ) / (1 - ε ^ 2) ≤ (2 * ε * θ) / (3 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (8 / 3) * ε * θ := by ring
  -- Containment: if `p ∈ Δ`, then `r⁻¹ • p ∈ B1 ∪ B2 ∪ B3` on `unitShell6D`!
  let B1 : Set (R3 × R3) := {q | q ∈ unitShell6D ∧ a ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ b}
  let B2 : Set (R3 × R3) := {q | q ∈ unitShell6D ∧ a ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ b}
  let B3 : Set (R3 × R3) := {q | q ∈ unitShell6D ∧ a ≤ ‖q.1 - q.2‖ ∧ ‖q.1 - q.2‖ ≤ b}
  have hmem_bands : ∀ p ∈ Δ, r⁻¹ • p ∈ B1 ∪ B2 ∪ B3 := by
    intro p ⟨hp_symm, hp_shell⟩
    have hq_unit : r⁻¹ • p ∈ unitShell6D := by
      rw [← smul_mem_smul_set_iff₀ hr0, smul_unitShell6D hr_pos, smul_inv_smul₀ hr0]
      exact hp_shell
    have hm_le_r : max ‖p.1‖ ‖p.2‖ ≤ r := hp_shell.2
    have hm_le_r0 : max ‖p.1‖ ‖p.2‖ ≤ r0 := le_trans hm_le_r hr_le
    -- Relative error `(1 - ε) e_i ≤ d_i ≤ (1 + ε) e_i` for `i = 1, 2, 3`:
    have hd_bounds :
        ((1 - ε) * ‖p.1‖ ≤ d1 p ∧ d1 p ≤ (1 + ε) * ‖p.1‖) ∧
        ((1 - ε) * ‖p.2‖ ≤ d2 p ∧ d2 p ≤ (1 + ε) * ‖p.2‖) ∧
        ((1 - ε) * ‖p.1 - p.2‖ ≤ d3 p ∧ d3 p ≤ (1 + ε) * ‖p.1 - p.2‖) := by
      have h1 := hc.hrel1 p hm_le_r0
      have h2 := hc.hrel2 p hm_le_r0
      have h3 := hc.hrel3 p hm_le_r0
      have hmr_le : CR * max ‖p.1‖ ‖p.2‖ ≤ ε :=
        mul_le_mul_of_nonneg_left hm_le_r hc.hCR_nn
      have h1' : |d1 p - ‖p.1‖| ≤ ε * ‖p.1‖ :=
        le_trans h1 (mul_le_mul_of_nonneg_right hmr_le (norm_nonneg _))
      have h2' : |d2 p - ‖p.2‖| ≤ ε * ‖p.2‖ :=
        le_trans h2 (mul_le_mul_of_nonneg_right hmr_le (norm_nonneg _))
      have h3' : |d3 p - ‖p.1 - p.2‖| ≤ ε * ‖p.1 - p.2‖ :=
        le_trans h3 (mul_le_mul_of_nonneg_right hmr_le (norm_nonneg _))
      exact ⟨⟨by linarith [(abs_le.mp h1').1], by linarith [(abs_le.mp h1').2]⟩,
        ⟨by linarith [(abs_le.mp h2').1], by linarith [(abs_le.mp h2').2]⟩,
        ⟨by linarith [(abs_le.mp h3').1], by linarith [(abs_le.mp h3').2]⟩⟩
    -- First: ALL THREE edges satisfy `η / (1 + ε) ≤ e_i`:
    have hall_ge : η / (1 + ε) ≤ ‖p.1‖ ∧ η / (1 + ε) ≤ ‖p.2‖ ∧ η / (1 + ε) ≤ ‖p.1 - p.2‖ := by
      rcases hp_symm with ⟨hchart, _⟩ | ⟨heuc, _⟩
      · refine ⟨?_, ?_, ?_⟩
        · exact (div_le_iff₀ (by linarith)).mpr (by linarith [hchart.1, hd_bounds.1.2])
        · exact (div_le_iff₀ (by linarith)).mpr (by linarith [hchart.2.1, hd_bounds.2.1.2])
        · exact (div_le_iff₀ (by linarith)).mpr (by linarith [hchart.2.2, hd_bounds.2.2.2])
      · have hle_η : η / (1 + ε) ≤ η :=
          div_le_self (le_of_lt hη_pos) (by linarith)
        exact ⟨le_trans hle_η (le_of_lt heuc.1), le_trans hle_η (le_of_lt heuc.2.1),
          le_trans hle_η (le_of_lt heuc.2.2)⟩
    -- Second: AT LEAST ONE edge satisfies `e_i ≤ η / (1 - ε)`:
    have hex_le : ‖p.1‖ ≤ η / (1 - ε) ∨ ‖p.2‖ ≤ η / (1 - ε) ∨ ‖p.1 - p.2‖ ≤ η / (1 - ε) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hg1, hg2, hg3⟩
      have h1m_pos : 0 < 1 - ε := by linarith
      have hd1_gt : η < d1 p := by
        have := (div_lt_iff₀ h1m_pos).mp hg1
        linarith [hd_bounds.1.1]
      have hd2_gt : η < d2 p := by
        have := (div_lt_iff₀ h1m_pos).mp hg2
        linarith [hd_bounds.2.1.1]
      have hd3_gt : η < d3 p := by
        have := (div_lt_iff₀ h1m_pos).mp hg3
        linarith [hd_bounds.2.2.1]
      have hη_le : η ≤ η / (1 - ε) :=
        le_div_self (le_of_lt hη_pos) h1m_pos (by linarith)
      have hin_chart : p ∈ chartTriCutoff d1 d2 d3 η := ⟨hd1_gt, hd2_gt, hd3_gt⟩
      have hin_euc : p ∈ eucTriCutoff η :=
        ⟨lt_of_le_of_lt hη_le hg1, lt_of_le_of_lt hη_le hg2, lt_of_le_of_lt hη_le hg3⟩
      rcases hp_symm with ⟨_, hne⟩ | ⟨_, hnc⟩
      · exact hne hin_euc
      · exact hnc hin_chart
    -- Convert to rescaled point `q = r⁻¹ • p`:
    have hnorm_q1 : ‖(r⁻¹ • p).1‖ = r⁻¹ * ‖p.1‖ := by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
    have hnorm_q2 : ‖(r⁻¹ • p).2‖ = r⁻¹ * ‖p.2‖ := by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
    have hnorm_q3 : ‖(r⁻¹ • p).1 - (r⁻¹ • p).2‖ = r⁻¹ * ‖p.1 - p.2‖ := by
      change ‖r⁻¹ • p.1 - r⁻¹ • p.2‖ = _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
    have ha_eq : r⁻¹ * (η / (1 + ε)) = a := by dsimp [a, θ]; ring
    have hb_eq : r⁻¹ * (η / (1 - ε)) = b := by dsimp [b, θ]; ring
    rcases hex_le with hle1 | hle2 | hle3
    · left; left
      refine ⟨hq_unit, ?_, ?_⟩
      · rw [hnorm_q1, ← ha_eq]; exact mul_le_mul_of_nonneg_left hall_ge.1 (by positivity)
      · rw [hnorm_q1, ← hb_eq]; exact mul_le_mul_of_nonneg_left hle1 (by positivity)
    · left; right
      refine ⟨hq_unit, ?_, ?_⟩
      · rw [hnorm_q2, ← ha_eq]; exact mul_le_mul_of_nonneg_left hall_ge.2.1 (by positivity)
      · rw [hnorm_q2, ← hb_eq]; exact mul_le_mul_of_nonneg_left hle2 (by positivity)
    · right
      refine ⟨hq_unit, ?_, ?_⟩
      · rw [hnorm_q3, ← ha_eq]; exact mul_le_mul_of_nonneg_left hall_ge.2.2 (by positivity)
      · rw [hnorm_q3, ← hb_eq]; exact mul_le_mul_of_nonneg_left hle3 (by positivity)
  have hempty_gt3 : 3 * r < η → Δ = ∅ := by
    intro h3r
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    have hθ_gt3 : 3 < θ := (lt_div_iff₀ hr_pos).mpr h3r
    have ha_gt2 : 2 < a := by
      dsimp [a]
      have h1e : 1 + ε ≤ 3 / 2 := by linarith
      calc
        (2 : ℝ) = 3 / (3 / 2) := by norm_num
        _ ≤ 3 / (1 + ε) := div_le_div_of_nonneg_left (by norm_num) (by linarith) h1e
        _ < θ / (1 + ε) := div_lt_div_of_pos_right hθ_gt3 (by linarith)
    rcases hmem_bands p hp with (⟨hq_u, hqa, _⟩ | ⟨hq_u, hqa, _⟩) | ⟨hq_u, hqa, _⟩
    · have : ‖(r⁻¹ • p).1‖ ≤ 1 := le_trans (le_max_left _ _) hq_u.2
      linarith
    · have : ‖(r⁻¹ • p).2‖ ≤ 1 := le_trans (le_max_right _ _) hq_u.2
      linarith
    · have h1 : ‖(r⁻¹ • p).1‖ ≤ 1 := le_trans (le_max_left _ _) hq_u.2
      have h2 : ‖(r⁻¹ • p).2‖ ≤ 1 := le_trans (le_max_right _ _) hq_u.2
      have h3 : ‖(r⁻¹ • p).1 - (r⁻¹ • p).2‖ ≤ 2 := by
        calc
          ‖(r⁻¹ • p).1 - (r⁻¹ • p).2‖ ≤ ‖(r⁻¹ • p).1‖ + ‖(r⁻¹ • p).2‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      linarith
  -- Rescale `Δ` to `r • (B1 ∪ B2 ∪ B3)` via `Measure.setIntegral_comp_smul_of_pos`:
  have hB_union_sub : B1 ∪ B2 ∪ B3 ⊆ unitShell6D := by
    rintro q ((hq | hq) | hq) <;> exact hq.1
  have hn1 : Measurable (fun q : R3 × R3 => ‖q.1‖) := (continuous_norm.comp continuous_fst).measurable
  have hn2 : Measurable (fun q : R3 × R3 => ‖q.2‖) := (continuous_norm.comp continuous_snd).measurable
  have hn3 : Measurable (fun q : R3 × R3 => ‖q.1 - q.2‖) := ((continuous_fst.sub continuous_snd).norm).measurable
  have hB1_m : MeasurableSet B1 :=
    (shell6D_measurable 1).inter ((measurableSet_le measurable_const hn1).inter (measurableSet_le hn1 measurable_const))
  have hB2_m : MeasurableSet B2 :=
    (shell6D_measurable 1).inter ((measurableSet_le measurable_const hn2).inter (measurableSet_le hn2 measurable_const))
  have hB3_m : MeasurableSet B3 :=
    (shell6D_measurable 1).inter ((measurableSet_le measurable_const hn3).inter (measurableSet_le hn3 measurable_const))
  have hΔ_sub_smul : Δ ⊆ r • (B1 ∪ B2 ∪ B3) := by
    intro p hp
    rw [mem_smul_set_iff_inv_smul_mem₀ hr0]
    exact hmem_bands p hp
  -- Pointwise `euclideanTriangleIntegrand p ≤ (16 π^2)^{-3} triSingKernel p`:
  have hpt_euc_sing : ∀ p : R3 × R3,
      euclideanTriangleIntegrand p ≤ (1 / (16 * Real.pi ^ 2) ^ 3) * triSingKernel p := by
    intro ⟨z, w⟩
    unfold euclideanTriangleIntegrand triSingKernel Ordered.Curvature.yukawaG
    dsimp only
    by_cases h0 : ‖z‖ = 0 ∨ ‖w‖ = 0 ∨ ‖z - w‖ = 0
    · rcases h0 with h | h | h
      · simp only [h, mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]; positivity
      · simp only [h, mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]; positivity
      · simp only [h, mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]; positivity
    · push Not at h0
      rw [div_pow, div_pow, div_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul]
      have hexp1 :
          Real.exp (((2 : ℕ) : ℝ) * -‖z‖) * Real.exp (((2 : ℕ) : ℝ) * -‖w‖) *
            Real.exp (((2 : ℕ) : ℝ) * -‖z - w‖) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z - w)]
      calc
        (Real.exp (((2 : ℕ) : ℝ) * -‖z‖) / (4 * Real.pi * ‖z‖) ^ 2) *
            (Real.exp (((2 : ℕ) : ℝ) * -‖w‖) / (4 * Real.pi * ‖w‖) ^ 2) *
            (Real.exp (((2 : ℕ) : ℝ) * -‖z - w‖) / (4 * Real.pi * ‖z - w‖) ^ 2)
            = (1 / (16 * Real.pi ^ 2) ^ 3) *
                (Real.exp (((2 : ℕ) : ℝ) * -‖z‖) * Real.exp (((2 : ℕ) : ℝ) * -‖w‖) *
                  Real.exp (((2 : ℕ) : ℝ) * -‖z - w‖)) *
                (1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)) := by ring
        _ ≤ (1 / (16 * Real.pi ^ 2) ^ 3) * 1 * (1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (by positivity)
        _ = (1 / (16 * Real.pi ^ 2) ^ 3) * (1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)) := by ring
  -- Scale invariance on `r • (B1 ∪ B2 ∪ B3)`:
  have hsmul_int :
      IntegrableOn triSingKernel (r • (B1 ∪ B2 ∪ B3)) (volume : Measure (R3 × R3)) :=
    (integrableOn_and_setIntegral_triSingKernel_shell6D hr_pos).1.mono_set (by
      rw [← smul_unitShell6D hr_pos]
      exact smul_set_mono hB_union_sub)
  have hsmul_eq :
      (∫ p in r • (B1 ∪ B2 ∪ B3), triSingKernel p) =
        ∫ q in B1 ∪ B2 ∪ B3, triSingKernel q := by
    have hscale_pt : ∀ q : R3 × R3, triSingKernel (r • q) = (r ^ 6)⁻¹ * triSingKernel q := by
      intro ⟨z, w⟩
      unfold triSingKernel
      simp only [Prod.smul_fst, Prod.smul_snd]
      rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos)]
      ring
    have hhaar := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (R3 × R3)))
      triSingKernel (B1 ∪ B2 ∪ B3) hr_pos
    rw [finrank_R3_prod, smul_eq_mul] at hhaar
    have hlhs :
        (∫ q in B1 ∪ B2 ∪ B3, triSingKernel (r • q)) =
          (r ^ 6)⁻¹ * ∫ q in B1 ∪ B2 ∪ B3, triSingKernel q := by
      have hc' : (fun q : R3 × R3 => triSingKernel (r • q)) = fun q => (r ^ 6)⁻¹ * triSingKernel q := by
        ext q; exact hscale_pt q
      rw [hc', integral_const_mul]
    rw [hlhs] at hhaar
    exact (mul_right_inj' (inv_ne_zero (pow_ne_zero 6 hr0))).mp hhaar.symm
  have hb1 := unitShell6D_band1_bound ha_nn hab
  have hb2 := unitShell6D_band2_bound ha_nn hab
  have hb3 := unitShell6D_band3_bound ha_nn hab
  have h3bands_le :
      (∫ q in B1 ∪ B2 ∪ B3, triSingKernel q) ≤ 5120 * Real.pi ^ 2 * (b - a) := by
    have hu_int : IntegrableOn triSingKernel (B1 ∪ B2 ∪ B3) :=
      integrableOn_and_setIntegral_triSingKernel_unitShell6D.1.mono_set hB_union_sub
    have hpt_u : ∀ q : R3 × R3,
        (B1 ∪ B2 ∪ B3).indicator triSingKernel q ≤
          B1.indicator triSingKernel q + B2.indicator triSingKernel q + B3.indicator triSingKernel q := by
      intro q
      have h1_nn : 0 ≤ B1.indicator triSingKernel q :=
        indicator_nonneg (fun _ _ => triSingKernel_nonneg _) q
      have h2_nn : 0 ≤ B2.indicator triSingKernel q :=
        indicator_nonneg (fun _ _ => triSingKernel_nonneg _) q
      have h3_nn : 0 ≤ B3.indicator triSingKernel q :=
        indicator_nonneg (fun _ _ => triSingKernel_nonneg _) q
      by_cases hq : q ∈ B1 ∪ B2 ∪ B3
      · simp only [hq, indicator_of_mem]
        rcases hq with (hq1 | hq2) | hq3
        · simp only [hq1, indicator_of_mem]; linarith
        · simp only [hq2, indicator_of_mem]; linarith
        · simp only [hq3, indicator_of_mem]; linarith
      · simp only [hq, not_false_eq_true, indicator_of_notMem]; linarith
    have hi1 := (integrable_indicator_iff hB1_m).mpr hb1.1
    have hi2 := (integrable_indicator_iff hB2_m).mpr hb2.1
    have hi3 := (integrable_indicator_iff hB3_m).mpr hb3.1
    have hi12 : Integrable (fun q => B1.indicator triSingKernel q + B2.indicator triSingKernel q) :=
      hi1.add hi2
    rw [← integral_indicator ((hB1_m.union hB2_m).union hB3_m)]
    calc
      (∫ q, (B1 ∪ B2 ∪ B3).indicator triSingKernel q)
          ≤ ∫ q, (B1.indicator triSingKernel q + B2.indicator triSingKernel q +
              B3.indicator triSingKernel q) :=
            integral_mono ((integrable_indicator_iff ((hB1_m.union hB2_m).union hB3_m)).mpr hu_int)
              (hi12.add hi3) hpt_u
      _ = (∫ q in B1, triSingKernel q) + (∫ q in B2, triSingKernel q) +
            (∫ q in B3, triSingKernel q) := by
          rw [integral_add hi12 hi3, integral_add hi1 hi2,
            integral_indicator hB1_m, integral_indicator hB2_m, integral_indicator hB3_m]
      _ ≤ 2048 * Real.pi ^ 2 * (b - a) + 2048 * Real.pi ^ 2 * (b - a) +
            1024 * Real.pi ^ 2 * (b - a) :=
          add_le_add (add_le_add hb1.2 hb2.2) hb3.2
      _ = 5120 * Real.pi ^ 2 * (b - a) := by ring
  have hΔ_le_ba :
      (∫ p in Δ, euclideanTriangleIntegrand p) ≤
        (5120 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (b - a) := by
    calc
      (∫ p in Δ, euclideanTriangleIntegrand p)
          ≤ ∫ p in Δ, (1 / (16 * Real.pi ^ 2) ^ 3) * triSingKernel p :=
            setIntegral_mono hΔ_int ((hsmul_int.mono_set hΔ_sub_smul).const_mul _) hpt_euc_sing
      _ ≤ ∫ p in r • (B1 ∪ B2 ∪ B3), (1 / (16 * Real.pi ^ 2) ^ 3) * triSingKernel p :=
          setIntegral_mono_set (hsmul_int.const_mul _)
            (Filter.Eventually.of_forall fun p =>
              mul_nonneg (by positivity) (triSingKernel_nonneg p))
            (Filter.Eventually.of_forall hΔ_sub_smul)
      _ = (1 / (16 * Real.pi ^ 2) ^ 3) * ∫ q in B1 ∪ B2 ∪ B3, triSingKernel q := by
          rw [integral_const_mul, hsmul_eq]
      _ ≤ (1 / (16 * Real.pi ^ 2) ^ 3) * (5120 * Real.pi ^ 2 * (b - a)) :=
          mul_le_mul_of_nonneg_left h3bands_le (by positivity)
      _ = (5120 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (b - a) := by ring
  refine ⟨hΔ_int, hempty_gt3, ?_, ?_⟩
  · -- Uniform `O_R(r)` bound: if `3 r < η`, `Δ = ∅` (integral `0`); if `η ≤ 3 r`, `θ ≤ 3` so `b - a ≤ 8 ε = 8 C_R r`:
    by_cases h3r : 3 * r < η
    · rw [hempty_gt3 h3r, setIntegral_empty]
      have : 0 ≤ CR := hc.hCR_nn
      positivity
    · push Not at h3r
      have hθ3 : θ ≤ 3 := (div_le_iff₀ hr_pos).mpr h3r
      have hba_8r : b - a ≤ 8 * CR * r := by
        calc
          b - a ≤ (8 / 3) * ε * θ := hba_le
          _ ≤ (8 / 3) * ε * 3 := mul_le_mul_of_nonneg_left hθ3 (by positivity)
          _ = 8 * CR * r := by dsimp [ε]; ring
      calc
        (∫ p in Δ, euclideanTriangleIntegrand p)
            ≤ (5120 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (8 * CR * r) :=
              le_trans hΔ_le_ba (mul_le_mul_of_nonneg_left hba_8r (by positivity))
        _ = ((40960 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR) * r := by ring
  · -- Fixed-shell `O_R(η)` bound: `ε * θ = (C_R * r) * (η / r) = C_R * η`!
    have hεθ : ε * θ = CR * η := by
      dsimp [ε, θ]
      field_simp [hr0]
    have hba_η : b - a ≤ (8 / 3) * CR * η := by
      calc
        b - a ≤ (8 / 3) * (ε * θ) := by linarith [hba_le]
        _ = (8 / 3) * CR * η := by rw [hεθ]; ring
    calc
      (∫ p in Δ, euclideanTriangleIntegrand p)
          ≤ (5120 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * ((8 / 3) * CR * η) :=
            le_trans hΔ_le_ba (mul_le_mul_of_nonneg_left hba_η (by positivity))
      _ ≤ ((13654 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR) * η := by
          have hnn : 0 ≤ (Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR * η :=
            mul_nonneg (mul_nonneg (by positivity) hc.hCR_nn) (le_of_lt hη_pos)
          have h1 :
              (5120 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * ((8 / 3) * CR * η) =
                (5120 * (8 / 3 : ℝ)) * ((Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR * η) := by ring
          have h2 :
              ((13654 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR) * η =
                (13654 : ℝ) * ((Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR * η) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (by norm_num) hnn

theorem mismatched_cutoff_near_diagonal_tendsto_zero
    {d1 d2 d3 : R3 × R3 → ℝ} {Ω_dom : Set (R3 × R3)} {CR r0 cLo cHi : ℝ}
    (hc : SmoothChartEdgeCutoffs d1 d2 d3 Ω_dom CR r0 cLo cHi) :
    Filter.Tendsto
      (fun η : ℝ =>
        ∫ p in (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ r0},
          euclideanTriangleIntegrand p)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hr0_pos := hc.hr0_pos
  set C1 := (40960 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR
  set C2 := (13654 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * CR
  have hC1_nn : 0 ≤ C1 := mul_nonneg (by positivity) hc.hCR_nn
  have hC2_nn : 0 ≤ C2 := mul_nonneg (by positivity) hc.hCR_nn
  let sn : ℕ → Set (R3 × R3) := fun n => shell6D ((2 : ℝ)⁻¹ ^ n * r0)
  have hsn_disj : Pairwise (fun i j => Disjoint (sn i) (sn j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    dsimp [sn, shell6D] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
      have hhalf : ((2 : ℝ)⁻¹ ^ i * r0) / 2 = (2 : ℝ)⁻¹ ^ (i + 1) * r0 := by ring
      have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hr0_pos)
      linarith
    · have hpow : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
      have hhalf : ((2 : ℝ)⁻¹ ^ j * r0) / 2 = (2 : ℝ)⁻¹ ^ (j + 1) * r0 := by ring
      have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hr0_pos)
      linarith
  have hcover_r0 : (⋃ n : ℕ, sn n) = {p : R3 × R3 | 0 < max ‖p.1‖ ‖p.2‖ ∧ max ‖p.1‖ ‖p.2‖ ≤ r0} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hlo, hhi⟩
      have hpow_le : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : 0 < ((2 : ℝ)⁻¹ ^ n * r0) / 2 := by positivity
      exact ⟨lt_trans hpos hlo, le_trans hhi (by simpa using mul_le_mul_of_nonneg_right hpow_le (le_of_lt hr0_pos))⟩
    · rintro ⟨hm_pos, hm_r0⟩
      set m := max ‖p.1‖ ‖p.2‖
      have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < m / r0 := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hm_pos hr0_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
        exact ⟨k, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hk⟩
      classical
      let n := Nat.find hex
      have hn_lt : (2 : ℝ)⁻¹ ^ (n + 1) < m / r0 := Nat.find_spec hex
      have hn_le : m / r0 ≤ (2 : ℝ)⁻¹ ^ n := by
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · simp only [hn0, pow_zero]; exact (div_le_one hr0_pos).mpr hm_r0
        · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn_pos)
          have hkn : k < n := by omega
          have hnot := Nat.find_min hex hkn
          push Not at hnot
          rwa [hk_eq]
      refine ⟨n, ?_, ?_⟩
      · have h1 : (2 : ℝ)⁻¹ ^ (n + 1) * r0 < m := (lt_div_iff₀ hr0_pos).mp hn_lt
        have h2 : ((2 : ℝ)⁻¹ ^ n * r0) / 2 = (2 : ℝ)⁻¹ ^ (n + 1) * r0 := by ring
        linarith
      · exact (div_le_iff₀ hr0_pos).mp hn_le
  -- Note `(0, 0) ∉ chartTriCutoff η ∆ eucTriCutoff η` for `η > 0` because `d_i(0, 0) = 0 ≤ η` and `e_i(0, 0) = 0 ≤ η`!
  have hzero_not_symm : ∀ η : ℝ, 0 < η →
      ((chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ r0}) =
        ⋃ n : ℕ, ((chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ sn n) := by
    intro η hη
    rw [← inter_iUnion, hcover_r0]
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hsym, hm⟩ => ⟨hsym, ?_, hm⟩, fun ⟨hsym, _, hm⟩ => ⟨hsym, hm⟩⟩
    by_contra hnp
    push Not at hnp
    have hp1_0 : ‖p.1‖ = 0 := le_antisymm (le_trans (le_max_left _ _) hnp) (norm_nonneg _)
    have hd1_0 : d1 p = 0 := by
      have hcomp := hc.hcomp1 p (hc.hnear_sub hm)
      rw [hp1_0, mul_zero, mul_zero] at hcomp
      linarith
    rcases hsym with ⟨hch, _⟩ | ⟨heu, _⟩
    · have := hch.1; linarith
    · have := heu.1; linarith
  -- ε-N convergence proof as `η ↓ 0`:
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one
    (div_pos (half_pos hε) (by positivity : 0 < 2 * (C1 * r0 + 1)))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  set δ := min 1 ((ε / 2) / (((N : ℝ) + 1) * (C2 + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun η hη_pos hη_dist => ?_⟩
  have hη : 0 < η := hη_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hη] at hη_dist
  set S_near : Set (R3 × R3) :=
    (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ r0}
  have hnn_int : 0 ≤ ∫ p in S_near, euclideanTriangleIntegrand p :=
    integral_nonneg fun p => euclideanTriangleIntegrand_nonneg p
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  -- Each piece `Δ_n = (chart ∆ euc) ∩ sn n` is integrable and bounded by `min (C1 r_n) (C2 η)`:
  let Δn : ℕ → Set (R3 × R3) := fun n => (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ sn n
  have hΔn_meas : ∀ n, MeasurableSet (Δn n) := fun n =>
    ((chartTriCutoff_measurable hc.hd1_meas hc.hd2_meas hc.hd3_meas η).symmDiff
      (eucTriCutoff_measurable η)).inter (shell6D_measurable _)
  have hΔn_disj : Pairwise (fun i j => Disjoint (Δn i) (Δn j)) := fun i j hij =>
    (hsn_disj hij).mono inter_subset_right inter_subset_right
  have hΔn_bounds : ∀ n : ℕ,
      IntegrableOn euclideanTriangleIntegrand (Δn n) ∧
        (∫ p in Δn n, euclideanTriangleIntegrand p) ≤ C1 * ((2 : ℝ)⁻¹ ^ n * r0) ∧
        (∫ p in Δn n, euclideanTriangleIntegrand p) ≤ C2 * η := by
    intro n
    have hrn_pos : 0 < (2 : ℝ)⁻¹ ^ n * r0 := by positivity
    have hrn_le : (2 : ℝ)⁻¹ ^ n * r0 ≤ r0 := by
      have : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simpa using mul_le_mul_of_nonneg_right this (le_of_lt hr0_pos)
    have hb := mismatched_cutoff_shell_bounds hc hrn_pos hrn_le hη
    exact ⟨hb.1, hb.2.2.1, hb.2.2.2⟩
  have hgeom_dom : Summable (fun n : ℕ => C1 * r0 * (2 : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_le : ∀ n : ℕ,
      (∫ p in Δn n, ‖euclideanTriangleIntegrand p‖) ≤ C1 * r0 * (2 : ℝ)⁻¹ ^ n := by
    intro n
    have heq : (∫ p in Δn n, ‖euclideanTriangleIntegrand p‖) =
        ∫ p in Δn n, euclideanTriangleIntegrand p :=
      setIntegral_congr_fun (hΔn_meas n) fun p _ =>
        Real.norm_of_nonneg (euclideanTriangleIntegrand_nonneg p)
    rw [heq]
    linarith [(hΔn_bounds n).2.1]
  have hsum_norm : Summable (fun n : ℕ => ∫ p in Δn n, ‖euclideanTriangleIntegrand p‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hnorm_le hgeom_dom
  have hunion_int : IntegrableOn euclideanTriangleIntegrand (⋃ n : ℕ, Δn n) :=
    integrableOn_iUnion_of_summable_integral_norm (fun n => (hΔn_bounds n).1) hsum_norm
  change (∫ p in S_near, euclideanTriangleIntegrand p) < ε
  have hS_eq : S_near = ⋃ n : ℕ, Δn n := hzero_not_symm η hη
  rw [hS_eq, integral_iUnion hΔn_meas hΔn_disj hunion_int]
  have hsum_raw : Summable (fun n : ℕ => ∫ p in Δn n, euclideanTriangleIntegrand p) :=
    Summable.of_nonneg_of_le
      (fun _ => integral_nonneg fun p => euclideanTriangleIntegrand_nonneg p)
      (fun n => by linarith [(hΔn_bounds n).2.1]) hgeom_dom
  rw [← Summable.sum_add_tsum_nat_add N hsum_raw]
  -- Head `n < N`: `∑_{n < N} ≤ N * (C2 * η) < ε / 2`:
  have hhead : (∑ n ∈ Finset.range N, ∫ p in Δn n, euclideanTriangleIntegrand p) < ε / 2 := by
    have hle :
        (∑ n ∈ Finset.range N, ∫ p in Δn n, euclideanTriangleIntegrand p) ≤ (N : ℝ) * (C2 * η) := by
      calc
        (∑ n ∈ Finset.range N, ∫ p in Δn n, euclideanTriangleIntegrand p)
            ≤ ∑ _ ∈ Finset.range N, (C2 * η) :=
              Finset.sum_le_sum fun n _ => (hΔn_bounds n).2.2
        _ = (N : ℝ) * (C2 * η) := by simp
    have hη_lt : η < (ε / 2) / (((N : ℝ) + 1) * (C2 + 1)) :=
      lt_of_lt_of_le hη_dist (min_le_right _ _)
    have hprod_lt :
        (N : ℝ) * (C2 * η) < (((N : ℝ) + 1) * (C2 + 1)) * ((ε / 2) / (((N : ℝ) + 1) * (C2 + 1))) := by
      have h1 : (N : ℝ) * C2 ≤ ((N : ℝ) + 1) * (C2 + 1) := by nlinarith
      calc
        (N : ℝ) * (C2 * η) = ((N : ℝ) * C2) * η := by ring
        _ ≤ (((N : ℝ) + 1) * (C2 + 1)) * η :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hη)
        _ < (((N : ℝ) + 1) * (C2 + 1)) * ((ε / 2) / (((N : ℝ) + 1) * (C2 + 1))) :=
            mul_lt_mul_of_pos_left hη_lt (by positivity)
    have hcancel :
        (((N : ℝ) + 1) * (C2 + 1)) * ((ε / 2) / (((N : ℝ) + 1) * (C2 + 1))) = ε / 2 :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  -- Tail `n ≥ N`: `∑' k, ∫ Δn (k + N) ≤ C1 * r0 * 2^{-N} * 2 < ε / 2`:
  have htail : (∑' k : ℕ, ∫ p in Δn (k + N), euclideanTriangleIntegrand p) < ε / 2 := by
    have hshift_sum : Summable (fun k : ℕ => ∫ p in Δn (k + N), euclideanTriangleIntegrand p) :=
      (summable_nat_add_iff N).mpr hsum_raw
    have hshift_dom : Summable (fun k : ℕ => (C1 * r0 * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hstep : ∀ k : ℕ,
        (∫ p in Δn (k + N), euclideanTriangleIntegrand p) ≤
          (C1 * r0 * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k := by
      intro k
      have hb := (hΔn_bounds (k + N)).2.1
      have hpow : (2 : ℝ)⁻¹ ^ (k + N) = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ k := by rw [pow_add]; ring
      linarith [show C1 * ((2 : ℝ)⁻¹ ^ (k + N) * r0) = (C1 * r0 * (2 : ℝ)⁻¹ ^ N) * (2 : ℝ)⁻¹ ^ k by
        rw [hpow]; ring]
    have hle := Summable.tsum_le_tsum hstep hshift_sum hshift_dom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    have hN_mul : (2 * (C1 * r0 + 1)) * (2 : ℝ)⁻¹ ^ N < ε / 2 :=
      (lt_div_iff₀' (by positivity)).mp hN_pow
    have hcr : C1 * r0 * (2 : ℝ)⁻¹ ^ N * (1 - (2 : ℝ)⁻¹)⁻¹ ≤ (2 * (C1 * r0 + 1)) * (2 : ℝ)⁻¹ ^ N := by
      have : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
      rw [this]
      have : 0 ≤ (2 : ℝ)⁻¹ ^ N := by positivity
      nlinarith
    linarith
  linarith

theorem mismatched_cutoff_far_region_O_eta
    {d1 d2 d3 : R3 × R3 → ℝ} {Ω_dom : Set (R3 × R3)} {CR r0 cLo cHi : ℝ}
    (hc : SmoothChartEdgeCutoffs d1 d2 d3 Ω_dom CR r0 cLo cHi)
    {η : ℝ} (hη_pos : 0 < η) (hη_small : η ≤ cLo * r0 / 4) :
    let Δ_far : Set (R3 × R3) :=
      (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ ({p | r0 < max ‖p.1‖ ‖p.2‖} ∩ Ω_dom)
    IntegrableOn euclideanTriangleIntegrand Δ_far (volume : Measure (R3 × R3)) ∧
      (∫ p in Δ_far, euclideanTriangleIntegrand p) ≤
        (1 / (96 * Real.pi ^ 4 * r0 ^ 2 * cLo)) * η := by
  intro Δ_far
  have hm_meas : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  have hΔ_meas : MeasurableSet Δ_far :=
    ((chartTriCutoff_measurable hc.hd1_meas hc.hd2_meas hc.hd3_meas η).symmDiff
      (eucTriCutoff_measurable η)).inter
      ((measurableSet_lt measurable_const hm_meas).inter hc.hΩ_meas)
  have hΔ_int : IntegrableOn euclideanTriangleIntegrand Δ_far :=
    (integrableOn_and_euclidean_triangle_exponential_tail_R3 hc.hr0_pos).1.mono_set
      fun _ hp => hp.2.1
  refine ⟨hΔ_int, ?_⟩
  set ρ := η / cLo
  have hcLo_pos := hc.hcLo_pos
  have hρ_pos : 0 < ρ := div_pos hη_pos hcLo_pos
  have hρ_le : ρ ≤ r0 / 4 := by
    dsimp [ρ]
    calc
      η / cLo ≤ (cLo * r0 / 4) / cLo := div_le_div_of_nonneg_right hη_small (le_of_lt hcLo_pos)
      _ = r0 / 4 := by field_simp [ne_of_gt hcLo_pos]
  -- Every `p ∈ Δ_far` has `‖p.1‖ ≤ ρ ∨ ‖p.2‖ ≤ ρ ∨ ‖p.1 - p.2‖ ≤ ρ`:
  have hfar_cases : ∀ p ∈ Δ_far, ‖p.1‖ ≤ ρ ∨ ‖p.2‖ ≤ ρ ∨ ‖p.1 - p.2‖ ≤ ρ := by
    intro p ⟨hsym, _, hp_dom⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have hd1_gt : η < d1 p := by
      have := (div_lt_iff₀' hcLo_pos).mp h1
      exact lt_of_lt_of_le this (hc.hcomp1 p hp_dom).1
    have hd2_gt : η < d2 p := by
      have := (div_lt_iff₀' hcLo_pos).mp h2
      exact lt_of_lt_of_le this (hc.hcomp2 p hp_dom).1
    have hd3_gt : η < d3 p := by
      have := (div_lt_iff₀' hcLo_pos).mp h3
      exact lt_of_lt_of_le this (hc.hcomp3 p hp_dom).1
    have hη_le_ρ : η ≤ ρ := le_div_self (le_of_lt hη_pos) hcLo_pos hc.hcLo_le1
    have hin_ch : p ∈ chartTriCutoff d1 d2 d3 η := ⟨hd1_gt, hd2_gt, hd3_gt⟩
    have hin_eu : p ∈ eucTriCutoff η :=
      ⟨lt_of_le_of_lt hη_le_ρ h1, lt_of_le_of_lt hη_le_ρ h2, lt_of_le_of_lt hη_le_ρ h3⟩
    rcases hsym with ⟨_, hne⟩ | ⟨_, hnc⟩
    · exact hne hin_eu
    · exact hnc hin_ch
  -- Three integrable dominators on `R3 × R3`:
  set κ := 1 / (144 * Real.pi ^ 4 * r0 ^ 2)
  have hκ_nn : 0 ≤ κ := by dsimp [κ]; positivity
  have hG2 := integrable_and_integral_yukawaG_sq_R3 0
  simp only [sub_zero] at hG2
  have hcb_ρ := integrableOn_and_setIntegral_inv_sq_closedBall_R3 0 (le_of_lt hρ_pos)
  simp only [sub_zero] at hcb_ρ
  let dom1 : R3 × R3 → ℝ := fun p =>
    (κ * (closedBall (0 : R3) ρ).indicator (fun z => 1 / ‖z‖ ^ 2) p.1) *
      (Ordered.Curvature.yukawaG ‖p.2‖) ^ 2
  have hdom1_int1 : Integrable (fun z : R3 => κ * (closedBall (0 : R3) ρ).indicator (fun u => 1 / ‖u‖ ^ 2) z) :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr hcb_ρ.1).const_mul κ
  have hdom1_int : Integrable dom1 ((volume : Measure R3).prod volume) :=
    hdom1_int1.mul_prod hG2.1
  have hdom1_val :
      (∫ p, dom1 p ∂((volume : Measure R3).prod volume)) =
        (1 / (288 * Real.pi ^ 4 * r0 ^ 2 * cLo)) * η := by
    dsimp [dom1]
    rw [integral_prod_mul
        (fun z : R3 => κ * (closedBall (0 : R3) ρ).indicator (fun u => 1 / ‖u‖ ^ 2) z)
        (fun w : R3 => (Ordered.Curvature.yukawaG ‖w‖) ^ 2),
      integral_const_mul, integral_indicator measurableSet_closedBall,
      hcb_ρ.2, hG2.2]
    dsimp [κ, ρ]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0_ne : r0 ≠ 0 := ne_of_gt hc.hr0_pos
    have hcLo_ne : cLo ≠ 0 := ne_of_gt hcLo_pos
    field_simp [hpi0, hr0_ne, hcLo_ne]
    ring
  let dom3 : R3 × R3 → ℝ := fun p =>
    κ * (Ordered.Curvature.yukawaG ‖p.1‖) ^ 2 *
      {q : R3 × R3 | ‖q.2 - q.1‖ ≤ ρ}.indicator (fun q => 1 / ‖q.2 - q.1‖ ^ 2) p
  have hset3_m : MeasurableSet {q : R3 × R3 | ‖q.2 - q.1‖ ≤ ρ} :=
    measurableSet_le ((continuous_snd.sub continuous_fst).norm).measurable measurable_const
  have hdom3_m : Measurable dom3 :=
    (measurable_const.mul
      ((((continuous_norm.comp continuous_fst).measurable.neg.exp).div
        (measurable_const.mul (continuous_norm.comp continuous_fst).measurable)).pow_const 2)).mul
      ((measurable_const.div ((((continuous_snd.sub continuous_fst).norm).measurable).pow_const 2)).indicator
        hset3_m)
  have hdom3_nn : ∀ p, 0 ≤ dom3 p := fun p =>
    mul_nonneg (mul_nonneg hκ_nn (sq_nonneg _))
      (indicator_nonneg (fun _ _ => by positivity) p)
  have hdom3_row : ∀ z : R3,
      Integrable (fun w : R3 => dom3 (z, w)) (volume : Measure R3) ∧
        (∫ w : R3, dom3 (z, w)) = (4 * Real.pi * ρ * κ) * (Ordered.Curvature.yukawaG ‖z‖) ^ 2 := by
    intro z
    have hcb_z := integrableOn_and_setIntegral_inv_sq_closedBall_R3 z (le_of_lt hρ_pos)
    have hrow_eq :
        (fun w : R3 => dom3 (z, w)) =
          fun w => (κ * (Ordered.Curvature.yukawaG ‖z‖) ^ 2) *
            (closedBall z ρ).indicator (fun w' => 1 / ‖w' - z‖ ^ 2) w := by
      ext w
      dsimp [dom3]
      by_cases hw : ‖w - z‖ ≤ ρ
      · have hw_cb : w ∈ closedBall z ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
        simp [hw, hw_cb]
      · have hw_cb : w ∉ closedBall z ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
        simp [hw, hw_cb]
    rw [hrow_eq]
    refine ⟨((integrable_indicator_iff measurableSet_closedBall).mpr hcb_z.1).const_mul _, ?_⟩
    rw [integral_const_mul, integral_indicator measurableSet_closedBall, hcb_z.2]
    ring
  have hdom3_int : Integrable dom3 ((volume : Measure R3).prod volume) := by
    rw [integrable_prod_iff hdom3_m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => (hdom3_row z).1, ?_⟩
    refine (hG2.1.const_mul (4 * Real.pi * ρ * κ)).congr (Filter.Eventually.of_forall fun z => ?_)
    have heq : (∫ w : R3, ‖dom3 (z, w)‖) = ∫ w : R3, dom3 (z, w) :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => Real.norm_of_nonneg (hdom3_nn (z, w)))
    dsimp only
    rw [← (hdom3_row z).2, ← heq]
  have hdom3_val :
      (∫ p, dom3 p ∂((volume : Measure R3).prod volume)) =
        (1 / (288 * Real.pi ^ 4 * r0 ^ 2 * cLo)) * η := by
    rw [integral_prod dom3 hdom3_int]
    have hc' : (fun z : R3 => ∫ w : R3, dom3 (z, w)) =
        fun z => (4 * Real.pi * ρ * κ) * (Ordered.Curvature.yukawaG ‖z‖) ^ 2 := by
      ext z; exact (hdom3_row z).2
    rw [hc', integral_const_mul, hG2.2]
    dsimp [κ, ρ]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0_ne : r0 ≠ 0 := ne_of_gt hc.hr0_pos
    have hcLo_ne : cLo ≠ 0 := ne_of_gt hcLo_pos
    field_simp [hpi0, hr0_ne, hcLo_ne]
    ring
  -- Helper bound: for `0 ≤ t`, `(yukawaG t)^2 ≤ 1 / (16 π^2 t^2)`, and for `(3/4) r0 ≤ s`, `(yukawaG s)^2 ≤ 1 / (9 π^2 r0^2)`:
  have hG2_ub : ∀ t : ℝ, 0 ≤ t → (Ordered.Curvature.yukawaG t) ^ 2 ≤ 1 / (16 * Real.pi ^ 2 * t ^ 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Ordered.Curvature.yukawaG]
    · unfold Ordered.Curvature.yukawaG
      rw [div_pow, ← Real.exp_natCast_mul]
      have hexp1 : Real.exp (((2 : ℕ) : ℝ) * -t) ≤ 1 := by
        rw [← Real.exp_zero]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith
      calc
        Real.exp (((2 : ℕ) : ℝ) * -t) / (4 * Real.pi * t) ^ 2
            ≤ 1 / (4 * Real.pi * t) ^ 2 := div_le_div_of_nonneg_right hexp1 (by positivity)
        _ = 1 / (16 * Real.pi ^ 2 * t ^ 2) := by ring
  have hG2_far : ∀ s : ℝ, (3 / 4) * r0 ≤ s →
      (Ordered.Curvature.yukawaG s) ^ 2 ≤ 1 / (9 * Real.pi ^ 2 * r0 ^ 2) := by
    intro s hs
    have hr0_pos := hc.hr0_pos
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hs2 : ((3 / 4) * r0) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    calc
      (Ordered.Curvature.yukawaG s) ^ 2
          ≤ 1 / (16 * Real.pi ^ 2 * s ^ 2) := hG2_ub s (le_of_lt hs_pos)
      _ ≤ 1 / (16 * Real.pi ^ 2 * ((3 / 4) * r0) ^ 2) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hs2 (by positivity))
      _ = 1 / (9 * Real.pi ^ 2 * r0 ^ 2) := by ring
  have hdom1_nn : ∀ p, 0 ≤ dom1 p := fun p =>
    mul_nonneg (mul_nonneg hκ_nn (indicator_nonneg (fun _ _ => by positivity) p.1)) (sq_nonneg _)
  have hpt_far : ∀ p : R3 × R3,
      Δ_far.indicator euclideanTriangleIntegrand p ≤ dom1 p + dom1 p.swap + dom3 p := by
    intro ⟨z, w⟩
    by_cases hp : (z, w) ∈ Δ_far
    · have hp' := hp
      simp only [hp', indicator_of_mem, Prod.swap_prod_mk]
      have hm_gt : r0 < max ‖z‖ ‖w‖ := hp.2.1
      rcases hfar_cases (z, w) hp with hc1 | hc2 | hc3
      · -- `‖z‖ ≤ ρ ≤ r0 / 4`, so `‖w‖ > r0` and `‖z - w‖ ≥ (3/4) r0`:
        have hw_gt : r0 < ‖w‖ := by
          rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
        have hzw_ge : (3 / 4) * r0 ≤ ‖z - w‖ := by
          have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
            calc
              ‖w‖ = ‖z + (w - z)‖ := by abel_nf
              _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          rw [norm_sub_rev z w]
          linarith
        have hz_cb : z ∈ closedBall (0 : R3) ρ := by simp [mem_closedBall, dist_eq_norm, hc1]
        have h1 : euclideanTriangleIntegrand (z, w) ≤ dom1 (z, w) := by
          dsimp [euclideanTriangleIntegrand, dom1, κ]
          simp only [hz_cb, indicator_of_mem]
          have hu1 := hG2_ub ‖z‖ (norm_nonneg z)
          have hu3 := hG2_far ‖z - w‖ hzw_ge
          calc
            (Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
                (Ordered.Curvature.yukawaG ‖w‖) ^ 2 *
                (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2
                = ((Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
                    (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2) *
                    (Ordered.Curvature.yukawaG ‖w‖) ^ 2 := by ring
            _ ≤ ((1 / (16 * Real.pi ^ 2 * ‖z‖ ^ 2)) * (1 / (9 * Real.pi ^ 2 * r0 ^ 2))) *
                  (Ordered.Curvature.yukawaG ‖w‖) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hu1 hu3 (sq_nonneg _) (by positivity)) (sq_nonneg _)
            _ = (1 / (144 * Real.pi ^ 4 * r0 ^ 2) * (1 / ‖z‖ ^ 2)) *
                  (Ordered.Curvature.yukawaG ‖w‖) ^ 2 := by ring
        linarith [hdom1_nn (w, z), hdom3_nn (z, w)]
      · -- `‖w‖ ≤ ρ ≤ r0 / 4`, symmetric to case 1:
        have hz_gt : r0 < ‖z‖ := by
          rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
        have hzw_ge : (3 / 4) * r0 ≤ ‖z - w‖ := by
          have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
            calc
              ‖z‖ = ‖w + (z - w)‖ := by abel_nf
              _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
          linarith
        have hw_cb : w ∈ closedBall (0 : R3) ρ := by simp [mem_closedBall, dist_eq_norm, hc2]
        have h2 : euclideanTriangleIntegrand (z, w) ≤ dom1 (w, z) := by
          dsimp [euclideanTriangleIntegrand, dom1, κ]
          simp only [hw_cb, indicator_of_mem]
          have hu2 := hG2_ub ‖w‖ (norm_nonneg w)
          have hu3 := hG2_far ‖z - w‖ hzw_ge
          calc
            (Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
                (Ordered.Curvature.yukawaG ‖w‖) ^ 2 *
                (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2
                = ((Ordered.Curvature.yukawaG ‖w‖) ^ 2 *
                    (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2) *
                    (Ordered.Curvature.yukawaG ‖z‖) ^ 2 := by ring
            _ ≤ ((1 / (16 * Real.pi ^ 2 * ‖w‖ ^ 2)) * (1 / (9 * Real.pi ^ 2 * r0 ^ 2))) *
                  (Ordered.Curvature.yukawaG ‖z‖) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hu2 hu3 (sq_nonneg _) (by positivity)) (sq_nonneg _)
            _ = (1 / (144 * Real.pi ^ 4 * r0 ^ 2) * (1 / ‖w‖ ^ 2)) *
                  (Ordered.Curvature.yukawaG ‖z‖) ^ 2 := by ring
        linarith [hdom1_nn (z, w), hdom3_nn (z, w)]
      · -- `‖z - w‖ ≤ ρ ≤ r0 / 4`, so `‖w‖ ≥ (3/4) r0`:
        have hw_ge : (3 / 4) * r0 ≤ ‖w‖ := by
          rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩
          · have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
              calc
                ‖z‖ = ‖w + (z - w)‖ := by abel_nf
                _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
            linarith
          · linarith
        have hwz_ρ : (z, w) ∈ {q : R3 × R3 | ‖q.2 - q.1‖ ≤ ρ} := by
          simpa [norm_sub_rev z w] using hc3
        have h3 : euclideanTriangleIntegrand (z, w) ≤ dom3 (z, w) := by
          dsimp [euclideanTriangleIntegrand, dom3, κ]
          simp only [hwz_ρ, indicator_of_mem, norm_sub_rev w z]
          have hu2 := hG2_far ‖w‖ hw_ge
          have hu3 := hG2_ub ‖z - w‖ (norm_nonneg _)
          calc
            (Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
                (Ordered.Curvature.yukawaG ‖w‖) ^ 2 *
                (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2
                = (Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
                    ((Ordered.Curvature.yukawaG ‖w‖) ^ 2 *
                      (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2) := by ring
            _ ≤ (Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
                  ((1 / (9 * Real.pi ^ 2 * r0 ^ 2)) * (1 / (16 * Real.pi ^ 2 * ‖z - w‖ ^ 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hu2 hu3 (sq_nonneg _) (by positivity)) (sq_nonneg _)
            _ = 1 / (144 * Real.pi ^ 4 * r0 ^ 2) *
                  (Ordered.Curvature.yukawaG ‖z‖) ^ 2 * (1 / ‖z - w‖ ^ 2) := by ring
        linarith [hdom1_nn (z, w), hdom1_nn (w, z)]
    · simp only [hp, not_false_eq_true, indicator_of_notMem]
      exact add_nonneg (add_nonneg (hdom1_nn (z, w)) (hdom1_nn (w, z))) (hdom3_nn (z, w))
  have hdom1_swap :
      Integrable (fun p : R3 × R3 => dom1 p.swap) ((volume : Measure R3).prod volume) :=
    hdom1_int.swap
  have hdom12_int :
      Integrable (fun p : R3 × R3 => dom1 p + dom1 p.swap) ((volume : Measure R3).prod volume) :=
    hdom1_int.add hdom1_swap
  rw [← integral_indicator hΔ_meas]
  calc
    (∫ p, Δ_far.indicator euclideanTriangleIntegrand p)
        ≤ ∫ p, (dom1 p + dom1 p.swap + dom3 p) ∂((volume : Measure R3).prod volume) :=
          integral_mono ((integrable_indicator_iff hΔ_meas).mpr hΔ_int)
            (hdom12_int.add hdom3_int) hpt_far
    _ = (∫ p, dom1 p ∂((volume : Measure R3).prod volume)) +
          (∫ p, dom1 p.swap ∂((volume : Measure R3).prod volume)) +
          (∫ p, dom3 p ∂((volume : Measure R3).prod volume)) := by
        rw [integral_add hdom12_int hdom3_int, integral_add hdom1_int hdom1_swap]
    _ = 2 * (∫ p, dom1 p ∂((volume : Measure R3).prod volume)) +
          (∫ p, dom3 p ∂((volume : Measure R3).prod volume)) := by
        rw [integral_prod_swap]; ring
    _ = (1 / (96 * Real.pi ^ 4 * r0 ^ 2 * cLo)) * η := by
        rw [hdom1_val, hdom3_val]; ring

theorem mismatched_cutoff_full_tendsto_zero
    {d1 d2 d3 : R3 × R3 → ℝ} {Ω_dom : Set (R3 × R3)} {CR r0 cLo cHi : ℝ}
    (hc : SmoothChartEdgeCutoffs d1 d2 d3 Ω_dom CR r0 cLo cHi) :
    Filter.Tendsto
      (fun η : ℝ =>
        ∫ p in (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ Ω_dom,
          euclideanTriangleIntegrand p)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hnear := mismatched_cutoff_near_diagonal_tendsto_zero hc
  have hfar :
      Filter.Tendsto
        (fun η : ℝ =>
          ∫ p in (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩
              ({p | r0 < max ‖p.1‖ ‖p.2‖} ∩ Ω_dom),
            euclideanTriangleIntegrand p)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set Cfar := 1 / (96 * Real.pi ^ 4 * r0 ^ 2 * cLo)
    have hr0_pos := hc.hr0_pos
    have hcLo_pos := hc.hcLo_pos
    have hCfar_pos : 0 < Cfar := by dsimp [Cfar]; positivity
    set δ := min (cLo * r0 / 4) (ε / (Cfar + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, fun η hη_pos hη_dist => ?_⟩
    have hη : 0 < η := hη_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hη] at hη_dist
    have hη_small : η ≤ cLo * r0 / 4 := le_of_lt (lt_of_lt_of_le hη_dist (min_le_left _ _))
    have hη_ε : η < ε / (Cfar + 1) := lt_of_lt_of_le hη_dist (min_le_right _ _)
    have hb := (mismatched_cutoff_far_region_O_eta hc hη hη_small).2
    have hnn : 0 ≤ ∫ p in (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩
        ({p | r0 < max ‖p.1‖ ‖p.2‖} ∩ Ω_dom), euclideanTriangleIntegrand p :=
      integral_nonneg fun p => euclideanTriangleIntegrand_nonneg p
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc
      (∫ p in (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩
          ({p | r0 < max ‖p.1‖ ‖p.2‖} ∩ Ω_dom), euclideanTriangleIntegrand p)
          ≤ Cfar * η := hb
      _ ≤ (Cfar + 1) * η := by nlinarith
      _ < (Cfar + 1) * (ε / (Cfar + 1)) := mul_lt_mul_of_pos_left hη_ε (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Split `((chart ∆ euc) ∩ Ω_dom) = ((chart ∆ euc) ∩ {m ≤ r0}) ∪ ((chart ∆ euc) ∩ ({r0 < m} ∩ Ω_dom))`:
  have hsum := hnear.add hfar
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by have := hc.hcLo_pos; have := hc.hr0_pos; positivity :
      (0 : ℝ) < cLo * r0 / 4))] with η hη_pos hη_lt
  have hη : 0 < η := hη_pos
  have hη_small : η ≤ cLo * r0 / 4 := le_of_lt hη_lt
  set S_near : Set (R3 × R3) :=
    (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ r0}
  set S_far : Set (R3 × R3) :=
    (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ ({p | r0 < max ‖p.1‖ ‖p.2‖} ∩ Ω_dom)
  have hsplit :
      (chartTriCutoff d1 d2 d3 η ∆ eucTriCutoff η) ∩ Ω_dom = S_near ∪ S_far := by
    ext p
    simp only [S_near, S_far, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hsym, hdom⟩
      rcases le_or_gt (max ‖p.1‖ ‖p.2‖) r0 with hle | hgt
      · exact Or.inl ⟨hsym, hle⟩
      · exact Or.inr ⟨hsym, hgt, hdom⟩
    · rintro (⟨hsym, hle⟩ | ⟨hsym, _, hdom⟩)
      · exact ⟨hsym, hc.hnear_sub hle⟩
      · exact ⟨hsym, hdom⟩
  have hdisj : Disjoint S_near S_far := by
    rw [Set.disjoint_left]
    intro p h1 h2
    have hle : max ‖p.1‖ ‖p.2‖ ≤ r0 := h1.2
    have hgt : r0 < max ‖p.1‖ ‖p.2‖ := h2.2.1
    linarith
  have hm_meas : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  have hS_far_meas : MeasurableSet S_far :=
    ((chartTriCutoff_measurable hc.hd1_meas hc.hd2_meas hc.hd3_meas η).symmDiff
      (eucTriCutoff_measurable η)).inter
      ((measurableSet_lt measurable_const hm_meas).inter hc.hΩ_meas)
  -- `IntegrableOn` on `S_near` (since every point in `chart ∆ euc` has at least one edge `> η / cHi`, so `max ‖z‖ ‖w‖ > η / (2 cHi)`!):
  have hnear_int : IntegrableOn euclideanTriangleIntegrand S_near := by
    have hcHi_pos : 0 < cHi := lt_of_lt_of_le zero_lt_one hc.hcHi_ge1
    set δ0 := η / (2 * cHi)
    have hδ0_pos : 0 < δ0 := div_pos hη (by positivity)
    refine (integrableOn_and_euclidean_triangle_exponential_tail_R3 hδ0_pos).1.mono_set ?_
    intro p ⟨hsym, hm_le⟩
    dsimp only [mem_ofPred_eq]
    have hdom := hc.hnear_sub hm_le
    -- At least one edge `‖p.1‖ > η / cHi`: in fact ALL edges satisfy `> η / cHi`!
    have he1 : η / cHi < ‖p.1‖ := by
      rcases hsym with ⟨hch, _⟩ | ⟨heu, _⟩
      · exact (div_lt_iff₀' hcHi_pos).mpr (lt_of_lt_of_le hch.1 (hc.hcomp1 p hdom).2)
      · exact lt_of_le_of_lt (div_le_self (le_of_lt hη) hc.hcHi_ge1) heu.1
    have h1 : δ0 < η / cHi := by
      dsimp [δ0]
      exact div_lt_div_of_pos_left hη hcHi_pos (by linarith)
    exact lt_of_lt_of_le (lt_trans h1 he1) (le_max_left _ _)
  have hfar_int : IntegrableOn euclideanTriangleIntegrand S_far :=
    (mismatched_cutoff_far_region_O_eta hc hη hη_small).1
  rw [hsplit, setIntegral_union hdisj hS_far_meas hnear_int hfar_int]

/-- Symmetric-difference set-integral comparison: for any `IntegrableOn f A` and `IntegrableOn f B`
with `0 ≤ f`, `|(∫_A f) - (∫_B f)| ≤ ∫_{A ∆ B} f`. -/
theorem abs_setIntegral_sub_le_symmDiff
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {A B : Set α}
    (hf_nn : ∀ x, 0 ≤ f x)
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_int : IntegrableOn f A μ) (hB_int : IntegrableOn f B μ) :
    |(∫ x in A, f x ∂μ) - (∫ x in B, f x ∂μ)| ≤ ∫ x in A ∆ B, f x ∂μ := by
  have hA_split : A = (A ∩ B) ∪ (A \ B) := (inter_union_sdiff A B).symm
  have hB_split : B = (A ∩ B) ∪ (B \ A) := by
    rw [inter_comm A B]
    exact (inter_union_sdiff B A).symm
  have hint_AB : IntegrableOn f (A ∩ B) μ := hA_int.mono_set inter_subset_left
  have hint_AsB : IntegrableOn f (A \ B) μ := hA_int.mono_set sdiff_subset
  have hint_BsA : IntegrableOn f (B \ A) μ := hB_int.mono_set sdiff_subset
  have hA_eq : (∫ x in A, f x ∂μ) = (∫ x in A ∩ B, f x ∂μ) + (∫ x in A \ B, f x ∂μ) := by
    conv_lhs => rw [hA_split]
    exact setIntegral_union disjoint_inf_sdiff (hA_meas.diff hB_meas) hint_AB hint_AsB
  have hB_eq : (∫ x in B, f x ∂μ) = (∫ x in A ∩ B, f x ∂μ) + (∫ x in B \ A, f x ∂μ) := by
    conv_lhs => rw [hB_split]
    exact setIntegral_union (by rw [inter_comm]; exact disjoint_inf_sdiff)
      (hB_meas.diff hA_meas) hint_AB hint_BsA
  have hsym_eq :
      (∫ x in A ∆ B, f x ∂μ) = (∫ x in A \ B, f x ∂μ) + (∫ x in B \ A, f x ∂μ) := by
    change (∫ x in (A \ B) ∪ (B \ A), f x ∂μ) = _
    exact setIntegral_union disjoint_sdiff_sdiff (hB_meas.diff hA_meas) hint_AsB hint_BsA
  rw [hA_eq, hB_eq, hsym_eq]
  have h1_nn : 0 ≤ ∫ x in A \ B, f x ∂μ := integral_nonneg hf_nn
  have h2_nn : 0 ≤ ∫ x in B \ A, f x ∂μ := integral_nonneg hf_nn
  have hsub :
      ((∫ x in A ∩ B, f x ∂μ) + (∫ x in A \ B, f x ∂μ)) -
          ((∫ x in A ∩ B, f x ∂μ) + (∫ x in B \ A, f x ∂μ)) =
        (∫ x in A \ B, f x ∂μ) - (∫ x in B \ A, f x ∂μ) := by ring
  rw [hsub]
  exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn])

/-- General `η ↓ 0` limit Principle for Cutoff-Renormalized Row Differences:
if `|Δ(η)| ≤ B + err(η)` for small `η > 0` where `Δ(η) → Δ₀` and `err(η) → 0` as `η ↓ 0`, then
`|Δ₀| ≤ B`! -/
theorem abs_le_of_tendsto_add_o1
    {Δ err : ℝ → ℝ} {Δ0 B : ℝ}
    (hΔ : Filter.Tendsto Δ (nhdsWithin 0 (Ioi 0)) (nhds Δ0))
    (herr : Filter.Tendsto err (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hbound : ∀ᶠ η in nhdsWithin 0 (Ioi 0), |Δ η| ≤ B + err η) :
    |Δ0| ≤ B := by
  have habs : Filter.Tendsto (fun η => |Δ η|) (nhdsWithin 0 (Ioi 0)) (nhds |Δ0|) :=
    hΔ.abs
  have hrhs : Filter.Tendsto (fun η => B + err η) (nhdsWithin 0 (Ioi 0)) (nhds B) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  exact le_of_tendsto_of_tendsto habs hrhs hbound

end Ordered.Singular

end
