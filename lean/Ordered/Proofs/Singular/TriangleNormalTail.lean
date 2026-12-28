-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature
public import Ordered.Proofs.Singular.ShellIntegrals
public import Ordered.Proofs.Singular.FourthRowContinuum
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section

noncomputable section

namespace Ordered.Singular

/-!
# Section 19 Continuum Triangle-Row Kernel Comparison: `L^{4/3} → L^2` Schur, Geodesic Normal Coordinates, 6D Dyadic Shells, and Exponential Tails

This module formalizes the continuum triangle-row comparison of Section 19 (the paper):
1. **Continuum `L^{4/3} → L^2` Schur Pairing & Three-Edge Replacement (`|t_F - t_U| ≤ 6 c_0 c_2 c_{8/3}^4 R^{-2}`)**:
   * Full measure-theoretic `schur_L43_to_L2_pairing_continuum` on any `[SFinite μ]` measure space
     `(α, μ)` via Tonelli/Fubini and three continuum Cauchy–Schwarz steps, automatically proving
     `L^1(μ × μ)` integrability.
   * Full continuum `triangle_edge_replacement_continuum` (applying simultaneously to the uncutoff
     triangle and to any symmetric edge cutoff by domination) and product-cylinder opposite-edge
     shift invariance `cylinder_triangle_opposite_edge_shift` on `ℝ × S`.
2. **Geodesic Polar & Exponential-Map Chord Taylor Bounds on `ℝ × S_R^2`**:
   * Elementary derivative proofs of `u - u^3/6 ≤ sin u ≤ u`, `|sinc u - sinc v| ≤ (max |u| |v| / 3) |u - v|`,
     `u ≤ sinh u ≤ u + u^3/3` (`0 ≤ u ≤ 1/2`), and global chord lower bound `sin u ≥ (2/5) u` on `[0, π/2]`.
   * Explicit normal-coordinate sphere exponential map `sphereExpMap R : R3 → R3` (`‖sphereExpMap R z‖ = R`),
     cylinder chord distance `cylNormalDist R z w`, relative error `|cylNormalDist R z w - ‖z - w‖| ≤ (3/2)(m/R)^2 ‖z - w‖`
     for all three triangle edges (`z`, `w`, `z - w`), and Jacobian error `|normalProductJacobian R z w - 1| ≤ (1/3)(m/R)^2`,
     discharging all Taylor assumptions of `Ordered.Curvature.normal_coords_triangle_pointwise_error`!
3. **6D Singular Integrability Across Dyadic Shells & Exponential Tails**:
   * Disjoint-singularities bound `∫_{unitShell6D} (‖z‖^2 ‖w‖^2 ‖z - w‖^2)^{-1} ≤ 1024 π^2`.
   * Exact 6D `r^6 * r^{-6} = 1` scale invariance across all shells `shell6D r` (`r > 0`).
   * Global 6D integrability on `ℝ³ × ℝ³` of `m^2 (1 + m) e^{-m/2} / (‖z‖^2 ‖w‖^2 ‖z - w‖^2)` and
     uniform-in-cutoff `O(R^{-2})` normal-region triangle comparison on `{m ≤ c_0 R}`.
   * Unconditional 6D exponential tail bound on `{max ‖z‖ ‖w‖ > L}` for the Euclidean `G` triangle
     and continuum `L^{4/3} → L^2` exponential tail bound on `{max(d_g) > c_0 R}` for the cylinder
     `U` triangle.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

instance instIsAddHaarMeasureVolumeR3Prod :
    Measure.IsAddHaarMeasure (volume : Measure (R3 × R3)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure R3).prod (volume : Measure R3))
  infer_instance

/-! ## 1. Continuum `L^{4/3} → L^2` Schur Pairing and Three-Edge Replacement -/

/-- **Continuum `L^{4/3} → L^2` Schur Pairing Bound (the paper §19)**:
on any `[SFinite μ]` measure space `(α, μ)`, if `u, v : α → ℝ` and `A : α → α → ℝ` are nonnegative
and measurable, `∫ u^2 ≤ U2`, `∫ v^{4/3} ≤ V43`, and all `L^{4/3}` rows and columns of `A` are
integrable and bounded by `M43`, then `(x, y) ↦ u x * A x y * v y` is `Integrable` on `μ.prod μ`
and `(∫ p, u p.1 * A p.1 p.2 * v p.2 ∂(μ.prod μ))^2 ≤ U2 * (M43 * V43) * √(M43 * V43)`. -/
theorem schur_L43_to_L2_pairing_continuum
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (u v : α → ℝ) (A : α → α → ℝ)
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ y, 0 ≤ v y) (hA_nn : ∀ x y, 0 ≤ A x y)
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hA_meas : Measurable (Function.uncurry A))
    {U2 M43 V43 : ℝ} (hM43 : 0 ≤ M43) (hV43 : 0 ≤ V43)
    (hu2_int : Integrable (fun x => (u x) ^ 2) μ)
    (hu2_le : (∫ x, (u x) ^ 2 ∂μ) ≤ U2)
    (hA_row_int : ∀ x, Integrable (fun y => (A x y) ^ (4 / 3 : ℝ)) μ)
    (hA_row_le : ∀ x, (∫ y, (A x y) ^ (4 / 3 : ℝ) ∂μ) ≤ M43)
    (hA_col_int : ∀ y, Integrable (fun x => (A x y) ^ (4 / 3 : ℝ)) μ)
    (hA_col_le : ∀ y, (∫ x, (A x y) ^ (4 / 3 : ℝ) ∂μ) ≤ M43)
    (hv43_int : Integrable (fun y => (v y) ^ (4 / 3 : ℝ)) μ)
    (hv43_le : (∫ y, (v y) ^ (4 / 3 : ℝ) ∂μ) ≤ V43) :
    Integrable (fun p : α × α => u p.1 * A p.1 p.2 * v p.2) (μ.prod μ) ∧
      (∫ p : α × α, u p.1 * A p.1 p.2 * v p.2 ∂(μ.prod μ)) ^ 2 ≤
        U2 * (M43 * V43) * Real.sqrt (M43 * V43) := by
  have pow3_rpow : ∀ {z : ℝ}, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = z := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    norm_num
  have pow4_rpow : ∀ {z : ℝ}, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ (4 : ℕ) = z ^ (4 / 3 : ℝ) := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    congr 1
    norm_num
  -- Product integrability of `G(x, y) = A(x, y)^{4/3} * v(y)^{4/3}` on `μ.prod μ` via column bound:
  let G : α × α → ℝ := fun p => (A p.1 p.2) ^ (4 / 3 : ℝ) * (v p.2) ^ (4 / 3 : ℝ)
  have hG_meas : Measurable G :=
    (hA_meas.pow_const (4 / 3 : ℝ)).mul ((hv_meas.comp measurable_snd).pow_const (4 / 3 : ℝ))
  have hG_nn : ∀ p, 0 ≤ G p := fun p =>
    mul_nonneg (Real.rpow_nonneg (hA_nn p.1 p.2) _) (Real.rpow_nonneg (hv_nn p.2) _)
  have hG_int : Integrable G (μ.prod μ) := by
    rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y => by
      dsimp only [G]; exact (hA_col_int y).mul_const _, ?_⟩
    have hcol_norm_meas :
        AEStronglyMeasurable (fun y => ∫ x, ‖G (x, y)‖ ∂μ) μ :=
      hG_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    refine Integrable.mono' (hv43_int.const_mul M43) hcol_norm_meas
      (Filter.Eventually.of_forall fun y => ?_)
    have hnorm_eq : (∫ x, ‖G (x, y)‖ ∂μ) = (∫ x, (A x y) ^ (4 / 3 : ℝ) ∂μ) * (v y) ^ (4 / 3 : ℝ) := by
      have hc : (fun x => ‖G (x, y)‖) = fun x => (A x y) ^ (4 / 3 : ℝ) * (v y) ^ (4 / 3 : ℝ) := by
        ext x
        exact Real.norm_of_nonneg (hG_nn (x, y))
      rw [hc, integral_mul_const]
    have hnn : 0 ≤ ∫ x, ‖G (x, y)‖ ∂μ := integral_nonneg fun x => norm_nonneg _
    rw [Real.norm_of_nonneg hnn, hnorm_eq]
    exact mul_le_mul_of_nonneg_right (hA_col_le y) (Real.rpow_nonneg (hv_nn y) _)
  have hG_val_le : (∫ p, G p ∂(μ.prod μ)) ≤ M43 * V43 := by
    rw [integral_prod_symm G hG_int]
    calc
      (∫ y, (∫ x, G (x, y) ∂μ) ∂μ)
          ≤ ∫ y, M43 * (v y) ^ (4 / 3 : ℝ) ∂μ := by
            refine integral_mono hG_int.integral_prod_right (hv43_int.const_mul M43) fun y => ?_
            dsimp [G]
            rw [integral_mul_const]
            exact mul_le_mul_of_nonneg_right (hA_col_le y) (Real.rpow_nonneg (hv_nn y) _)
      _ = M43 * ∫ y, (v y) ^ (4 / 3 : ℝ) ∂μ := integral_const_mul _ _
      _ ≤ M43 * V43 := mul_le_mul_of_nonneg_left hv43_le hM43
  -- Row operator `TA x = ∫ y, A x y * v y ∂μ`:
  let TA : α → ℝ := fun x => ∫ y, A x y * v y ∂μ
  have hAv_meas : Measurable (fun p : α × α => A p.1 p.2 * v p.2) :=
    hA_meas.mul (hv_meas.comp measurable_snd)
  have hTA_meas : AEStronglyMeasurable TA μ :=
    hAv_meas.aestronglyMeasurable.integral_prod_right'
  have hTA_nn : ∀ x, 0 ≤ TA x := fun x =>
    integral_nonneg fun y => mul_nonneg (hA_nn x y) (hv_nn y)
  -- For `μ`-a.e. `x`, `y ↦ G (x, y)` is integrable, giving `Integrable (fun y => A x y * v y) μ`
  -- and `(TA x)^2 ≤ (∫ y, G (x, y) ∂μ) * √(M43 * V43)`:
  have hrow_ae :
      ∀ᵐ x ∂μ,
        Integrable (fun y => A x y * v y) μ ∧
          (TA x) ^ 2 ≤ (∫ y, G (x, y) ∂μ) * Real.sqrt (M43 * V43) := by
    filter_upwards [hG_int.prod_right_ae] with x hGx_int
    let a : α → ℝ := fun y => (A x y) ^ (1 / 3 : ℝ)
    let b : α → ℝ := fun y => (v y) ^ (1 / 3 : ℝ)
    have ha_meas : Measurable a := (hA_meas.comp (Measurable.prodMk measurable_const measurable_id)).pow_const _
    have hb_meas : Measurable b := hv_meas.pow_const _
    have ha4_eq : (fun y => (a y ^ 2) ^ 2) = fun y => (A x y) ^ (4 / 3 : ℝ) := by
      ext y
      have : (a y ^ 2) ^ 2 = a y ^ 4 := by ring
      rw [this, pow4_rpow (hA_nn x y)]
    have hb4_eq : (fun y => (b y ^ 2) ^ 2) = fun y => (v y) ^ (4 / 3 : ℝ) := by
      ext y
      have : (b y ^ 2) ^ 2 = b y ^ 4 := by ring
      rw [this, pow4_rpow (hv_nn y)]
    have ha2_int : Integrable (fun y => (a y ^ 2) ^ 2) μ := by rw [ha4_eq]; exact hA_row_int x
    have hb2_int : Integrable (fun y => (b y ^ 2) ^ 2) μ := by rw [hb4_eq]; exact hv43_int
    have hcs_mid := integrable_and_integral_mul_sq_le_continuum μ
      (ha_meas.pow_const 2).aestronglyMeasurable (hb_meas.pow_const 2).aestronglyMeasurable
      ha2_int hb2_int
    have hab_sq_eq : (fun y => (a y * b y) ^ 2) = fun y => a y ^ 2 * b y ^ 2 := by
      ext y; ring
    have hab_int : Integrable (fun y => (a y * b y) ^ 2) μ := by
      rw [hab_sq_eq]; exact hcs_mid.1
    have hab_le : (∫ y, (a y * b y) ^ 2 ∂μ) ≤ Real.sqrt (M43 * V43) := by
      rw [hab_sq_eq]
      have hsq : (∫ y, a y ^ 2 * b y ^ 2 ∂μ) ^ 2 ≤ (Real.sqrt (M43 * V43)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hM43 hV43)]
        have h1 := hcs_mid.2
        rw [ha4_eq, hb4_eq] at h1
        exact le_trans h1 (mul_le_mul (hA_row_le x) hv43_le
          (integral_nonneg fun y => Real.rpow_nonneg (hv_nn y) _) hM43)
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    have hab4_eq : (fun y => (a y ^ 2 * b y ^ 2) ^ 2) = fun y => G (x, y) := by
      ext y
      dsimp [G]
      have : (a y ^ 2 * b y ^ 2) ^ 2 = a y ^ 4 * b y ^ 4 := by ring
      rw [this, pow4_rpow (hA_nn x y), pow4_rpow (hv_nn y)]
    have hab4_int : Integrable (fun y => (a y ^ 2 * b y ^ 2) ^ 2) μ := by
      rw [hab4_eq]; exact hGx_int
    have hcs1 := integrable_and_integral_mul_sq_le_continuum μ
      (f := fun y => a y ^ 2 * b y ^ 2) (g := fun y => a y * b y)
      ((ha_meas.pow_const 2).mul (hb_meas.pow_const 2)).aestronglyMeasurable
      (ha_meas.mul hb_meas).aestronglyMeasurable hab4_int hab_int
    have hprod_eq : (fun y => (a y ^ 2 * b y ^ 2) * (a y * b y)) = fun y => A x y * v y := by
      ext y
      calc
        (a y ^ 2 * b y ^ 2) * (a y * b y) = a y ^ 3 * b y ^ 3 := by ring
        _ = A x y * v y := by rw [pow3_rpow (hA_nn x y), pow3_rpow (hv_nn y)]
    have hcs1_int := hcs1.1
    rw [hprod_eq] at hcs1_int
    refine ⟨hcs1_int, ?_⟩
    dsimp [TA]
    rw [← hprod_eq]
    have h1 := hcs1.2
    rw [hab4_eq] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hab_le
      (integral_nonneg fun y => hG_nn (x, y)))
  have hTA2_dom_int : Integrable (fun x => (∫ y, G (x, y) ∂μ) * Real.sqrt (M43 * V43)) μ :=
    hG_int.integral_prod_left.mul_const _
  have hTA2_int : Integrable (fun x => (TA x) ^ 2) μ := by
    refine Integrable.mono' hTA2_dom_int (hTA_meas.pow 2) ?_
    filter_upwards [hrow_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.2
  have hTA2_le : (∫ x, (TA x) ^ 2 ∂μ) ≤ (M43 * V43) * Real.sqrt (M43 * V43) := by
    calc
      (∫ x, (TA x) ^ 2 ∂μ)
          ≤ ∫ x, (∫ y, G (x, y) ∂μ) * Real.sqrt (M43 * V43) ∂μ :=
            integral_mono_ae hTA2_int hTA2_dom_int (hrow_ae.mono fun _ h => h.2)
      _ = (∫ x, (∫ y, G (x, y) ∂μ) ∂μ) * Real.sqrt (M43 * V43) := integral_mul_const _ _
      _ = (∫ p, G p ∂(μ.prod μ)) * Real.sqrt (M43 * V43) := by rw [← integral_prod G hG_int]
      _ ≤ (M43 * V43) * Real.sqrt (M43 * V43) :=
          mul_le_mul_of_nonneg_right hG_val_le (Real.sqrt_nonneg _)
  have hcs_outer := integrable_and_integral_mul_sq_le_continuum μ
    hu_meas.aestronglyMeasurable hTA_meas hu2_int hTA2_int
  have hprod_meas : Measurable (fun p : α × α => u p.1 * A p.1 p.2 * v p.2) :=
    ((hu_meas.comp measurable_fst).mul hA_meas).mul (hv_meas.comp measurable_snd)
  have hprod_int : Integrable (fun p : α × α => u p.1 * A p.1 p.2 * v p.2) (μ.prod μ) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hrow_ae] with x hx
      have hrew : (fun y => u x * A x y * v y) = fun y => u x * (A x y * v y) := by
        ext y; ring
      rw [hrew]
      exact hx.1.const_mul (u x)
    · have hcongr :
          (fun x => ∫ y, ‖u x * A x y * v y‖ ∂μ) = fun x => u x * TA x := by
        ext x
        dsimp only [TA]
        have h1 : (fun y => ‖u x * A x y * v y‖) = fun y => u x * (A x y * v y) := by
          ext y
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hu_nn x) (hA_nn x y)) (hv_nn y))]
          ring
        rw [h1, integral_const_mul]
      rw [hcongr]
      exact hcs_outer.1
  refine ⟨hprod_int, ?_⟩
  have hint_eq :
      (∫ p : α × α, u p.1 * A p.1 p.2 * v p.2 ∂(μ.prod μ)) = ∫ x, u x * TA x ∂μ := by
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp [TA]
    have h1 : (fun y => u x * A x y * v y) = fun y => u x * (A x y * v y) := by ext y; ring
    rw [h1, integral_const_mul]
  rw [hint_eq]
  have hU2_nn : 0 ≤ U2 := le_trans (integral_nonneg fun x => sq_nonneg _) hu2_le
  calc
    (∫ x, u x * TA x ∂μ) ^ 2
        ≤ (∫ x, (u x) ^ 2 ∂μ) * (∫ x, (TA x) ^ 2 ∂μ) := hcs_outer.2
    _ ≤ U2 * ((M43 * V43) * Real.sqrt (M43 * V43)) :=
        mul_le_mul hu2_le hTA2_le (integral_nonneg fun x => sq_nonneg _) hU2_nn
    _ = U2 * (M43 * V43) * Real.sqrt (M43 * V43) := by ring

/-- **Continuum Three-Edge Replacement Bound (the paper §19)**:
on any `[SFinite μ]` measure space `(α, μ)` (including `ℝ × S_R^2`, with or without any symmetric
edge cutoff multiplied into `F` and `U`), replacing each squared `F` edge by the corresponding
squared `U` edge using `‖F - U‖_∞ ≤ c_0 R^{-2}`, `L^2` row bounds `≤ c_2^2`, `L^{8/3}` row bounds
`≤ c_{8/3}^{8/3}`, and opposite-edge homogeneity yields `L^1(μ × μ)` integrability of the triangle
difference and `∫∫ |F^2 F^2 F^2 - U^2 U^2 U^2| ≤ 6 c_0 c_2 c_{8/3}^4 R^{-2}`. -/
theorem triangle_edge_replacement_continuum
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F U : α → α → ℝ)
    (hF_nn : ∀ a b, 0 ≤ F a b) (hU_nn : ∀ a b, 0 ≤ U a b)
    (hF_symm : ∀ a b, F a b = F b a) (hU_symm : ∀ a b, U a b = U b a)
    (hF_meas : Measurable (Function.uncurry F))
    (hU_meas : Measurable (Function.uncurry U))
    {c0 c2 c83 R : ℝ} (hc0 : 0 ≤ c0) (hc2 : 0 ≤ c2) (hc83 : 0 ≤ c83)
    (hsup : ∀ a b, |F a b - U a b| ≤ c0 * R⁻¹ ^ 2)
    (hL2_F_int : ∀ a, Integrable (fun b => (F a b) ^ 2) μ)
    (hL2_U_int : ∀ a, Integrable (fun b => (U a b) ^ 2) μ)
    (hL2_F_le : ∀ a, (∫ b, (F a b) ^ 2 ∂μ) ≤ c2 ^ 2)
    (hL2_U_le : ∀ a, (∫ b, (U a b) ^ 2 ∂μ) ≤ c2 ^ 2)
    (hL83_F_int : ∀ a, Integrable (fun b => (F a b) ^ (8 / 3 : ℝ)) μ)
    (hL83_U_int : ∀ a, Integrable (fun b => (U a b) ^ (8 / 3 : ℝ)) μ)
    (hL83_F_le : ∀ a, (∫ b, (F a b) ^ (8 / 3 : ℝ) ∂μ) ≤ c83 ^ (8 / 3 : ℝ))
    (hL83_U_le : ∀ a, (∫ b, (U a b) ^ (8 / 3 : ℝ) ∂μ) ≤ c83 ^ (8 / 3 : ℝ))
    (i : α)
    (hmid_homog : ∃ i' : α,
      (∫ p : α × α,
          (U i p.1) ^ 2 * (|F p.1 p.2 - U p.1 p.2| * (F p.1 p.2 + U p.1 p.2)) * (F p.2 i) ^ 2
          ∂(μ.prod μ)) ≤
        ∫ p : α × α,
          (|F i' p.1 - U i' p.1| * (F i' p.1 + U i' p.1)) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2
          ∂(μ.prod μ) ∧
      Integrable
        (fun p : α × α =>
          (U i p.1) ^ 2 * (|F p.1 p.2 - U p.1 p.2| * (F p.1 p.2 + U p.1 p.2)) * (F p.2 i) ^ 2)
        (μ.prod μ)) :
    Integrable
      (fun p : α × α =>
        (F i p.1) ^ 2 * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 -
          (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2)
      (μ.prod μ) ∧
    (∫ p : α × α,
        |(F i p.1) ^ 2 * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 -
          (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2|
        ∂(μ.prod μ)) ≤
      6 * c0 * c2 * c83 ^ 4 * R⁻¹ ^ 2 := by
  have single_edge : ∀ (x : α) (K1 K2 : α → α → ℝ),
      (∀ a b, 0 ≤ K1 a b) → (∀ a b, 0 ≤ K2 a b) →
      (∀ a b, K1 a b = K1 b a) → (∀ a b, K2 a b = K2 b a) →
      Measurable (Function.uncurry K1) → Measurable (Function.uncurry K2) →
      (∀ a, Integrable (fun b => (K1 a b) ^ (8 / 3 : ℝ)) μ) →
      (∀ a, Integrable (fun b => (K2 a b) ^ (8 / 3 : ℝ)) μ) →
      (∀ a, (∫ b, (K1 a b) ^ (8 / 3 : ℝ) ∂μ) ≤ c83 ^ (8 / 3 : ℝ)) →
      (∀ a, (∫ b, (K2 a b) ^ (8 / 3 : ℝ) ∂μ) ≤ c83 ^ (8 / 3 : ℝ)) →
      Integrable (fun p : α × α => (F x p.1 + U x p.1) * (K1 p.1 p.2) ^ 2 * (K2 p.2 x) ^ 2)
        (μ.prod μ) ∧
      (∫ p : α × α, (F x p.1 + U x p.1) * (K1 p.1 p.2) ^ 2 * (K2 p.2 x) ^ 2 ∂(μ.prod μ)) ≤
        2 * c2 * c83 ^ 4 := by
    intro x K1 K2 hK1_nn hK2_nn hK1_sym hK2_sym hK1_m hK2_m hK1_i hK2_i hK1_le hK2_le
    have hsq_43 : ∀ {y : ℝ}, 0 ≤ y → (y ^ 2) ^ (4 / 3 : ℝ) = y ^ (8 / 3 : ℝ) := by
      intro y hy
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]
      congr 1
      norm_num
    have hu_meas : Measurable (fun j => F x j + U x j) :=
      (hF_meas.comp (Measurable.prodMk measurable_const measurable_id)).add
        (hU_meas.comp (Measurable.prodMk measurable_const measurable_id))
    have hu2_int : Integrable (fun j => (F x j + U x j) ^ 2) μ := by
      refine Integrable.mono' (((hL2_F_int x).const_mul 2).add ((hL2_U_int x).const_mul 2))
        (hu_meas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun j => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (F x j - U x j)]
    have hu2_le : (∫ j, (F x j + U x j) ^ 2 ∂μ) ≤ (2 * c2) ^ 2 := by
      calc
        (∫ j, (F x j + U x j) ^ 2 ∂μ)
            ≤ ∫ j, (2 * (F x j) ^ 2 + 2 * (U x j) ^ 2) ∂μ :=
              integral_mono hu2_int (((hL2_F_int x).const_mul 2).add ((hL2_U_int x).const_mul 2))
                fun j => by nlinarith [sq_nonneg (F x j - U x j)]
        _ = 2 * (∫ j, (F x j) ^ 2 ∂μ) + 2 * (∫ j, (U x j) ^ 2 ∂μ) := by
            rw [integral_add ((hL2_F_int x).const_mul 2) ((hL2_U_int x).const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * c2 ^ 2 + 2 * c2 ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_left (hL2_F_le x) zero_le_two)
            (mul_le_mul_of_nonneg_left (hL2_U_le x) zero_le_two)
        _ = (2 * c2) ^ 2 := by ring
    set γ := c83 ^ (1 / 3 : ℝ)
    have hγ_nn : 0 ≤ γ := Real.rpow_nonneg hc83 _
    have hγ3 : γ ^ 3 = c83 := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc83]
      norm_num
    have hγ8 : c83 ^ (8 / 3 : ℝ) = γ ^ 8 := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc83]
      congr 1
      norm_num
    have hA_row_eq : ∀ j, (fun l => ((K1 j l) ^ 2) ^ (4 / 3 : ℝ)) = fun l => (K1 j l) ^ (8 / 3 : ℝ) := by
      intro j; ext l; exact hsq_43 (hK1_nn j l)
    have hA_col_eq : ∀ l, (fun j => ((K1 j l) ^ 2) ^ (4 / 3 : ℝ)) = fun j => (K1 l j) ^ (8 / 3 : ℝ) := by
      intro l; ext j; rw [hK1_sym j l, hsq_43 (hK1_nn l j)]
    have hv_eq : (fun l => ((K2 l x) ^ 2) ^ (4 / 3 : ℝ)) = fun l => (K2 x l) ^ (8 / 3 : ℝ) := by
      ext l; rw [hK2_sym l x, hsq_43 (hK2_nn x l)]
    have hschur := schur_L43_to_L2_pairing_continuum μ
      (fun j => F x j + U x j) (fun l => (K2 l x) ^ 2) (fun j l => (K1 j l) ^ 2)
      (fun j => add_nonneg (hF_nn x j) (hU_nn x j))
      (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      hu_meas
      ((hK2_m.comp (Measurable.prodMk measurable_id measurable_const)).pow_const 2)
      (hK1_m.pow_const 2)
      (pow_nonneg hγ_nn 8) (pow_nonneg hγ_nn 8)
      hu2_int hu2_le
      (fun j => by rw [hA_row_eq j]; exact hK1_i j)
      (fun j => by rw [hA_row_eq j, ← hγ8]; exact hK1_le j)
      (fun l => by rw [hA_col_eq l]; exact hK1_i l)
      (fun l => by rw [hA_col_eq l, ← hγ8]; exact hK1_le l)
      (by rw [hv_eq]; exact hK2_i x)
      (by rw [hv_eq, ← hγ8]; exact hK2_le x)
    refine ⟨hschur.1, ?_⟩
    have hrhs_eq :
        (2 * c2) ^ 2 * (γ ^ 8 * γ ^ 8) * Real.sqrt (γ ^ 8 * γ ^ 8) =
          (2 * c2 * c83 ^ 4) ^ 2 := by
      have h16 : γ ^ 8 * γ ^ 8 = (γ ^ 8) ^ 2 := by ring
      rw [h16, Real.sqrt_sq (pow_nonneg hγ_nn 8)]
      calc
        (2 * c2) ^ 2 * (γ ^ 8) ^ 2 * γ ^ 8 = (2 * c2 * (γ ^ 3) ^ 4) ^ 2 := by ring
        _ = (2 * c2 * c83 ^ 4) ^ 2 := by rw [hγ3]
    rw [hrhs_eq] at hschur
    exact (abs_le_of_sq_le_sq' hschur.2 (by positivity)).2
  rcases hmid_homog with ⟨i', hi'_le, hi'_int⟩
  have h1_dom := single_edge i F F hF_nn hF_nn hF_symm hF_symm hF_meas hF_meas
    hL83_F_int hL83_F_int hL83_F_le hL83_F_le
  have h2_dom := single_edge i' F U hF_nn hU_nn hF_symm hU_symm hF_meas hU_meas
    hL83_F_int hL83_U_int hL83_F_le hL83_U_le
  have h3_dom := single_edge i U U hU_nn hU_nn hU_symm hU_symm hU_meas hU_meas
    hL83_U_int hL83_U_int hL83_U_le hL83_U_le
  let e1 : α × α → ℝ := fun p =>
    (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2
  let e2 : α × α → ℝ := fun p =>
    (U i p.1) ^ 2 * (|F p.1 p.2 - U p.1 p.2| * (F p.1 p.2 + U p.1 p.2)) * (F p.2 i) ^ 2
  let e3 : α × α → ℝ := fun p =>
    (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (|F p.2 i - U p.2 i| * (F p.2 i + U p.2 i))
  have hFi1 : Measurable (fun p : α × α => F i p.1) :=
    hF_meas.comp (Measurable.prodMk measurable_const measurable_fst)
  have hUi1 : Measurable (fun p : α × α => U i p.1) :=
    hU_meas.comp (Measurable.prodMk measurable_const measurable_fst)
  have hF2i : Measurable (fun p : α × α => F p.2 i) :=
    hF_meas.comp (Measurable.prodMk measurable_snd measurable_const)
  have hU2i : Measurable (fun p : α × α => U p.2 i) :=
    hU_meas.comp (Measurable.prodMk measurable_snd measurable_const)
  have he1_int : Integrable e1 (μ.prod μ) := by
    have hm : Measurable e1 :=
      ((((hFi1.sub hUi1).abs).mul (hFi1.add hUi1)).mul (hF_meas.pow_const 2)).mul (hF2i.pow_const 2)
    refine Integrable.mono' (h1_dom.1.const_mul (c0 * R⁻¹ ^ 2)) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [e1]
    have hw : 0 ≤ (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg (hF_nn i p.1) (hU_nn i p.1)) (sq_nonneg _)) (sq_nonneg _)
    have he1_nn : 0 ≤ (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (hF_nn i p.1) (hU_nn i p.1))) (sq_nonneg _))
        (sq_nonneg _)
    rw [Real.norm_of_nonneg he1_nn]
    calc
      (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2
          = |F i p.1 - U i p.1| * ((F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2) := by ring
      _ ≤ (c0 * R⁻¹ ^ 2) * ((F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2) :=
          mul_le_mul_of_nonneg_right (hsup i p.1) hw
  have he1_le : (∫ p, e1 p ∂(μ.prod μ)) ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) := by
    calc
      (∫ p, e1 p ∂(μ.prod μ))
          ≤ ∫ p, (c0 * R⁻¹ ^ 2) * ((F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2) ∂(μ.prod μ) := by
            refine integral_mono he1_int (h1_dom.1.const_mul _) fun p => ?_
            dsimp [e1]
            have hw : 0 ≤ (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 :=
              mul_nonneg (mul_nonneg (add_nonneg (hF_nn i p.1) (hU_nn i p.1)) (sq_nonneg _)) (sq_nonneg _)
            calc
              (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2
                  = |F i p.1 - U i p.1| * ((F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2) := by ring
              _ ≤ (c0 * R⁻¹ ^ 2) * ((F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hsup i p.1) hw
      _ = (c0 * R⁻¹ ^ 2) * ∫ p, (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 ∂(μ.prod μ) :=
          integral_const_mul _ _
      _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          mul_le_mul_of_nonneg_left h1_dom.2 (by positivity)
  have he2_le : (∫ p, e2 p ∂(μ.prod μ)) ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) := by
    have hFi'1 : Measurable (fun p : α × α => F i' p.1) :=
      hF_meas.comp (Measurable.prodMk measurable_const measurable_fst)
    have hUi'1 : Measurable (fun p : α × α => U i' p.1) :=
      hU_meas.comp (Measurable.prodMk measurable_const measurable_fst)
    have hU2i' : Measurable (fun p : α × α => U p.2 i') :=
      hU_meas.comp (Measurable.prodMk measurable_snd measurable_const)
    let e2' : α × α → ℝ := fun p =>
      (|F i' p.1 - U i' p.1| * (F i' p.1 + U i' p.1)) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2
    have he2'_m : Measurable e2' :=
      ((((hFi'1.sub hUi'1).abs).mul (hFi'1.add hUi'1)).mul (hF_meas.pow_const 2)).mul (hU2i'.pow_const 2)
    have he2'_int : Integrable e2' (μ.prod μ) := by
      refine Integrable.mono' (h2_dom.1.const_mul (c0 * R⁻¹ ^ 2)) he2'_m.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [e2']
      have hw : 0 ≤ (F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2 :=
        mul_nonneg (mul_nonneg (add_nonneg (hF_nn i' p.1) (hU_nn i' p.1)) (sq_nonneg _)) (sq_nonneg _)
      have he2'_nn :
          0 ≤ (|F i' p.1 - U i' p.1| * (F i' p.1 + U i' p.1)) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2 :=
        mul_nonneg
          (mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (hF_nn i' p.1) (hU_nn i' p.1))) (sq_nonneg _))
          (sq_nonneg _)
      rw [Real.norm_of_nonneg he2'_nn]
      calc
        (|F i' p.1 - U i' p.1| * (F i' p.1 + U i' p.1)) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2
            = |F i' p.1 - U i' p.1| * ((F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2) := by ring
        _ ≤ (c0 * R⁻¹ ^ 2) * ((F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2) :=
            mul_le_mul_of_nonneg_right (hsup i' p.1) hw
    calc
      (∫ p, e2 p ∂(μ.prod μ)) ≤ ∫ p, e2' p ∂(μ.prod μ) := hi'_le
      _ ≤ ∫ p, (c0 * R⁻¹ ^ 2) * ((F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2) ∂(μ.prod μ) := by
          refine integral_mono he2'_int (h2_dom.1.const_mul _) fun p => ?_
          dsimp [e2']
          have hw : 0 ≤ (F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2 :=
            mul_nonneg (mul_nonneg (add_nonneg (hF_nn i' p.1) (hU_nn i' p.1)) (sq_nonneg _)) (sq_nonneg _)
          calc
            (|F i' p.1 - U i' p.1| * (F i' p.1 + U i' p.1)) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2
                = |F i' p.1 - U i' p.1| * ((F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2) := by ring
            _ ≤ (c0 * R⁻¹ ^ 2) * ((F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2) :=
                mul_le_mul_of_nonneg_right (hsup i' p.1) hw
      _ = (c0 * R⁻¹ ^ 2) * ∫ p, (F i' p.1 + U i' p.1) * (F p.1 p.2) ^ 2 * (U p.2 i') ^ 2 ∂(μ.prod μ) :=
          integral_const_mul _ _
      _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          mul_le_mul_of_nonneg_left h2_dom.2 (by positivity)
  -- Edge 3 via product coordinate swap `(j, l) ↔ (l, j)`:
  let e3_swap : α × α → ℝ := fun p =>
    (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2
  have he3_eq_swap : e3 = e3_swap ∘ Prod.swap := by
    ext ⟨j, l⟩
    dsimp [e3, e3_swap]
    rw [hF_symm l i, hU_symm l i, hU_symm j l, hU_symm i j]
    ring
  have he3_swap_int : Integrable e3_swap (μ.prod μ) := by
    have hm : Measurable e3_swap :=
      ((((hFi1.sub hUi1).abs).mul (hFi1.add hUi1)).mul (hU_meas.pow_const 2)).mul (hU2i.pow_const 2)
    refine Integrable.mono' (h3_dom.1.const_mul (c0 * R⁻¹ ^ 2)) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [e3_swap]
    have hw : 0 ≤ (F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg (hF_nn i p.1) (hU_nn i p.1)) (sq_nonneg _)) (sq_nonneg _)
    have he3_nn : 0 ≤ (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (hF_nn i p.1) (hU_nn i p.1))) (sq_nonneg _))
        (sq_nonneg _)
    rw [Real.norm_of_nonneg he3_nn]
    calc
      (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2
          = |F i p.1 - U i p.1| * ((F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) := by ring
      _ ≤ (c0 * R⁻¹ ^ 2) * ((F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) :=
          mul_le_mul_of_nonneg_right (hsup i p.1) hw
  have he3_int : Integrable e3 (μ.prod μ) := by
    rw [he3_eq_swap]
    exact he3_swap_int.swap
  have he3_le : (∫ p, e3 p ∂(μ.prod μ)) ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) := by
    rw [he3_eq_swap]
    change (∫ p, e3_swap p.swap ∂(μ.prod μ)) ≤ _
    rw [integral_prod_swap]
    calc
      (∫ p, e3_swap p ∂(μ.prod μ))
          ≤ ∫ p, (c0 * R⁻¹ ^ 2) * ((F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) ∂(μ.prod μ) := by
            refine integral_mono he3_swap_int (h3_dom.1.const_mul _) fun p => ?_
            dsimp [e3_swap]
            have hw : 0 ≤ (F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 :=
              mul_nonneg (mul_nonneg (add_nonneg (hF_nn i p.1) (hU_nn i p.1)) (sq_nonneg _)) (sq_nonneg _)
            calc
              (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2
                  = |F i p.1 - U i p.1| * ((F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) := by ring
              _ ≤ (c0 * R⁻¹ ^ 2) * ((F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hsup i p.1) hw
      _ = (c0 * R⁻¹ ^ 2) * ∫ p, (F i p.1 + U i p.1) * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 ∂(μ.prod μ) :=
          integral_const_mul _ _
      _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          mul_le_mul_of_nonneg_left h3_dom.2 (by positivity)
  -- Pointwise domination of the telescoped triangle difference by `e1 + e2 + e3`:
  let diff : α × α → ℝ := fun p =>
    (F i p.1) ^ 2 * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 -
      (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2
  have hdiff_meas : Measurable diff :=
    (((hFi1.pow_const 2).mul (hF_meas.pow_const 2)).mul (hF2i.pow_const 2)).sub
      (((hUi1.pow_const 2).mul (hU_meas.pow_const 2)).mul (hU2i.pow_const 2))
  have hdiff_pt : ∀ p : α × α, |diff p| ≤ e1 p + e2 p + e3 p := by
    intro p
    dsimp [diff, e1, e2, e3]
    rw [Ordered.Curvature.triangle_sq_telescope]
    have h1_nn : 0 ≤ F i p.1 + U i p.1 := add_nonneg (hF_nn i p.1) (hU_nn i p.1)
    have h2_nn : 0 ≤ F p.1 p.2 + U p.1 p.2 := add_nonneg (hF_nn p.1 p.2) (hU_nn p.1 p.2)
    have h3_nn : 0 ≤ F p.2 i + U p.2 i := add_nonneg (hF_nn p.2 i) (hU_nn p.2 i)
    calc
      |(F i p.1 - U i p.1) * (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 +
          (U i p.1) ^ 2 * (F p.1 p.2 - U p.1 p.2) * (F p.1 p.2 + U p.1 p.2) * (F p.2 i) ^ 2 +
          (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (F p.2 i - U p.2 i) * (F p.2 i + U p.2 i)|
          ≤ |(F i p.1 - U i p.1) * (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2| +
              |(U i p.1) ^ 2 * (F p.1 p.2 - U p.1 p.2) * (F p.1 p.2 + U p.1 p.2) * (F p.2 i) ^ 2| +
              |(U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (F p.2 i - U p.2 i) * (F p.2 i + U p.2 i)| := by
            linarith [
              abs_add_le
                ((F i p.1 - U i p.1) * (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 +
                  (U i p.1) ^ 2 * (F p.1 p.2 - U p.1 p.2) * (F p.1 p.2 + U p.1 p.2) * (F p.2 i) ^ 2)
                ((U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (F p.2 i - U p.2 i) * (F p.2 i + U p.2 i)),
              abs_add_le
                ((F i p.1 - U i p.1) * (F i p.1 + U i p.1) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2)
                ((U i p.1) ^ 2 * (F p.1 p.2 - U p.1 p.2) * (F p.1 p.2 + U p.1 p.2) * (F p.2 i) ^ 2)]
      _ = (|F i p.1 - U i p.1| * (F i p.1 + U i p.1)) * (F p.1 p.2) ^ 2 * (F p.2 i) ^ 2 +
            (U i p.1) ^ 2 * (|F p.1 p.2 - U p.1 p.2| * (F p.1 p.2 + U p.1 p.2)) * (F p.2 i) ^ 2 +
            (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (|F p.2 i - U p.2 i| * (F p.2 i + U p.2 i)) := by
          simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn,
            abs_of_nonneg h3_nn]
          ring
  have he12_int : Integrable (fun p => e1 p + e2 p) (μ.prod μ) := he1_int.add hi'_int
  have hsum_int : Integrable (fun p => e1 p + e2 p + e3 p) (μ.prod μ) :=
    he12_int.add he3_int
  have hdiff_int : Integrable diff (μ.prod μ) := by
    refine Integrable.mono' hsum_int hdiff_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hdiff_pt p
  refine ⟨hdiff_int, ?_⟩
  calc
    (∫ p, |diff p| ∂(μ.prod μ)) ≤ ∫ p, (e1 p + e2 p + e3 p) ∂(μ.prod μ) :=
        integral_mono hdiff_int.abs hsum_int hdiff_pt
    _ = (∫ p, e1 p ∂(μ.prod μ)) + (∫ p, e2 p ∂(μ.prod μ)) + (∫ p, e3 p ∂(μ.prod μ)) := by
        rw [integral_add he12_int he3_int, integral_add he1_int hi'_int]
    _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) +
          (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) +
          (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
        add_le_add (add_le_add he1_le he2_le) he3_le
    _ = 6 * c0 * c2 * c83 ^ 4 * R⁻¹ ^ 2 := by ring

/-! ## 2. Geodesic Polar & Exponential-Map Chord Taylor Bounds on `ℝ × S_R^2` -/

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hf : ∀ t, f t = g t) (hf' : f' = g') :
    HasDerivAt g g' x := by
  have hfeq : f = g := funext hf
  rwa [← hfeq, ← hf']

private theorem nonneg_of_hasDerivAt_nonneg_Icc
    (f f' : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Icc 0 b, 0 ≤ f' x) :
    0 ≤ f b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [hf0]
  · have hcont : ContinuousOn f (Icc 0 b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Ioo 0 b, HasDerivAt f (f' x) x := fun x hx => hd x ⟨hx.1.le, hx.2.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f := f) (f' := f') hb_pos hcont hderiv
    have hfc : 0 ≤ f' c := hnn c ⟨hc.1.le, hc.2.le⟩
    have hsub : f b - f 0 = f' c * (b - 0) :=
      ((eq_div_iff (ne_of_gt (sub_pos.mpr hb_pos))).mp hslope).symm
    rw [hf0, sub_zero, sub_zero] at hsub
    nlinarith

/-- Elementary cubic Taylor bounds for `sin` and `cos` on `[0, ∞)`. -/
theorem sin_cos_cubic_taylor_nonneg {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u ∧ Real.sin u ≤ u ∧ 1 - u ^ 2 / 2 ≤ Real.cos u := by
  have h1 : ∀ b ≥ 0, 0 ≤ b - Real.sin b := by
    intro b hb
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) hb (by simp)
      (fun x _ => hasDerivAt_of_eq ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
        (fun _ => rfl) rfl)
      (fun x _ => by linarith [Real.cos_le_one x])
  have h2 : ∀ b ≥ 0, 0 ≤ Real.cos b - (1 - b ^ 2 / 2) := by
    intro b hb
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => Real.cos t - (1 - t ^ 2 / 2)) (fun t => t - Real.sin t) hb (by simp)
      (fun x _ => ?_) (fun x hx => h1 x hx.1)
    have hp : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-x) x :=
      hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
        (fun _ => rfl) (by norm_num)
    exact hasDerivAt_of_eq ((Real.hasDerivAt_cos x).sub hp)
      (fun _ => rfl) (by ring)
  have h3 : 0 ≤ Real.sin u - (u - u ^ 3 / 6) := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => Real.sin t - (t - t ^ 3 / 6)) (fun t => Real.cos t - (1 - t ^ 2 / 2))
      hu (by simp) (fun x _ => ?_) (fun x hx => h2 x hx.1)
    have hp : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - x ^ 2 / 2) x :=
      hasDerivAt_of_eq ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
        (fun _ => rfl) (by norm_num; ring)
    exact hasDerivAt_of_eq ((Real.hasDerivAt_sin x).sub hp) (fun _ => rfl) rfl
  exact ⟨by linarith, by linarith [h1 u hu], by linarith [h2 u hu]⟩

/-- Global linear chord lower bound `sin u ≥ (2 / 5) u` for all `0 ≤ u ≤ π / 2`
(the paper: "`D` dominates a constant times product geodesic distance"). -/
theorem sin_ge_two_fifths_mul {u : ℝ} (hu0 : 0 ≤ u) (hu_pi : u ≤ Real.pi / 2) :
    (2 / 5 : ℝ) * u ≤ Real.sin u := by
  by_cases hu1 : u ≤ 1
  · have ht := (sin_cos_cubic_taylor_nonneg hu0).1
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : u ^ 3 ≤ u := by nlinarith
    linarith
  · push Not at hu1
    have hsin1 : (5 / 6 : ℝ) ≤ Real.sin 1 := by
      have ht := (sin_cos_cubic_taylor_nonneg (u := 1) zero_le_one).1
      linarith
    have hinc : 0 ≤ Real.sin u - Real.sin 1 := by
      have hg := nonneg_of_hasDerivAt_nonneg_Icc
        (fun t => Real.sin (1 + t) - Real.sin 1) (fun t => Real.cos (1 + t))
        (b := u - 1) (by linarith) (by simp)
        (fun x _ => by
          have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
            hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
              (fun _ => rfl) (by ring)
          exact hasDerivAt_of_eq ((hlin.sin).sub (hasDerivAt_const x (Real.sin 1)))
            (fun _ => rfl) (by ring))
        (fun x hx => Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.two_le_pi, hx.1], by linarith [hx.2]⟩)
      rwa [show 1 + (u - 1) = u by ring] at hg
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    linarith

/-- Elementary cubic Taylor bounds for `sinh` on `[0, 1 / 2]`: `u ≤ sinh u ≤ u + u^3 / 3`. -/
theorem sinh_cubic_taylor_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu_hi : u ≤ 1 / 2) :
    u ≤ Real.sinh u ∧ Real.sinh u ≤ u + u ^ 3 / 3 := by
  have hcosh_ge : ∀ x : ℝ, 1 ≤ Real.cosh x := by
    intro x
    rw [Real.cosh_eq]
    have hinv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp x - 1), Real.exp_pos x]
  have hsinh_ge : ∀ b ≥ 0, 0 ≤ Real.sinh b - b := by
    intro b hb
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => Real.sinh t - t) (fun t => Real.cosh t - 1) hb (by simp)
      (fun x _ => hasDerivAt_of_eq ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
        (fun _ => rfl) rfl)
      (fun x _ => by linarith [hcosh_ge x])
  have hcosh_le2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), Real.cosh x ≤ 2 := by
    intro x hx
    rw [Real.cosh_eq]
    have h1 : (1 - x) * Real.exp x ≤ 1 := by
      have hexp := Real.add_one_le_exp (-x)
      have hm := mul_le_mul_of_nonneg_right (show 1 - x ≤ Real.exp (-x) by linarith)
        (le_of_lt (Real.exp_pos x))
      have hc : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rwa [hc] at hm
    have hexp_le2 : Real.exp x ≤ 2 := by nlinarith [hx.2, Real.exp_pos x]
    have hexp_neg : Real.exp (-x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hx.1])
    linarith
  have hf3 : ∀ b ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ 2 * b - Real.sinh b := by
    intro b hb
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => 2 * t - Real.sinh t) (fun t => 2 - Real.cosh t) hb.1 (by simp)
      (fun x _ => hasDerivAt_of_eq (((hasDerivAt_id x).const_mul 2).sub (Real.hasDerivAt_sinh x))
        (fun _ => rfl) (by ring))
      (fun x hx => by linarith [hcosh_le2 x ⟨hx.1, le_trans hx.2 hb.2⟩])
  have hf2 : ∀ b ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ 1 + b ^ 2 - Real.cosh b := by
    intro b hb
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => 1 + t ^ 2 - Real.cosh t) (fun t => 2 * t - Real.sinh t) hb.1 (by simp)
      (fun x _ => hasDerivAt_of_eq
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).sub (Real.hasDerivAt_cosh x))
        (fun _ => rfl) (by norm_num))
      (fun x hx => hf3 x ⟨hx.1, le_trans hx.2 hb.2⟩)
  have hf1 : 0 ≤ u + u ^ 3 / 3 - Real.sinh u := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun t => t + t ^ 3 / 3 - Real.sinh t) (fun t => 1 + t ^ 2 - Real.cosh t) hu0 (by simp)
      (fun x _ => ?_)
      (fun x hx => hf2 x ⟨hx.1, le_trans hx.2 hu_hi⟩)
    have hp : HasDerivAt (fun t : ℝ => t + t ^ 3 / 3) (1 + x ^ 2) x :=
      hasDerivAt_of_eq ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3))
        (fun _ => rfl) (by norm_num)
    exact hasDerivAt_of_eq (hp.sub (Real.hasDerivAt_sinh x)) (fun _ => rfl) rfl
  exact ⟨by linarith [hsinh_ge u hu0], by linarith⟩

/-- Tangential geodesic polar length factor `sinc u = sin u / u` (`sinc 0 = 1`) on `S_R^2`
(the paper). -/
def sinc (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sin u / u

theorem sinc_neg (u : ℝ) : sinc (-u) = sinc u := by
  unfold sinc
  by_cases hu : u = 0
  · simp [hu]
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    simp only [hnu, hu, ↓reduceIte, Real.sin_neg]
    ring

theorem sinc_bounds (u : ℝ) : 1 - u ^ 2 / 6 ≤ sinc u ∧ sinc u ≤ 1 := by
  have aux : ∀ t ≥ 0, 1 - t ^ 2 / 6 ≤ sinc t ∧ sinc t ≤ 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [sinc]
    · unfold sinc
      simp only [ne_of_gt ht_pos, ↓reduceIte]
      have hsc := sin_cos_cubic_taylor_nonneg ht
      have ht0 : t ≠ 0 := ne_of_gt ht_pos
      constructor
      · calc
          1 - t ^ 2 / 6 = (t - t ^ 3 / 6) / t := by field_simp [ht0]
          _ ≤ Real.sin t / t := div_le_div_of_nonneg_right hsc.1 ht
      · exact (div_le_one ht_pos).mpr hsc.2.1
  rcases le_total 0 u with hu | hu
  · exact aux u hu
  · have h := aux (-u) (by linarith)
    rwa [sinc_neg, neg_sq] at h

theorem sinc_lipschitz_Icc {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |sinc u - sinc v| ≤ (max |u| |v| / 3) * |u - v| := by
  have hderiv_num : ∀ t ∈ Icc (0 : ℝ) 1, |t * Real.cos t - Real.sin t| ≤ t ^ 3 / 3 := by
    intro t ht
    have hge0 : 0 ≤ Real.sin t - t * Real.cos t := by
      refine nonneg_of_hasDerivAt_nonneg_Icc
        (fun s => Real.sin s - s * Real.cos s) (fun s => s * Real.sin s) ht.1 (by simp)
        (fun x _ => hasDerivAt_of_eq
          ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)))
          (fun _ => rfl) (by dsimp only [id]; ring))
        (fun x hx => ?_)
      have hsin_nn : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, ht.2, Real.two_le_pi])
      exact mul_nonneg hx.1 hsin_nn
    have hle_t3 : 0 ≤ t ^ 3 / 3 - (Real.sin t - t * Real.cos t) := by
      refine nonneg_of_hasDerivAt_nonneg_Icc
        (fun s => s ^ 3 / 3 - (Real.sin s - s * Real.cos s))
        (fun s => s ^ 2 - s * Real.sin s) ht.1 (by simp)
        (fun x _ => ?_) (fun x hx => ?_)
      · have hp : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (x ^ 2) x :=
          hasDerivAt_of_eq ((hasDerivAt_pow 3 x).div_const 3) (fun _ => rfl) (by norm_num)
        have hq : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos s) (x * Real.sin x) x :=
          hasDerivAt_of_eq
            ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)))
            (fun _ => rfl) (by dsimp only [id]; ring)
        exact hasDerivAt_of_eq (hp.sub hq) (fun _ => rfl) rfl
      · have hsin_le := (sin_cos_cubic_taylor_nonneg hx.1).2.1
        nlinarith [hx.1]
    rw [abs_sub_comm, abs_of_nonneg hge0]
    linarith
  have aux_nonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |sinc b - sinc a| ≤ (b / 3) * (b - a) := by
    intro a b ha hab hb1
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    · have hcont : ContinuousOn sinc (Icc a b) := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0
          refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
          refine ⟨Real.sqrt (6 * ε), Real.sqrt_pos.mpr (by positivity), fun y _ hy => ?_⟩
          rw [Real.dist_eq, sub_zero] at hy
          rw [Real.dist_eq, show sinc 0 = 1 by simp [sinc]]
          have hsb := sinc_bounds y
          have habs : |sinc y - 1| ≤ y ^ 2 / 6 := by
            rw [abs_le]
            exact ⟨by linarith [hsb.1], by linarith [hsb.2, sq_nonneg y]⟩
          have hy2 : y ^ 2 < 6 * ε := by
            rw [← sq_abs y]
            have := pow_lt_pow_left₀ hy (abs_nonneg y) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by positivity)] at this
          linarith
        · have hdiv_cont : ContinuousAt (fun t : ℝ => Real.sin t / t) x :=
            (Real.continuous_sin.continuousAt).div continuousAt_id hx0
          have heq_nhds : sinc =ᶠ[nhds x] fun t : ℝ => Real.sin t / t := by
            filter_upwards [isOpen_ne.mem_nhds hx0] with t ht
            simp [sinc, ht]
          exact (hdiv_cont.congr heq_nhds.symm).continuousWithinAt
      have hderiv : ∀ x ∈ Ioo a b, HasDerivAt sinc ((x * Real.cos x - Real.sin x) / x ^ 2) x := by
        intro x hx
        have hx_pos : 0 < x := lt_of_le_of_lt ha hx.1
        have hx0 : x ≠ 0 := ne_of_gt hx_pos
        have hd : HasDerivAt (fun t : ℝ => Real.sin t / t)
            ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
          (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0
        have heq_nhds : (fun t : ℝ => Real.sin t / t) =ᶠ[nhds x] sinc := by
          filter_upwards [isOpen_ne.mem_nhds hx0] with t ht
          simp [sinc, ht]
        exact hasDerivAt_of_eq (hd.congr_of_eventuallyEq heq_nhds.symm)
          (fun _ => rfl) (by ring)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f := sinc)
        (f' := fun x => (x * Real.cos x - Real.sin x) / x ^ 2) hab_lt hcont hderiv
      have hc_pos : 0 < c := lt_of_le_of_lt ha hc.1
      have hc_le_b : c ≤ b := le_of_lt hc.2
      have hsub : sinc b - sinc a = ((c * Real.cos c - Real.sin c) / c ^ 2) * (b - a) :=
        ((eq_div_iff (ne_of_gt (sub_pos.mpr hab_lt))).mp hslope).symm
      rw [hsub, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hc_pos),
        abs_of_pos (sub_pos.mpr hab_lt)]
      have hnum := hderiv_num c ⟨le_of_lt hc_pos, le_trans hc_le_b hb1⟩
      calc
        (|c * Real.cos c - Real.sin c| / c ^ 2) * (b - a)
            ≤ ((c ^ 3 / 3) / c ^ 2) * (b - a) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hnum (sq_nonneg c)) (by linarith)
        _ = (c / 3) * (b - a) := by
            have hc0 : c ≠ 0 := ne_of_gt hc_pos
            field_simp [hc0]
        _ ≤ (b / 3) * (b - a) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have heven : ∀ x : ℝ, sinc |x| = sinc x := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, sinc_neg]
  rw [← heven u, ← heven v]
  have htri : |(|u| - |v|)| ≤ |u - v| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := abs_add_le u (v - u)
      have h2 : u + (v - u) = v := by ring
      rw [h2, abs_sub_comm v u] at h1
      linarith
    · have h1 := abs_add_le v (u - v)
      have h2 : v + (u - v) = u := by ring
      rw [h2] at h1
      linarith
  rcases le_total |u| |v| with huv | hvu
  · have hdiff_nn : 0 ≤ |v| - |u| := sub_nonneg.mpr huv
    rw [abs_sub_comm (sinc |u|) (sinc |v|)]
    calc
      |(sinc |v|) - (sinc |u|)|
          ≤ (|v| / 3) * (|v| - |u|) := aux_nonneg |u| |v| (abs_nonneg u) huv hv
      _ = (max |u| |v| / 3) * |(|u| - |v|)| := by
          rw [max_eq_right huv, abs_sub_comm |u| |v|, abs_of_nonneg hdiff_nn]
      _ ≤ (max |u| |v| / 3) * |u - v| :=
          mul_le_mul_of_nonneg_left htri (by positivity)
  · have hdiff_nn : 0 ≤ |u| - |v| := sub_nonneg.mpr hvu
    calc
      |(sinc |u|) - (sinc |v|)|
          ≤ (|u| / 3) * (|u| - |v|) := aux_nonneg |v| |u| (abs_nonneg v) hvu hu
      _ = (max |u| |v| / 3) * |(|u| - |v|)| := by
          rw [max_eq_left hvu, abs_of_nonneg hdiff_nn]
      _ ≤ (max |u| |v| / 3) * |u - v| :=
          mul_le_mul_of_nonneg_left htri (by positivity)

/-- Tangential polar radius `s(z) = √(z₁^2 + z₂^2)` in normal product coordinates `z = (τ, z₁, z₂) ∈ ℝ³`. -/
def normalSphereRadius (z : R3) : ℝ :=
  Real.sqrt ((z 1) ^ 2 + (z 2) ^ 2)

theorem normalSphereRadius_nonneg (z : R3) : 0 ≤ normalSphereRadius z :=
  Real.sqrt_nonneg _

theorem normalSphereRadius_le_norm (z : R3) : normalSphereRadius z ≤ ‖z‖ := by
  unfold normalSphereRadius
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (z 0)]

/-- Geodesic normal-coordinate volume Jacobian `J(z, w) = sinc(s(z) / R) * sinc(s(w) / R)` on
`(ℝ × S_R^2)^2` (the paper). -/
def normalProductJacobian (R : ℝ) (z w : R3) : ℝ :=
  sinc (normalSphereRadius z / R) * sinc (normalSphereRadius w / R)

/-- **Geodesic Polar Volume Jacobian Error Bound (the paper §19)**:
for `R > 0` and `z, w ∈ ℝ³`, `|normalProductJacobian R z w| ≤ 1` (when `max ‖z‖ ‖w‖ ≤ R`) and
`|normalProductJacobian R z w - 1| ≤ (1 / 3) * (max ‖z‖ ‖w‖ / R)^2`! -/
theorem normalProductJacobian_rel_error {R : ℝ} (hR : 0 < R) (z w : R3)
    (hm : max ‖z‖ ‖w‖ ≤ R) :
    |normalProductJacobian R z w| ≤ 1 ∧
      |normalProductJacobian R z w - 1| ≤ (1 / 3) * (max ‖z‖ ‖w‖ / R) ^ 2 := by
  set m := max ‖z‖ ‖w‖
  set u1 := normalSphereRadius z / R
  set u2 := normalSphereRadius w / R
  have hu1_nn : 0 ≤ u1 := div_nonneg (normalSphereRadius_nonneg z) (le_of_lt hR)
  have hu2_nn : 0 ≤ u2 := div_nonneg (normalSphereRadius_nonneg w) (le_of_lt hR)
  have hu1_le_m : u1 ≤ m / R :=
    div_le_div_of_nonneg_right (le_trans (normalSphereRadius_le_norm z) (le_max_left _ _)) (le_of_lt hR)
  have hu2_le_m : u2 ≤ m / R :=
    div_le_div_of_nonneg_right (le_trans (normalSphereRadius_le_norm w) (le_max_right _ _)) (le_of_lt hR)
  have hmR_le1 : m / R ≤ 1 := (div_le_one hR).mpr hm
  have hb1 := sinc_bounds u1
  have hb2 := sinc_bounds u2
  have hs1_nn : 0 ≤ sinc u1 := by
    have : u1 ^ 2 ≤ 1 := by nlinarith
    linarith [hb1.1]
  have hs2_nn : 0 ≤ sinc u2 := by
    have : u2 ^ 2 ≤ 1 := by nlinarith
    linarith [hb2.1]
  unfold normalProductJacobian
  have hprod_nn : 0 ≤ sinc u1 * sinc u2 := mul_nonneg hs1_nn hs2_nn
  have hprod_le1 : sinc u1 * sinc u2 ≤ 1 := by
    calc
      sinc u1 * sinc u2 ≤ 1 * 1 := mul_le_mul hb1.2 hb2.2 hs2_nn zero_le_one
      _ = 1 := mul_one 1
  refine ⟨by rw [abs_of_nonneg hprod_nn]; exact hprod_le1, ?_⟩
  have hdiff :
      1 - sinc u1 * sinc u2 = (1 - sinc u1) * sinc u2 + (1 - sinc u2) := by ring
  rw [abs_sub_comm, abs_of_nonneg (by linarith), hdiff]
  have he1 : 1 - sinc u1 ≤ (m / R) ^ 2 / 6 := by
    have : u1 ^ 2 ≤ (m / R) ^ 2 := pow_le_pow_left₀ hu1_nn hu1_le_m 2
    linarith [hb1.1]
  have he2 : 1 - sinc u2 ≤ (m / R) ^ 2 / 6 := by
    have : u2 ^ 2 ≤ (m / R) ^ 2 := pow_le_pow_left₀ hu2_nn hu2_le_m 2
    linarith [hb2.1]
  have h1s2 : (1 - sinc u1) * sinc u2 ≤ (m / R) ^ 2 / 6 := by
    calc
      (1 - sinc u1) * sinc u2 ≤ ((m / R) ^ 2 / 6) * 1 :=
        mul_le_mul he1 hb2.2 hs2_nn (by positivity)
      _ = (m / R) ^ 2 / 6 := mul_one _
  linarith

/-- Explicit Riemannian exponential map from normal sphere tangent coordinates `(z₁, z₂)` to
`S_R^2 ⊂ ℝ³` centered at `(R, 0, 0) ∈ S_R^2`. -/
def sphereExpMap (R : ℝ) (z : R3) : R3 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | 0 => R * Real.cos (normalSphereRadius z / R)
    | 1 => sinc (normalSphereRadius z / R) * z 1
    | 2 => sinc (normalSphereRadius z / R) * z 2

/-- `sphereExpMap R z` lies on the sphere `S_R^2` of radius `R` (`‖sphereExpMap R z‖ = R` for `0 < R`). -/
theorem norm_sphereExpMap {R : ℝ} (hR : 0 < R) (z : R3) :
    ‖sphereExpMap R z‖ = R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hsq : ‖sphereExpMap R z‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp only [sphereExpMap, Real.norm_eq_abs, sq_abs]
    change (R * Real.cos (normalSphereRadius z / R)) ^ 2 +
      (sinc (normalSphereRadius z / R) * z 1) ^ 2 +
      (sinc (normalSphereRadius z / R) * z 2) ^ 2 = R ^ 2
    set s := normalSphereRadius z
    have hs_sq : s ^ 2 = (z 1) ^ 2 + (z 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    by_cases hu : s / R = 0
    · rw [hu, Real.cos_zero, mul_one]
      have hs0 : s = 0 := (div_eq_zero_iff.mp hu).resolve_right hR0
      have hz12 : (z 1) ^ 2 + (z 2) ^ 2 = 0 := by
        rw [← hs_sq, hs0, zero_pow (by norm_num)]
      have h0 : (sinc 0 * z 1) ^ 2 + (sinc 0 * z 2) ^ 2 = 0 := by
        calc
          (sinc 0 * z 1) ^ 2 + (sinc 0 * z 2) ^ 2 = (sinc 0) ^ 2 * ((z 1) ^ 2 + (z 2) ^ 2) := by ring
          _ = 0 := by rw [hz12, mul_zero]
      linarith
    · unfold sinc
      simp only [hu, ↓reduceIte]
      have hs0 : s ≠ 0 := fun h => hu (by simp [h])
      have hrew :
          (Real.sin (s / R) / (s / R) * z 1) ^ 2 + (Real.sin (s / R) / (s / R) * z 2) ^ 2 =
            (Real.sin (s / R) / (s / R)) ^ 2 * s ^ 2 := by
        rw [hs_sq]; ring
      rw [add_assoc, hrew]
      have hcancel : (Real.sin (s / R) / (s / R)) ^ 2 * s ^ 2 = R ^ 2 * (Real.sin (s / R)) ^ 2 := by
        field_simp [hR0, hs0]
      rw [hcancel]
      linear_combination R ^ 2 * Real.cos_sq_add_sin_sq (s / R)
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hR)] at hsqrt

/-- Cylinder chord distance `D_R(z, w)` pulled back to normal product coordinates `z, w ∈ ℝ³`
(`z 0` = cylinder time `τ`, `(z 1, z 2)` = geodesic normal sphere tangent coordinates on `S_R^2`,
the paper §11 and §19). -/
def cylNormalDist (R : ℝ) (z w : R3) : ℝ :=
  Real.sqrt
    (4 * R ^ 2 * (Real.sinh ((z 0 - w 0) / (2 * R))) ^ 2 +
      ‖sphereExpMap R z - sphereExpMap R w‖ ^ 2)

theorem cylNormalDist_nonneg (R : ℝ) (z w : R3) : 0 ≤ cylNormalDist R z w :=
  Real.sqrt_nonneg _

theorem cylNormalDist_comp_measurable {α : Type*} [MeasurableSpace α] {R : ℝ}
    {f g : α → R3} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : α => cylNormalDist R (f x) (g x)) := by
  unfold cylNormalDist
  have hsinc_meas : Measurable sinc := by
    unfold sinc
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Real.continuous_sin.measurable.div measurable_id)
  have hrad_meas : Measurable normalSphereRadius := by
    unfold normalSphereRadius
    exact (((measurable_coord_R3 1).pow_const 2).add
      ((measurable_coord_R3 2).pow_const 2)).sqrt
  have hexp_coord : ∀ i : Fin 3, Measurable (fun z : R3 => sphereExpMap R z i) := by
    intro i
    fin_cases i
    · dsimp only [sphereExpMap, WithLp.ofLp_toLp]
      exact measurable_const.mul (Real.continuous_cos.measurable.comp (hrad_meas.div_const R))
    · dsimp only [sphereExpMap, WithLp.ofLp_toLp]
      exact (hsinc_meas.comp (hrad_meas.div_const R)).mul (measurable_coord_R3 1)
    · dsimp only [sphereExpMap, WithLp.ofLp_toLp]
      exact (hsinc_meas.comp (hrad_meas.div_const R)).mul (measurable_coord_R3 2)
  have hdiff_sq :
      Measurable (fun x : α => ‖sphereExpMap R (f x) - sphereExpMap R (g x)‖ ^ 2) := by
    have hcongr :
        (fun x : α => ‖sphereExpMap R (f x) - sphereExpMap R (g x)‖ ^ 2) =
          fun x : α =>
            ∑ i : Fin 3, (sphereExpMap R (f x) i - sphereExpMap R (g x) i) ^ 2 := by
      ext x
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact (((hexp_coord i).comp hf).sub ((hexp_coord i).comp hg)).pow_const 2
  have htime :
      Measurable (fun x : α =>
        4 * R ^ 2 * (Real.sinh (((f x) 0 - (g x) 0) / (2 * R))) ^ 2) := by
    have hp0 : Measurable (fun x : α => ((f x) 0 - (g x) 0) / (2 * R)) :=
      (((measurable_coord_R3 0).comp hf).sub
        ((measurable_coord_R3 0).comp hg)).div_const (2 * R)
    exact measurable_const.mul ((Real.continuous_sinh.measurable.comp hp0).pow_const 2)
  exact (htime.add hdiff_sq).sqrt

theorem cylNormalDist_measurable (R : ℝ) :
    Measurable (fun p : R3 × R3 => cylNormalDist R p.1 p.2) :=
  cylNormalDist_comp_measurable measurable_fst measurable_snd

theorem cylNormalDist_fst_zero_measurable (R : ℝ) :
    Measurable (fun p : R3 × R3 => cylNormalDist R p.1 0) :=
  cylNormalDist_comp_measurable measurable_fst measurable_const

theorem cylNormalDist_snd_zero_measurable (R : ℝ) :
    Measurable (fun p : R3 × R3 => cylNormalDist R p.2 0) :=
  cylNormalDist_comp_measurable measurable_snd measurable_const

private theorem cylinder_time_sinh_sq_error
    {R m Δτ : ℝ} (hR : 0 < R) (hmR_le : m / R ≤ 1 / 2) (hΔτ_le : |Δτ| ≤ 2 * m) :
    |4 * R ^ 2 * (Real.sinh (Δτ / (2 * R))) ^ 2 - Δτ ^ 2| ≤ (m / R) ^ 2 * Δτ ^ 2 := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  set u := |Δτ| / (2 * R)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le_mR : u ≤ m / R := by
    dsimp [u]
    calc
      |Δτ| / (2 * R) ≤ (2 * m) / (2 * R) := div_le_div_of_nonneg_right hΔτ_le (by positivity)
      _ = m / R := by field_simp [hR0]
  have hu_half : u ≤ 1 / 2 := le_trans hu_le_mR hmR_le
  have hsh := sinh_cubic_taylor_Icc hu_nn hu_half
  have hsinh_sq_eq : (Real.sinh (Δτ / (2 * R))) ^ 2 = (Real.sinh u) ^ 2 := by
    dsimp [u]
    rcases le_total 0 Δτ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, neg_div, Real.sinh_neg, neg_sq]
  have hΔτ_sq : Δτ ^ 2 = 4 * R ^ 2 * u ^ 2 := by
    dsimp [u]
    have : |Δτ| ^ 2 = Δτ ^ 2 := sq_abs Δτ
    field_simp [hR0]
    nlinarith
  rw [hsinh_sq_eq]
  have hge : Δτ ^ 2 ≤ 4 * R ^ 2 * (Real.sinh u) ^ 2 := by
    rw [hΔτ_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_nn hsh.1 2) (by positivity)
  have hle : 4 * R ^ 2 * (Real.sinh u) ^ 2 - Δτ ^ 2 ≤ (m / R) ^ 2 * Δτ ^ 2 := by
    rw [hΔτ_sq]
    have hsh2 : (Real.sinh u) ^ 2 ≤ u ^ 2 * (1 + u ^ 2) := by
      have h1 : (Real.sinh u) ^ 2 ≤ (u + u ^ 3 / 3) ^ 2 :=
        pow_le_pow_left₀ (le_trans hu_nn hsh.1) hsh.2 2
      have h2 : (u + u ^ 3 / 3) ^ 2 ≤ u ^ 2 * (1 + u ^ 2) := by
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
        have hfac : (u + u ^ 3 / 3) ^ 2 =
            u ^ 2 * (1 + (2 / 3) * u ^ 2 + (1 / 9) * (u ^ 2) ^ 2) := by ring
        have hin : 1 + (2 / 3) * u ^ 2 + (1 / 9) * (u ^ 2) ^ 2 ≤ 1 + u ^ 2 := by
          nlinarith [sq_nonneg u]
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hin (sq_nonneg u)
      exact le_trans h1 h2
    have hu2_m : u ^ 2 ≤ (m / R) ^ 2 := pow_le_pow_left₀ hu_nn hu_le_mR 2
    calc
      4 * R ^ 2 * (Real.sinh u) ^ 2 - 4 * R ^ 2 * u ^ 2
          ≤ 4 * R ^ 2 * (u ^ 2 * (1 + u ^ 2)) - 4 * R ^ 2 * u ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left hsh2 (by positivity : 0 ≤ 4 * R ^ 2)]
      _ = u ^ 2 * (4 * R ^ 2 * u ^ 2) := by ring
      _ ≤ (m / R) ^ 2 * (4 * R ^ 2 * u ^ 2) :=
          mul_le_mul_of_nonneg_right hu2_m (by positivity)
  rw [abs_of_nonneg (by linarith)]
  exact hle

private theorem sphereExpMap_cos_diff_sq_le
    {R m s1 s2 Δξ_sq : ℝ} (hR : 0 < R) (hmR_le : m / R ≤ 1 / 2)
    (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2) (hs1_le_m : s1 ≤ m) (hs2_le_m : s2 ≤ m)
    (hs_diff_sq : (s1 - s2) ^ 2 ≤ Δξ_sq) :
    (R * (Real.cos (s1 / R) - Real.cos (s2 / R))) ^ 2 ≤ (m / R) ^ 2 * Δξ_sq := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hcos_lip : |Real.cos (s1 / R) - Real.cos (s2 / R)| ≤ (m / R) * |s1 / R - s2 / R| := by
    have aux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ m / R →
        |Real.cos b - Real.cos a| ≤ (m / R) * (b - a) := by
      intro a b ha hab hbm
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f := Real.cos)
          (f' := fun x => -Real.sin x) hab_lt Real.continuous_cos.continuousOn
          (fun x _ => Real.hasDerivAt_cos x)
        have hsub : Real.cos b - Real.cos a = (-Real.sin c) * (b - a) :=
          ((eq_div_iff (ne_of_gt (sub_pos.mpr hab_lt))).mp hslope).symm
        have hc_nn : 0 ≤ c := le_of_lt (lt_of_le_of_lt ha hc.1)
        have hsin_c : |Real.sin c| ≤ m / R := by
          have hsc := sin_cos_cubic_taylor_nonneg hc_nn
          have hsin_nn : 0 ≤ Real.sin c :=
            Real.sin_nonneg_of_nonneg_of_le_pi hc_nn
              (by linarith [hc.2, hbm, hmR_le, Real.two_le_pi])
          rw [abs_of_nonneg hsin_nn]
          exact le_trans hsc.2.1 (le_trans (le_of_lt hc.2) hbm)
        rw [hsub, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hab_lt)]
        exact mul_le_mul_of_nonneg_right hsin_c (by linarith)
    rcases le_total (s1 / R) (s2 / R) with h12 | h21
    · have h21_nn : 0 ≤ s2 / R - s1 / R := by linarith
      rw [abs_sub_comm (Real.cos (s1 / R)) (Real.cos (s2 / R)),
        abs_sub_comm (s1 / R) (s2 / R), abs_of_nonneg h21_nn]
      exact aux (s1 / R) (s2 / R) (by positivity) h12
        (div_le_div_of_nonneg_right hs2_le_m (le_of_lt hR))
    · have h12_nn : 0 ≤ s1 / R - s2 / R := by linarith
      rw [abs_of_nonneg h12_nn]
      exact aux (s2 / R) (s1 / R) (by positivity) h21
        (div_le_div_of_nonneg_right hs1_le_m (le_of_lt hR))
  have hR_cos : |R * (Real.cos (s1 / R) - Real.cos (s2 / R))| ≤ (m / R) * |s1 - s2| := by
    rw [abs_mul, abs_of_pos hR]
    calc
      R * |Real.cos (s1 / R) - Real.cos (s2 / R)|
          ≤ R * ((m / R) * |s1 / R - s2 / R|) := mul_le_mul_of_nonneg_left hcos_lip (le_of_lt hR)
      _ = (m / R) * (R * |(s1 - s2) / R|) := by rw [sub_div]; ring
      _ = (m / R) * |s1 - s2| := by
          rw [abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR0]
  calc
    (R * (Real.cos (s1 / R) - Real.cos (s2 / R))) ^ 2
        = |R * (Real.cos (s1 / R) - Real.cos (s2 / R))| ^ 2 := (sq_abs _).symm
    _ ≤ ((m / R) * |s1 - s2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR_cos 2
    _ = (m / R) ^ 2 * (s1 - s2) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ (m / R) ^ 2 * Δξ_sq :=
        mul_le_mul_of_nonneg_left hs_diff_sq (sq_nonneg _)

private theorem sphereExpMap_sinc_bounds
    {R m s1 s2 : ℝ} (hR : 0 < R) (hmR_le : m / R ≤ 1 / 2)
    (hs1_nn : 0 ≤ s1) (hs2_nn : 0 ≤ s2) (hs1_le_m : s1 ≤ m) (hs2_le_m : s2 ≤ m) :
    |sinc (s1 / R) - 1| ≤ (1 / 6) * (m / R) ^ 2 ∧
      |sinc (s1 / R) - sinc (s2 / R)| ≤ (m / (3 * R ^ 2)) * |s1 - s2| := by
  refine ⟨?_, ?_⟩
  · have hb := sinc_bounds (s1 / R)
    have hle : (s1 / R) ^ 2 ≤ (m / R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs1_le_m (le_of_lt hR)) 2
    rw [abs_le]
    exact ⟨by linarith [hb.1], by linarith [hb.2, sq_nonneg (m / R)]⟩
  · have hu1 : |s1 / R| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (div_le_div_of_nonneg_right hs1_le_m (le_of_lt hR)) (by linarith [hmR_le])
    have hu2 : |s2 / R| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (div_le_div_of_nonneg_right hs2_le_m (le_of_lt hR)) (by linarith [hmR_le])
    have hlip := sinc_lipschitz_Icc hu1 hu2
    have hmax : max |s1 / R| |s2 / R| ≤ m / R := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact max_le (div_le_div_of_nonneg_right hs1_le_m (le_of_lt hR))
        (div_le_div_of_nonneg_right hs2_le_m (le_of_lt hR))
    calc
      |sinc (s1 / R) - sinc (s2 / R)|
          ≤ (max |s1 / R| |s2 / R| / 3) * |s1 / R - s2 / R| := hlip
      _ ≤ ((m / R) / 3) * (|s1 - s2| / R) := by
          have hsub_R : |s1 / R - s2 / R| = |s1 - s2| / R := by
            rw [← sub_div, abs_div, abs_of_pos hR]
          rw [hsub_R]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hmax (by norm_num : (0 : ℝ) ≤ 3)) (by positivity)
      _ = (m / (3 * R ^ 2)) * |s1 - s2| := by ring

private theorem sphereExpMap_tangential_alg_error
    {R m z1 z2 w1 w2 s1 s2 φ1 φ2 : ℝ}
    (hR : 0 < R) (hm_nn : 0 ≤ m) (hmR_le : m / R ≤ 1 / 2)
    (hs2_nn : 0 ≤ s2) (hs2_le_m : s2 ≤ m)
    (hs2_sq : s2 ^ 2 = w1 ^ 2 + w2 ^ 2)
    (hs_diff_sq : (s1 - s2) ^ 2 ≤ (z1 - w1) ^ 2 + (z2 - w2) ^ 2)
    (hφ1_err : |φ1 - 1| ≤ (1 / 6) * (m / R) ^ 2)
    (hφ12_err : |φ1 - φ2| ≤ (m / (3 * R ^ 2)) * |s1 - s2|) :
    |((φ1 * z1 - φ2 * w1) ^ 2 + (φ1 * z2 - φ2 * w2) ^ 2) -
        ((z1 - w1) ^ 2 + (z2 - w2) ^ 2)| ≤
      (43 / 32) * (m / R) ^ 2 * ((z1 - w1) ^ 2 + (z2 - w2) ^ 2) := by
  have hrew1 : φ1 * z1 - φ2 * w1 = (z1 - w1) + ((φ1 - 1) * (z1 - w1) + (φ1 - φ2) * w1) := by ring
  have hrew2 : φ1 * z2 - φ2 * w2 = (z2 - w2) + ((φ1 - 1) * (z2 - w2) + (φ1 - φ2) * w2) := by ring
  rw [hrew1, hrew2]
  generalize hv1 : z1 - w1 = v1 at hs_diff_sq ⊢
  generalize hv2 : z2 - w2 = v2 at hs_diff_sq ⊢
  have hquad :
      ((φ1 - 1) * v1 + (φ1 - φ2) * w1) ^ 2 + ((φ1 - 1) * v2 + (φ1 - φ2) * w2) ^ 2 ≤
        (3 / 2) * (φ1 - 1) ^ 2 * (v1 ^ 2 + v2 ^ 2) + 3 * (φ1 - φ2) ^ 2 * s2 ^ 2 := by
    rw [hs2_sq]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * (φ1 - 1) * v1 - (φ1 - φ2) * w1),
      sq_nonneg ((1 / 2 : ℝ) * (φ1 - 1) * v2 - (φ1 - φ2) * w2)]
  generalize hδ1 : (φ1 - 1) * v1 + (φ1 - φ2) * w1 = δ1 at hquad ⊢
  generalize hδ2 : (φ1 - 1) * v2 + (φ1 - φ2) * w2 = δ2 at hquad ⊢
  generalize hΔξ : v1 ^ 2 + v2 ^ 2 = Δξ_sq at hs_diff_sq hquad ⊢
  have hΔξ_nn : 0 ≤ Δξ_sq := by rw [← hΔξ]; positivity
  have hδ_sq : δ1 ^ 2 + δ2 ^ 2 ≤ (3 / 8) * (m / R) ^ 4 * Δξ_sq := by
    have hp1 : (φ1 - 1) ^ 2 ≤ (1 / 36) * (m / R) ^ 4 := by
      rw [← sq_abs (φ1 - 1)]
      calc
        |φ1 - 1| ^ 2 ≤ ((1 / 6) * (m / R) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hφ1_err 2
        _ = (1 / 36) * (m / R) ^ 4 := by ring
    have hp2 : (φ1 - φ2) ^ 2 * s2 ^ 2 ≤ (1 / 9) * (m / R) ^ 4 * Δξ_sq := by
      rw [← sq_abs (φ1 - φ2)]
      have h1 : |φ1 - φ2| ^ 2 ≤ (m / (3 * R ^ 2)) ^ 2 * (s1 - s2) ^ 2 := by
        calc
          |φ1 - φ2| ^ 2 ≤ ((m / (3 * R ^ 2)) * |s1 - s2|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hφ12_err 2
          _ = (m / (3 * R ^ 2)) ^ 2 * (s1 - s2) ^ 2 := by rw [mul_pow, sq_abs]
      have hs2_m2 : s2 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hs2_nn hs2_le_m 2
      calc
        |φ1 - φ2| ^ 2 * s2 ^ 2
            ≤ ((m / (3 * R ^ 2)) ^ 2 * (s1 - s2) ^ 2) * m ^ 2 :=
              mul_le_mul h1 hs2_m2 (sq_nonneg s2) (by positivity)
        _ = (1 / 9) * (m / R) ^ 4 * (s1 - s2) ^ 2 := by ring
        _ ≤ (1 / 9) * (m / R) ^ 4 * Δξ_sq :=
            mul_le_mul_of_nonneg_left hs_diff_sq (by positivity)
    have hm1 :
        (3 / 2) * (φ1 - 1) ^ 2 * Δξ_sq ≤ (3 / 2) * ((1 / 36) * (m / R) ^ 4) * Δξ_sq :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp1 (by norm_num)) hΔξ_nn
    have hm2 :
        3 * ((φ1 - φ2) ^ 2 * s2 ^ 2) ≤ 3 * ((1 / 9) * (m / R) ^ 4 * Δξ_sq) :=
      mul_le_mul_of_nonneg_left hp2 (by norm_num)
    linarith
  have hexp_sq :
      ((v1 + δ1) ^ 2 + (v2 + δ2) ^ 2) - Δξ_sq =
        2 * (v1 * δ1 + v2 * δ2) + (δ1 ^ 2 + δ2 ^ 2) := by
    rw [← hΔξ]; ring
  rw [hexp_sq]
  have hcs_vδ : |2 * (v1 * δ1 + v2 * δ2)| ≤ (5 / 4) * (m / R) ^ 2 * Δξ_sq := by
    have hcs2d : (v1 * δ1 + v2 * δ2) ^ 2 ≤ Δξ_sq * (δ1 ^ 2 + δ2 ^ 2) := by
      rw [← hΔξ]
      nlinarith [sq_nonneg (v1 * δ2 - v2 * δ1)]
    have hsq : (2 * (v1 * δ1 + v2 * δ2)) ^ 2 ≤ ((5 / 4) * (m / R) ^ 2 * Δξ_sq) ^ 2 := by
      have hmR4_nn : 0 ≤ (m / R) ^ 4 * Δξ_sq ^ 2 :=
        mul_nonneg (pow_nonneg (div_nonneg hm_nn (le_of_lt hR)) 4) (sq_nonneg Δξ_sq)
      calc
        (2 * (v1 * δ1 + v2 * δ2)) ^ 2 = 4 * (v1 * δ1 + v2 * δ2) ^ 2 := by ring
        _ ≤ 4 * (Δξ_sq * (δ1 ^ 2 + δ2 ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs2d (by norm_num)
        _ ≤ 4 * (Δξ_sq * ((3 / 8) * (m / R) ^ 4 * Δξ_sq)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_sq hΔξ_nn) (by norm_num)
        _ = (3 / 2) * ((m / R) ^ 4 * Δξ_sq ^ 2) := by ring
        _ ≤ (25 / 16) * ((m / R) ^ 4 * Δξ_sq ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hmR4_nn
        _ = ((5 / 4) * (m / R) ^ 2 * Δξ_sq) ^ 2 := by ring
    rw [← sq_abs (2 * (v1 * δ1 + v2 * δ2))] at hsq
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hδ_quad : |δ1 ^ 2 + δ2 ^ 2| ≤ (3 / 32) * (m / R) ^ 2 * Δξ_sq := by
    rw [abs_of_nonneg (add_nonneg (sq_nonneg δ1) (sq_nonneg δ2))]
    have hmR_nn : 0 ≤ m / R := div_nonneg hm_nn (le_of_lt hR)
    have hmR2 : (m / R) ^ 2 ≤ 1 / 4 := by nlinarith
    calc
      δ1 ^ 2 + δ2 ^ 2 ≤ (3 / 8) * (m / R) ^ 4 * Δξ_sq := hδ_sq
      _ = ((3 / 8) * (m / R) ^ 2 * Δξ_sq) * (m / R) ^ 2 := by ring
      _ ≤ ((3 / 8) * (m / R) ^ 2 * Δξ_sq) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hmR2 (by positivity)
      _ = (3 / 32) * (m / R) ^ 2 * Δξ_sq := by ring
  calc
    |2 * (v1 * δ1 + v2 * δ2) + (δ1 ^ 2 + δ2 ^ 2)|
        ≤ |2 * (v1 * δ1 + v2 * δ2)| + |δ1 ^ 2 + δ2 ^ 2| := abs_add_le _ _
    _ ≤ (5 / 4) * (m / R) ^ 2 * Δξ_sq + (3 / 32) * (m / R) ^ 2 * Δξ_sq :=
        add_le_add hcs_vδ hδ_quad
    _ = (43 / 32) * (m / R) ^ 2 * Δξ_sq := by ring

private theorem chord_dist_error_of_sq_error
    {R m D e : ℝ} (hR : 0 < R) (hm_nn : 0 ≤ m) (hmR_le : m / R ≤ 1 / 2)
    (hD_nn : 0 ≤ D) (he_pos : 0 < e)
    (hsq_err : |D ^ 2 - e ^ 2| ≤ (75 / 32) * (m / R) ^ 2 * e ^ 2) :
    |D - e| ≤ (3 / 2) * (m / R) ^ 2 * e := by
  have hD_ge : (5 / 8) * e ≤ D := by
    have hmR_nn : 0 ≤ m / R := div_nonneg hm_nn (le_of_lt hR)
    have hmR2 : (m / R) ^ 2 ≤ 1 / 4 := by nlinarith
    have hlo : -((75 / 32) * (1 / 4) * e ^ 2) ≤ D ^ 2 - e ^ 2 := by
      have h1 := (abs_le.mp hsq_err).1
      have h2 : (75 / 32) * (m / R) ^ 2 * e ^ 2 ≤ (75 / 32) * (1 / 4) * e ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmR2 (by norm_num)) (sq_nonneg e)
      linarith
    have hsq_ge : ((5 / 8) * e) ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg e]
    have hsqrt := Real.sqrt_le_sqrt hsq_ge
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hD_nn] at hsqrt
  have hsum_ge : (13 / 8) * e ≤ D + e := by linarith
  have hsum_pos : 0 < D + e := by linarith
  have hquot : |D - e| = |D ^ 2 - e ^ 2| / (D + e) := by
    have : D ^ 2 - e ^ 2 = (D - e) * (D + e) := by ring
    rw [this, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ (ne_of_gt hsum_pos)]
  rw [hquot]
  calc
    |D ^ 2 - e ^ 2| / (D + e)
        ≤ ((75 / 32) * (m / R) ^ 2 * e ^ 2) / ((13 / 8) * e) := by
          refine le_trans (div_le_div_of_nonneg_right hsq_err (le_of_lt hsum_pos)) ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_ge
    _ = (75 / 52) * (m / R) ^ 2 * e := by
        have he0 : e ≠ 0 := ne_of_gt he_pos
        field_simp [he0]
        ring
    _ ≤ (3 / 2) * (m / R) ^ 2 * e := by
        have : (0 : ℝ) ≤ (m / R) ^ 2 * e := by positivity
        nlinarith

/-- **Cylinder Chord vs. Normal Product Distance Relative Error Bound (the paper)**:
for ALL `z, w ∈ ℝ³` in the normal region `max ‖z‖ ‖w‖ ≤ R / 2` (`R > 0`),
`|cylNormalDist R z w - ‖z - w‖| ≤ (3 / 2) * (max ‖z‖ ‖w‖ / R)^2 * ‖z - w‖`.
Applying this to `(z, 0)`, `(w, 0)`, and `(z, w)` discharges all three edge-length Taylor bounds of
`Ordered.Curvature.normal_coords_triangle_pointwise_error` simultaneously! -/
theorem cylinder_normal_chord_rel_error {R : ℝ} (hR : 0 < R) (z w : R3)
    (hm : max ‖z‖ ‖w‖ ≤ R / 2) :
    |cylNormalDist R z w - ‖z - w‖| ≤ (3 / 2) * (max ‖z‖ ‖w‖ / R) ^ 2 * ‖z - w‖ := by
  by_cases hzw : z = w
  · subst hzw
    simp [cylNormalDist]
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hm_nn : 0 ≤ max ‖z‖ ‖w‖ := le_trans (norm_nonneg z) (le_max_left _ _)
  have hmR_le : max ‖z‖ ‖w‖ / R ≤ 1 / 2 := by
    calc
      max ‖z‖ ‖w‖ / R ≤ (R / 2) / R := div_le_div_of_nonneg_right hm (le_of_lt hR)
      _ = 1 / 2 := by field_simp [hR0]
  have hz_norm_sq : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hΔτ_le : |z 0 - w 0| ≤ 2 * max ‖z‖ ‖w‖ := by
    have hz0 : |z 0| ≤ ‖z‖ := by
      have := hz_norm_sq z
      have hsq : |z 0| ^ 2 ≤ ‖z‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2
    have hw0 : |w 0| ≤ ‖w‖ := by
      have := hz_norm_sq w
      have hsq : |w 0| ^ 2 ≤ ‖w‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg w)).2
    calc
      |z 0 - w 0| ≤ |z 0| + |w 0| := abs_sub _ _
      _ ≤ ‖z‖ + ‖w‖ := add_le_add hz0 hw0
      _ ≤ max ‖z‖ ‖w‖ + max ‖z‖ ‖w‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖z‖ ‖w‖ := by ring
  have htime_err := cylinder_time_sinh_sq_error hR hmR_le hΔτ_le
  have hs1_nn : 0 ≤ normalSphereRadius z := normalSphereRadius_nonneg z
  have hs2_nn : 0 ≤ normalSphereRadius w := normalSphereRadius_nonneg w
  have hs1_le_m : normalSphereRadius z ≤ max ‖z‖ ‖w‖ :=
    le_trans (normalSphereRadius_le_norm z) (le_max_left _ _)
  have hs2_le_m : normalSphereRadius w ≤ max ‖z‖ ‖w‖ :=
    le_trans (normalSphereRadius_le_norm w) (le_max_right _ _)
  have hs1_sq : (normalSphereRadius z) ^ 2 = (z 1) ^ 2 + (z 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hs2_sq : (normalSphereRadius w) ^ 2 = (w 1) ^ 2 + (w 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hs_diff_sq :
      (normalSphereRadius z - normalSphereRadius w) ^ 2 ≤ (z 1 - w 1) ^ 2 + (z 2 - w 2) ^ 2 := by
    have hcs_2d : (z 1 * w 1 + z 2 * w 2) ^ 2 ≤ (normalSphereRadius z * normalSphereRadius w) ^ 2 := by
      rw [mul_pow, hs1_sq, hs2_sq]
      nlinarith [sq_nonneg (z 1 * w 2 - z 2 * w 1)]
    have hdot_le : z 1 * w 1 + z 2 * w 2 ≤ normalSphereRadius z * normalSphereRadius w :=
      (abs_le_of_sq_le_sq' hcs_2d (mul_nonneg hs1_nn hs2_nn)).2
    nlinarith
  have hcos_sq :=
    sphereExpMap_cos_diff_sq_le hR hmR_le hs1_nn hs2_nn hs1_le_m hs2_le_m hs_diff_sq
  have hsinc :=
    sphereExpMap_sinc_bounds hR hmR_le hs1_nn hs2_nn hs1_le_m hs2_le_m
  have htang_err :=
    sphereExpMap_tangential_alg_error hR hm_nn hmR_le hs2_nn hs2_le_m hs2_sq hs_diff_sq
      hsinc.1 hsinc.2
  have he_sq : ‖z - w‖ ^ 2 = (z 0 - w 0) ^ 2 + ((z 1 - w 1) ^ 2 + (z 2 - w 2) ^ 2) := by
    rw [hz_norm_sq (z - w)]
    simp only [PiLp.sub_apply]
    ring
  have hD_sq :
      (cylNormalDist R z w) ^ 2 =
        4 * R ^ 2 * (Real.sinh ((z 0 - w 0) / (2 * R))) ^ 2 +
          ((R * (Real.cos (normalSphereRadius z / R) - Real.cos (normalSphereRadius w / R))) ^ 2 +
            ((sinc (normalSphereRadius z / R) * z 1 - sinc (normalSphereRadius w / R) * w 1) ^ 2 +
              (sinc (normalSphereRadius z / R) * z 2 - sinc (normalSphereRadius w / R) * w 2) ^ 2)) := by
    unfold cylNormalDist
    rw [Real.sq_sqrt (by positivity), hz_norm_sq (sphereExpMap R z - sphereExpMap R w)]
    simp only [PiLp.sub_apply, sphereExpMap]
    ring
  refine chord_dist_error_of_sq_error hR hm_nn hmR_le (cylNormalDist_nonneg R z w)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)) ?_
  rw [hD_sq, he_sq]
  generalize hA : 4 * R ^ 2 * (Real.sinh ((z 0 - w 0) / (2 * R))) ^ 2 = A at htime_err ⊢
  generalize hA0 : (z 0 - w 0) ^ 2 = A0 at htime_err ⊢
  generalize hB : (R * (Real.cos (normalSphereRadius z / R) - Real.cos (normalSphereRadius w / R))) ^ 2 = B at hcos_sq ⊢
  generalize hC :
    (sinc (normalSphereRadius z / R) * z 1 - sinc (normalSphereRadius w / R) * w 1) ^ 2 +
      (sinc (normalSphereRadius z / R) * z 2 - sinc (normalSphereRadius w / R) * w 2) ^ 2 = C at htang_err ⊢
  generalize hC0 : (z 1 - w 1) ^ 2 + (z 2 - w 2) ^ 2 = C0 at hcos_sq htang_err ⊢
  generalize hμ : (max ‖z‖ ‖w‖ / R) ^ 2 = μ at htime_err hcos_sq htang_err ⊢
  have hB_nn : 0 ≤ B := by rw [← hB]; exact sq_nonneg _
  have hA0_nn : 0 ≤ A0 := by rw [← hA0]; exact sq_nonneg _
  have hC0_nn : 0 ≤ C0 := by rw [← hC0]; positivity
  have hμ_nn : 0 ≤ μ := by rw [← hμ]; exact sq_nonneg _
  have hrew : (A + (B + C)) - (A0 + C0) = (A - A0) + B + (C - C0) := by ring
  rw [hrew]
  have habs : |(A - A0) + B + (C - C0)| ≤ |A - A0| + B + |C - C0| := by
    have h1 := abs_add_le ((A - A0) + B) (C - C0)
    have h2 := abs_add_le (A - A0) B
    rw [abs_of_nonneg hB_nn] at h2
    linarith
  nlinarith

/-- **Pointwise Normal-Coordinate Cylinder Triangle Bound (the paper §19)**:
combines `cylinder_normal_chord_rel_error` (`cd = 3/2`), `normalProductJacobian_rel_error`
(`cJ = 1/3`), and `Ordered.Curvature.normal_coords_triangle_pointwise_error` without any
Taylor hypothesis. -/
theorem normal_coords_cylinder_triangle_pointwise_bound_R3
    {R : ℝ} (hR : 0 < R) {z w : R3}
    (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) (hzw : 0 < ‖z - w‖)
    (hm : max ‖z‖ ‖w‖ ≤ R / 2) :
    |normalProductJacobian R z w *
        ((Ordered.Curvature.yukawaG (cylNormalDist R z 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R w 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R z w)) ^ 2) -
      ((Ordered.Curvature.yukawaG ‖z‖) ^ 2 *
        (Ordered.Curvature.yukawaG ‖w‖) ^ 2 *
        (Ordered.Curvature.yukawaG ‖z - w‖) ^ 2)| ≤
      (((2326 : ℝ) / (16 * Real.pi ^ 2) ^ 3) / R ^ 2) *
        ((max ‖z‖ ‖w‖) ^ 2 * (1 + max ‖z‖ ‖w‖) * Real.exp (-(max ‖z‖ ‖w‖) / 2)) /
        (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2) := by
  set m := max ‖z‖ ‖w‖
  have hmR_nn : 0 ≤ m / R := div_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) (le_of_lt hR)
  have hmR_le : m / R ≤ 1 / 2 := by
    calc
      m / R ≤ (R / 2) / R := div_le_div_of_nonneg_right hm (le_of_lt hR)
      _ = 1 / 2 := by field_simp [ne_of_gt hR]
  have hsmall : (3 / 2 : ℝ) * (m / R) ^ 2 ≤ 1 / 2 := by nlinarith
  have hd1 : |cylNormalDist R z 0 - ‖z‖| ≤ (3 / 2) * (m / R) ^ 2 * ‖z‖ := by
    have h0 := cylinder_normal_chord_rel_error hR z 0
      (by simp [norm_zero]; exact le_trans (le_max_left ‖z‖ ‖w‖) hm)
    simp only [sub_zero, norm_zero, max_eq_left (norm_nonneg z)] at h0
    have hle : (‖z‖ / R) ^ 2 ≤ (m / R) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_left ‖z‖ ‖w‖) (le_of_lt hR)) 2
    exact le_trans h0 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (le_of_lt hz))
  have hd2 : |cylNormalDist R w 0 - ‖w‖| ≤ (3 / 2) * (m / R) ^ 2 * ‖w‖ := by
    have h0 := cylinder_normal_chord_rel_error hR w 0
      (by simp [norm_zero]; exact le_trans (le_max_right ‖z‖ ‖w‖) hm)
    simp only [sub_zero, norm_zero, max_eq_left (norm_nonneg w)] at h0
    have hle : (‖w‖ / R) ^ 2 ≤ (m / R) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_right ‖z‖ ‖w‖) (le_of_lt hR)) 2
    exact le_trans h0 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (le_of_lt hw))
  have hd3 : |cylNormalDist R z w - ‖z - w‖| ≤ (3 / 2) * (m / R) ^ 2 * ‖z - w‖ :=
    cylinder_normal_chord_rel_error hR z w hm
  have hJ := normalProductJacobian_rel_error hR z w (by linarith)
  have hmain := Ordered.Curvature.normal_coords_triangle_pointwise_error
    (d1 := cylNormalDist R z 0) (d2 := cylNormalDist R w 0) (d3 := cylNormalDist R z w)
    (e1 := ‖z‖) (e2 := ‖w‖) (e3 := ‖z - w‖)
    (J := normalProductJacobian R z w) (R := R) (cd := 3 / 2) (cJ := 1 / 3)
    hz hw hzw (norm_sub_le z w) (by norm_num) (by norm_num) hsmall
    hd1 hd2 hd3 hJ.2 (le_trans hJ.1 one_le_two)
  refine le_trans hmain ?_
  have hconst : 1536 * (3 / 2 : ℝ) + 64 * (1 / 3 : ℝ) ≤ 2326 := by norm_num
  have hfac_nn :
      0 ≤ ((m ^ 2 * (1 + m) * Real.exp (-m / 2)) / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)) /
        ((16 * Real.pi ^ 2) ^ 3 * R ^ 2) := by
    positivity
  have hrew : ∀ C : ℝ,
      ((C / (16 * Real.pi ^ 2) ^ 3) / R ^ 2) *
          (m ^ 2 * (1 + m) * Real.exp (-m / 2)) / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2) =
        C * (((m ^ 2 * (1 + m) * Real.exp (-m / 2)) / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)) /
          ((16 * Real.pi ^ 2) ^ 3 * R ^ 2)) := by
    intro C; ring
  rw [hrew, hrew]
  exact mul_le_mul_of_nonneg_right hconst hfac_nn

/-! ## 3. 6D Dyadic Shell Singular Integrability, Scale Invariance, and Exponential Tails -/

/-- Dyadic 6D shell `S_r = {(z, w) ∈ ℝ³ × ℝ³ | r / 2 < max ‖z‖ ‖w‖ ≤ r}`. -/
def shell6D (r : ℝ) : Set (R3 × R3) :=
  {p | r / 2 < max ‖p.1‖ ‖p.2‖ ∧ max ‖p.1‖ ‖p.2‖ ≤ r}

/-- Unit 6D shell `S_1 = {(z, w) ∈ ℝ³ × ℝ³ | 1 / 2 < max ‖z‖ ‖w‖ ≤ 1}`. -/
def unitShell6D : Set (R3 × R3) :=
  shell6D 1

/-- Scale-homogeneous 6D singular triangle kernel `1 / (‖z‖^2 ‖w‖^2 ‖z - w‖^2)` on `ℝ³ × ℝ³`. -/
def triSingKernel (p : R3 × R3) : ℝ :=
  1 / (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 * ‖p.1 - p.2‖ ^ 2)

theorem shell6D_measurable (r : ℝ) : MeasurableSet (shell6D r) := by
  have hm : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

theorem triSingKernel_nonneg (p : R3 × R3) : 0 ≤ triSingKernel p := by
  unfold triSingKernel
  positivity

theorem triSingKernel_measurable : Measurable triSingKernel := by
  unfold triSingKernel
  have h1 : Measurable (fun p : R3 × R3 => ‖p.1‖ ^ 2) :=
    ((continuous_norm.comp continuous_fst).measurable).pow_const 2
  have h2 : Measurable (fun p : R3 × R3 => ‖p.2‖ ^ 2) :=
    ((continuous_norm.comp continuous_snd).measurable).pow_const 2
  have h3 : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) :=
    (((continuous_fst.sub continuous_snd).norm).measurable).pow_const 2
  exact measurable_const.div ((h1.mul h2).mul h3)

/-- **6D Unit-Shell Disjoint-Singularities Integrability and Bound (the paper)**:
`triSingKernel` is `IntegrableOn` `unitShell6D` (`1/2 < max ‖z‖ ‖w‖ ≤ 1`) on `ℝ³ × ℝ³` with
`∫_{unitShell6D} 1 / (‖z‖^2 ‖w‖^2 ‖z - w‖^2) dz dw ≤ 1024 π^2`. -/
theorem integrableOn_and_setIntegral_triSingKernel_unitShell6D :
    IntegrableOn triSingKernel unitShell6D (volume : Measure (R3 × R3)) ∧
      (∫ p in unitShell6D, triSingKernel p) ≤ 1024 * Real.pi ^ 2 := by
  let U1 : Set (R3 × R3) := {p | 1 / 2 < ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}
  let U2 : Set (R3 × R3) := {p | 1 / 2 < ‖p.2‖ ∧ ‖p.2‖ ≤ 1 ∧ ‖p.1‖ ≤ 1}
  have hU1_meas : MeasurableSet U1 := by
    have hn1 : Measurable (fun p : R3 × R3 => ‖p.1‖) :=
      (continuous_norm.comp continuous_fst).measurable
    have hn2 : Measurable (fun p : R3 × R3 => ‖p.2‖) :=
      (continuous_norm.comp continuous_snd).measurable
    exact (measurableSet_lt measurable_const hn1).inter
      ((measurableSet_le hn1 measurable_const).inter (measurableSet_le hn2 measurable_const))
  have hU2_meas : MeasurableSet U2 := by
    have : U2 = Prod.swap ⁻¹' U1 := by
      ext ⟨z, w⟩
      simp [U1, U2]
    rw [this]
    exact hU1_meas.preimage measurable_swap
  -- Dominate `U1.indicator triSingKernel` on `R3 × R3` by
  -- `p ↦ (closedBall 0 1).indicator (fun _ => 1) p.1 * (closedBall 0 1).indicator (fun w => 32 * (1 / ‖w‖^2 + 1 / ‖w - p.1‖^2)) p.2`:
  let dom1 : R3 × R3 → ℝ := fun p =>
    (closedBall (0 : R3) 1).indicator
      (fun z =>
        (closedBall (0 : R3) 1).indicator
          (fun w => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2)) p.2) p.1
  have hdom1_meas : Measurable dom1 := by
    have hinner : Measurable (fun p : R3 × R3 =>
        (closedBall (0 : R3) 1).indicator
          (fun w => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - p.1‖ ^ 2)) p.2) := by
      have hset : MeasurableSet ((univ : Set R3) ×ˢ closedBall (0 : R3) 1) :=
        MeasurableSet.univ.prod measurableSet_closedBall
      have hfn : Measurable (fun p : R3 × R3 => 32 * (1 / ‖p.2‖ ^ 2 + 1 / ‖p.2 - p.1‖ ^ 2)) :=
        measurable_const.mul
          ((measurable_const.div (((continuous_norm.comp continuous_snd).measurable).pow_const 2)).add
            (measurable_const.div ((((continuous_snd.sub continuous_fst).norm).measurable).pow_const 2)))
      have heq :
          (fun p : R3 × R3 =>
            (closedBall (0 : R3) 1).indicator
              (fun w => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - p.1‖ ^ 2)) p.2) =
          ((univ : Set R3) ×ˢ closedBall (0 : R3) 1).indicator
            (fun p => 32 * (1 / ‖p.2‖ ^ 2 + 1 / ‖p.2 - p.1‖ ^ 2)) := by
        ext ⟨z, w⟩
        by_cases hw : w ∈ closedBall (0 : R3) 1 <;> simp [hw]
      rw [heq]
      exact hfn.indicator hset
    have hset1 : MeasurableSet (closedBall (0 : R3) 1 ×ˢ (univ : Set R3)) :=
      measurableSet_closedBall.prod MeasurableSet.univ
    have heq1 :
        dom1 = (closedBall (0 : R3) 1 ×ˢ (univ : Set R3)).indicator
          (fun p =>
            (closedBall (0 : R3) 1).indicator
              (fun w => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - p.1‖ ^ 2)) p.2) := by
      ext ⟨z, w⟩
      by_cases hz : z ∈ closedBall (0 : R3) 1 <;> simp [dom1, hz]
    rw [heq1]
    exact hinner.indicator hset1
  -- Inner `w` integrability and `≤ 384 π` bound for every `z : R3`:
  have hdom1_row : ∀ z : R3,
      Integrable (fun w : R3 => dom1 (z, w)) (volume : Measure R3) ∧
        (∫ w : R3, dom1 (z, w)) ≤
          (closedBall (0 : R3) 1).indicator (fun _ => 384 * Real.pi) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : R3) 1
    · simp only [dom1, hz, indicator_of_mem]
      have hz_norm : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hsub_z2 : closedBall (0 : R3) 1 ⊆ closedBall z 2 := by
        intro w hw
        have hw_norm : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
        simp only [mem_closedBall, dist_eq_norm]
        calc
          ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
          _ ≤ 2 := by linarith
      have hw0 := integrableOn_and_setIntegral_inv_sq_closedBall_R3 0 zero_le_one
      simp only [sub_zero] at hw0
      have hwz2 := integrableOn_and_setIntegral_inv_sq_closedBall_R3 z zero_le_two
      have hwz1 : IntegrableOn (fun w : R3 => 1 / ‖w - z‖ ^ 2) (closedBall (0 : R3) 1) :=
        hwz2.1.mono_set hsub_z2
      have hsum_cb :
          IntegrableOn (fun w : R3 => 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2))
            (closedBall (0 : R3) 1) :=
        (hw0.1.add hwz1).const_mul 32
      refine ⟨(integrable_indicator_iff measurableSet_closedBall).mpr hsum_cb, ?_⟩
      rw [integral_indicator measurableSet_closedBall, integral_const_mul,
        integral_add hw0.1 hwz1, hw0.2]
      have hwz_le : (∫ w in closedBall (0 : R3) 1, 1 / ‖w - z‖ ^ 2) ≤ 4 * Real.pi * 2 := by
        calc
          (∫ w in closedBall (0 : R3) 1, 1 / ‖w - z‖ ^ 2)
              ≤ ∫ w in closedBall z 2, 1 / ‖w - z‖ ^ 2 :=
                setIntegral_mono_set hwz2.1 (Filter.Eventually.of_forall fun _ => by positivity)
                  (Filter.Eventually.of_forall hsub_z2)
          _ = 4 * Real.pi * 2 := hwz2.2
      linarith
    · simp only [dom1, hz, not_false_eq_true, indicator_of_notMem]
      exact ⟨integrable_zero _ _ _, by simp⟩
  have hdom1_nn : ∀ p, 0 ≤ dom1 p := by
    intro ⟨z, w⟩
    dsimp [dom1]
    by_cases hz : z ∈ closedBall (0 : R3) 1
    · by_cases hw : w ∈ closedBall (0 : R3) 1 <;> simp [hz, hw]; positivity
    · simp [hz]
  have hdom1_int : Integrable dom1 ((volume : Measure R3).prod volume) := by
    rw [integrable_prod_iff hdom1_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => (hdom1_row z).1, ?_⟩
    have hcap : Integrable ((closedBall (0 : R3) 1).indicator (fun _ => 384 * Real.pi))
        (volume : Measure R3) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine Integrable.mono' hcap hdom1_meas.aestronglyMeasurable.norm.integral_prod_right'
      (Filter.Eventually.of_forall fun z => ?_)
    have heq : (∫ w : R3, ‖dom1 (z, w)‖) = ∫ w : R3, dom1 (z, w) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      exact Real.norm_of_nonneg (hdom1_nn (z, w))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    exact (hdom1_row z).2
  have hdom1_val : (∫ p, dom1 p ∂((volume : Measure R3).prod volume)) ≤ 512 * Real.pi ^ 2 := by
    rw [integral_prod dom1 hdom1_int]
    have hcap : Integrable ((closedBall (0 : R3) 1).indicator (fun _ => 384 * Real.pi))
        (volume : Measure R3) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    calc
      (∫ z : R3, (∫ w : R3, dom1 (z, w)))
          ≤ ∫ z : R3, (closedBall (0 : R3) 1).indicator (fun _ => 384 * Real.pi) z :=
            integral_mono hdom1_int.integral_prod_left hcap fun z => (hdom1_row z).2
      _ = (volume : Measure R3).real (closedBall (0 : R3) 1) * (384 * Real.pi) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      _ = 512 * Real.pi ^ 2 := by
          rw [volume_real_closedBall_R3 0 zero_le_one]
          ring
  have hpt_U1 : ∀ p : R3 × R3, U1.indicator triSingKernel p ≤ dom1 p := by
    intro ⟨z, w⟩
    by_cases hp : (z, w) ∈ U1
    · rcases hp with ⟨hz_lo, hz_hi, hw_hi⟩
      have hmem_z : z ∈ closedBall (0 : R3) 1 := by simp [mem_closedBall, dist_eq_norm, hz_hi]
      have hmem_w : w ∈ closedBall (0 : R3) 1 := by simp [mem_closedBall, dist_eq_norm, hw_hi]
      have hp' : (z, w) ∈ U1 := ⟨hz_lo, hz_hi, hw_hi⟩
      simp only [hp', indicator_of_mem, dom1, hmem_z, hmem_w]
      unfold triSingKernel
      dsimp only
      have hz2_ge : (1 / 4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
      have h1z : 1 / ‖z‖ ^ 2 ≤ 4 := by
        calc
          1 / ‖z‖ ^ 2 ≤ 1 / (1 / 4 : ℝ) :=
            one_div_le_one_div_of_le (by norm_num) hz2_ge
          _ = 4 := by norm_num
      have hsep := separated_centers_inv_sq_pointwise_le w 0 z
        (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [zero_sub, norm_neg]; exact le_of_lt hz_lo)
      simp only [sub_zero] at hsep
      have hnorm_rev : ‖z - w‖ ^ 2 = ‖w - z‖ ^ 2 := by rw [norm_sub_rev]
      rw [hnorm_rev]
      calc
        1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖w - z‖ ^ 2)
            = (1 / ‖z‖ ^ 2) * (1 / (‖w‖ ^ 2 * ‖w - z‖ ^ 2)) := by ring
        _ ≤ 4 * ((2 / (1 / 2 : ℝ) ^ 2) * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2)) :=
            mul_le_mul h1z hsep (by positivity) (by norm_num)
        _ = 32 * (1 / ‖w‖ ^ 2 + 1 / ‖w - z‖ ^ 2) := by ring
    · simp only [hp, not_false_eq_true, indicator_of_notMem]
      exact hdom1_nn (z, w)
  have hU1_ind_int : Integrable (U1.indicator triSingKernel) (volume : Measure (R3 × R3)) := by
    refine Integrable.mono' hdom1_int (triSingKernel_measurable.indicator hU1_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have hnn : 0 ≤ U1.indicator triSingKernel p :=
      indicator_nonneg (fun q _ => triSingKernel_nonneg q) p
    rw [Real.norm_of_nonneg hnn]
    exact hpt_U1 p
  have hU1_int : IntegrableOn triSingKernel U1 (volume : Measure (R3 × R3)) :=
    (integrable_indicator_iff hU1_meas).mp hU1_ind_int
  have hU1_le : (∫ p in U1, triSingKernel p) ≤ 512 * Real.pi ^ 2 := by
    rw [← integral_indicator hU1_meas]
    exact le_trans (integral_mono hU1_ind_int hdom1_int hpt_U1) hdom1_val
  -- Deduce `U2` from `U1` by `Prod.swap` symmetry:
  have hU2_eq_swap : U2.indicator triSingKernel = (U1.indicator triSingKernel) ∘ Prod.swap := by
    ext ⟨z, w⟩
    have hmem_iff : (z, w) ∈ U2 ↔ (w, z) ∈ U1 := by simp [U1, U2]
    have hsym : triSingKernel (z, w) = triSingKernel (w, z) := by
      unfold triSingKernel
      dsimp only
      rw [norm_sub_rev z w]
      ring
    by_cases h : (z, w) ∈ U2
    · have h' : (w, z) ∈ U1 := hmem_iff.mp h
      simp [h, h', hsym]
    · have h' : (w, z) ∉ U1 := fun hc => h (hmem_iff.mpr hc)
      simp [h, h']
  have hU2_ind_int : Integrable (U2.indicator triSingKernel) (volume : Measure (R3 × R3)) := by
    rw [hU2_eq_swap]
    exact hU1_ind_int.swap
  have hU2_int : IntegrableOn triSingKernel U2 (volume : Measure (R3 × R3)) :=
    (integrable_indicator_iff hU2_meas).mp hU2_ind_int
  have hU2_le : (∫ p in U2, triSingKernel p) ≤ 512 * Real.pi ^ 2 := by
    rw [← integral_indicator hU2_meas, hU2_eq_swap]
    change (∫ p, (U1.indicator triSingKernel) p.swap ∂((volume : Measure R3).prod volume)) ≤ _
    rw [integral_prod_swap, integral_indicator hU1_meas]
    exact hU1_le
  -- `unitShell6D ⊆ U1 ∪ U2`:
  have hsub : unitShell6D ⊆ U1 ∪ U2 := by
    intro ⟨z, w⟩ ⟨hlo, hhi⟩
    have hz1 : ‖z‖ ≤ 1 := le_trans (le_max_left _ _) hhi
    have hw1 : ‖w‖ ≤ 1 := le_trans (le_max_right _ _) hhi
    rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hlo
      exact Or.inl ⟨hlo, hz1, hw1⟩
    · rw [hm] at hlo
      exact Or.inr ⟨hlo, hw1, hz1⟩
  have hunit_int : IntegrableOn triSingKernel unitShell6D (volume : Measure (R3 × R3)) :=
    (hU1_int.union hU2_int).mono_set hsub
  refine ⟨hunit_int, ?_⟩
  have hpt_union : ∀ p : R3 × R3,
      unitShell6D.indicator triSingKernel p ≤
        U1.indicator triSingKernel p + U2.indicator triSingKernel p := by
    intro p
    by_cases hp : p ∈ unitShell6D
    · simp only [hp, indicator_of_mem]
      rcases hsub hp with hp1 | hp2
      · have h2 : 0 ≤ U2.indicator triSingKernel p :=
          indicator_nonneg (fun q _ => triSingKernel_nonneg q) p
        simp only [hp1, indicator_of_mem]
        linarith
      · have h1 : 0 ≤ U1.indicator triSingKernel p :=
          indicator_nonneg (fun q _ => triSingKernel_nonneg q) p
        simp only [hp2, indicator_of_mem]
        linarith
    · simp only [hp, not_false_eq_true, indicator_of_notMem]
      exact add_nonneg
        (indicator_nonneg (fun q _ => triSingKernel_nonneg q) p)
        (indicator_nonneg (fun q _ => triSingKernel_nonneg q) p)
  have hunit_meas : MeasurableSet unitShell6D := shell6D_measurable 1
  rw [← integral_indicator hunit_meas]
  calc
    (∫ p, unitShell6D.indicator triSingKernel p)
        ≤ ∫ p, (U1.indicator triSingKernel p + U2.indicator triSingKernel p) :=
          integral_mono ((integrable_indicator_iff hunit_meas).mpr hunit_int)
            (hU1_ind_int.add hU2_ind_int) hpt_union
    _ = (∫ p in U1, triSingKernel p) + (∫ p in U2, triSingKernel p) := by
        rw [integral_add hU1_ind_int hU2_ind_int, integral_indicator hU1_meas,
          integral_indicator hU2_meas]
    _ ≤ 512 * Real.pi ^ 2 + 512 * Real.pi ^ 2 := add_le_add hU1_le hU2_le
    _ = 1024 * Real.pi ^ 2 := by ring

/-- Exact dilation identity `r • unitShell6D = shell6D r` for `r > 0`. -/
theorem smul_unitShell6D {r : ℝ} (hr : 0 < r) :
    r • unitShell6D = shell6D r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ hr0]
  unfold unitShell6D shell6D
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_of_nonneg (le_of_lt hrinv_pos), ← mul_max_of_nonneg _ _ (le_of_lt hrinv_pos)]
  constructor
  · rintro ⟨h1, h2⟩
    have hm1 := mul_lt_mul_of_pos_left h1 hr
    have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hr)
    rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul] at hm1 hm2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hm1 := mul_lt_mul_of_pos_left h1 hrinv_pos
    have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hrinv_pos)
    have hleft : r⁻¹ * (r / 2) = 1 / 2 := by field_simp [hr0]
    rw [hleft] at hm1
    rw [inv_mul_cancel₀ hr0] at hm2
    exact ⟨hm1, hm2⟩

/-- **Exact 6D Shell Scale Invariance of `1 / (‖z‖^2 ‖w‖^2 ‖z - w‖^2)`**:
for EVERY `r > 0`, `triSingKernel` is `IntegrableOn` `shell6D r` and its 6D integral equals the
unit-shell integral (`≤ 1024 π^2`), because `r^6` Jacobian and `r^{-6}` kernel cancel identically! -/
theorem integrableOn_and_setIntegral_triSingKernel_shell6D {r : ℝ} (hr : 0 < r) :
    IntegrableOn triSingKernel (shell6D r) (volume : Measure (R3 × R3)) ∧
      (∫ p in shell6D r, triSingKernel p) = ∫ p in unitShell6D, triSingKernel p := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hunit := integrableOn_and_setIntegral_triSingKernel_unitShell6D
  have hscale_pt : ∀ p : R3 × R3, triSingKernel (r • p) = (r ^ 6)⁻¹ * triSingKernel p := by
    intro ⟨z, w⟩
    unfold triSingKernel
    simp only [Prod.smul_fst, Prod.smul_snd]
    have hsub_smul : r • z - r • w = r • (z - w) := (smul_sub r z w).symm
    rw [hsub_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hr)]
    ring
  have hind_comp :
      (fun p : R3 × R3 => (shell6D r).indicator triSingKernel (r • p)) =
        fun p : R3 × R3 => (r ^ 6)⁻¹ * unitShell6D.indicator triSingKernel p := by
    ext p
    have hmem : r • p ∈ shell6D r ↔ p ∈ unitShell6D := by
      rw [← smul_unitShell6D hr, smul_mem_smul_set_iff₀ hr0]
    by_cases hp : p ∈ unitShell6D
    · have hrp : r • p ∈ shell6D r := hmem.mpr hp
      simp [hp, hrp, hscale_pt p]
    · have hrp : r • p ∉ shell6D r := fun hc => hp (hmem.mp hc)
      simp [hp, hrp]
  have hint_shell : IntegrableOn triSingKernel (shell6D r) (volume : Measure (R3 × R3)) := by
    rw [← integrable_indicator_iff (shell6D_measurable r),
      ← integrable_comp_smul_iff (volume : Measure (R3 × R3)) _ hr0, hind_comp]
    exact (((integrable_indicator_iff (shell6D_measurable 1)).mpr hunit.1).const_mul _)
  refine ⟨hint_shell, ?_⟩
  have hhaar := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (R3 × R3)))
    triSingKernel unitShell6D hr
  rw [finrank_R3_prod, smul_unitShell6D hr, smul_eq_mul] at hhaar
  have hlhs :
      (∫ x in unitShell6D, triSingKernel (r • x)) =
        (r ^ 6)⁻¹ * ∫ x in unitShell6D, triSingKernel x := by
    have hc : (fun x : R3 × R3 => triSingKernel (r • x)) = fun x => (r ^ 6)⁻¹ * triSingKernel x := by
      ext x; exact hscale_pt x
    rw [hc, integral_const_mul]
  rw [hlhs] at hhaar
  have hr6_ne : (r ^ 6)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 6 hr0)
  exact (mul_right_inj' hr6_ne).mp hhaar.symm

/-- Normal-coordinate 6D triangle error kernel
`m^2 (1 + m) e^{-m/2} / (‖z‖^2 ‖w‖^2 ‖z - w‖^2)` (`m = max ‖z‖ ‖w‖`, the paper). -/
def normalErrorKernel (p : R3 × R3) : ℝ :=
  ((max ‖p.1‖ ‖p.2‖) ^ 2 * (1 + max ‖p.1‖ ‖p.2‖) * Real.exp (-(max ‖p.1‖ ‖p.2‖) / 2)) *
    triSingKernel p

theorem normalErrorKernel_nonneg (p : R3 × R3) : 0 ≤ normalErrorKernel p := by
  unfold normalErrorKernel
  have hm_nn : 0 ≤ max ‖p.1‖ ‖p.2‖ := le_trans (norm_nonneg _) (le_max_left _ _)
  exact mul_nonneg (by positivity) (triSingKernel_nonneg p)

/-- **Global 6D Integrability of `m^2 (1 + m) e^{-m/2} / (‖z‖^2 ‖w‖^2 ‖z - w‖^2)` on `ℝ³ × ℝ³`
(the paper)**:
summing rescaled dyadic shells `S_{2^{-n}}` (`n ∈ ℕ`, covering `0 < m ≤ 1`) and `S_{2^{n+1}}`
(`n ∈ ℕ`, covering `m > 1`) proves global `L^1(ℝ³ × ℝ³)` integrability with explicit bound! -/
theorem integrable_and_integral_normalErrorKernel_R3_prod :
    Integrable normalErrorKernel (volume : Measure (R3 × R3)) ∧
      (∫ p : R3 × R3, normalErrorKernel p) ≤ 1024 * Real.pi ^ 2 * (8 / 3 + 12288) := by
  have hunit := integrableOn_and_setIntegral_triSingKernel_unitShell6D
  -- Bound on ANY shell `shell6D r` (`r > 0`):
  have hshell_bound : ∀ r : ℝ, 0 < r →
      IntegrableOn normalErrorKernel (shell6D r) (volume : Measure (R3 × R3)) ∧
        (∫ p in shell6D r, normalErrorKernel p) ≤
          (1024 * Real.pi ^ 2) * (r ^ 2 * (1 + r) * Real.exp (-r / 4)) := by
    intro r hr
    have hs := integrableOn_and_setIntegral_triSingKernel_shell6D hr
    have hm_meas : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
      (continuous_norm.comp continuous_fst).measurable.max
        (continuous_norm.comp continuous_snd).measurable
    have hfk_meas : Measurable normalErrorKernel := by
      unfold normalErrorKernel
      exact (((hm_meas.pow_const 2).mul (measurable_const.add hm_meas)).mul
        ((hm_meas.neg.div_const 2).exp)).mul triSingKernel_measurable
    have hpt : ∀ p ∈ shell6D r,
        normalErrorKernel p ≤ (r ^ 2 * (1 + r) * Real.exp (-r / 4)) * triSingKernel p := by
      intro p ⟨hlo, hhi⟩
      unfold normalErrorKernel
      refine mul_le_mul_of_nonneg_right ?_ (triSingKernel_nonneg p)
      set m := max ‖p.1‖ ‖p.2‖
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
      have hm2 : m ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hm_nn hhi 2
      have h1m : 1 + m ≤ 1 + r := by linarith
      have hexp : Real.exp (-m / 2) ≤ Real.exp (-r / 4) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (mul_le_mul hm2 h1m (by positivity) (sq_nonneg r)) hexp
        (le_of_lt (Real.exp_pos _)) (by positivity)
    have hint : IntegrableOn normalErrorKernel (shell6D r) := by
      refine Integrable.mono' (hs.1.const_mul (r ^ 2 * (1 + r) * Real.exp (-r / 4)))
        hfk_meas.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (shell6D_measurable r)] with p hp
      rw [Real.norm_of_nonneg (normalErrorKernel_nonneg p)]
      exact hpt p hp
    refine ⟨hint, ?_⟩
    calc
      (∫ p in shell6D r, normalErrorKernel p)
          ≤ ∫ p in shell6D r, (r ^ 2 * (1 + r) * Real.exp (-r / 4)) * triSingKernel p :=
            setIntegral_mono_on hint (hs.1.const_mul _) (shell6D_measurable r) hpt
      _ = (r ^ 2 * (1 + r) * Real.exp (-r / 4)) * ∫ p in shell6D r, triSingKernel p :=
          integral_const_mul _ _
      _ ≤ (r ^ 2 * (1 + r) * Real.exp (-r / 4)) * (1024 * Real.pi ^ 2) := by
          rw [hs.2]
          exact mul_le_mul_of_nonneg_left hunit.2 (by positivity)
      _ = (1024 * Real.pi ^ 2) * (r ^ 2 * (1 + r) * Real.exp (-r / 4)) := by ring
  -- 1. Small dyadic shells `s_small n = shell6D ((2⁻¹)^n)` covering `{0 < m ≤ 1}`:
  let sSmall : ℕ → Set (R3 × R3) := fun n => shell6D ((2 : ℝ)⁻¹ ^ n)
  have hsmall_disj : Pairwise (fun i j => Disjoint (sSmall i) (sSmall j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    dsimp [sSmall, shell6D] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
      have hhalf : (2 : ℝ)⁻¹ ^ (i + 1) = (2 : ℝ)⁻¹ ^ i / 2 := by ring
      linarith
    · have hpow : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
      have hhalf : (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ j / 2 := by ring
      linarith
  have hsmall_term_le : ∀ n : ℕ,
      (∫ p in sSmall n, ‖normalErrorKernel p‖) ≤ (1024 * Real.pi ^ 2 * 2) * ((1 / 4 : ℝ) ^ n) := by
    intro n
    have hr_pos : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
    have hsb := hshell_bound ((2 : ℝ)⁻¹ ^ n) hr_pos
    have hnorm_eq :
        (∫ p in sSmall n, ‖normalErrorKernel p‖) = ∫ p in sSmall n, normalErrorKernel p :=
      setIntegral_congr_fun (shell6D_measurable _) fun p _ =>
        Real.norm_of_nonneg (normalErrorKernel_nonneg p)
    rw [hnorm_eq]
    have hr_le1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hexp_le1 : Real.exp (-((2 : ℝ)⁻¹ ^ n) / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hfac :
        ((2 : ℝ)⁻¹ ^ n) ^ 2 * (1 + (2 : ℝ)⁻¹ ^ n) * Real.exp (-((2 : ℝ)⁻¹ ^ n) / 4) ≤
          2 * (1 / 4 : ℝ) ^ n := by
      have hsq : ((2 : ℝ)⁻¹ ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        calc
          ((2 : ℝ)⁻¹ ^ n) ^ 2 = ((2 : ℝ)⁻¹ ^ 2) ^ n := (pow_right_comm _ n 2)
          _ = (1 / 4 : ℝ) ^ n := by norm_num
      calc
        ((2 : ℝ)⁻¹ ^ n) ^ 2 * (1 + (2 : ℝ)⁻¹ ^ n) * Real.exp (-((2 : ℝ)⁻¹ ^ n) / 4)
            ≤ ((1 / 4 : ℝ) ^ n * 2) * 1 := by
              rw [hsq]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                hexp_le1 (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = 2 * (1 / 4 : ℝ) ^ n := by ring
    exact le_trans hsb.2 (by nlinarith)
  have hsmall_sum : Summable (fun n : ℕ => ∫ p in sSmall n, ‖normalErrorKernel p‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hsmall_term_le ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hsmall_int : IntegrableOn normalErrorKernel (⋃ n : ℕ, sSmall n) :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hshell_bound ((2 : ℝ)⁻¹ ^ n) (by positivity)).1) hsmall_sum
  have hsmall_val :
      (∫ p in ⋃ n : ℕ, sSmall n, normalErrorKernel p) ≤ 1024 * Real.pi ^ 2 * (8 / 3) := by
    rw [integral_iUnion (fun n => shell6D_measurable _) hsmall_disj hsmall_int]
    have hgeom : Summable (fun n : ℕ => (1024 * Real.pi ^ 2 * 2) * ((1 / 4 : ℝ) ^ n)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hstep : ∀ n : ℕ,
        (∫ p in sSmall n, normalErrorKernel p) ≤ (1024 * Real.pi ^ 2 * 2) * ((1 / 4 : ℝ) ^ n) := by
      intro n
      have hnorm_eq :
          (∫ p in sSmall n, ‖normalErrorKernel p‖) = ∫ p in sSmall n, normalErrorKernel p :=
        setIntegral_congr_fun (shell6D_measurable _) fun p _ =>
          Real.norm_of_nonneg (normalErrorKernel_nonneg p)
      rw [← hnorm_eq]
      exact hsmall_term_le n
    have hsum_raw : Summable (fun n : ℕ => ∫ p in sSmall n, normalErrorKernel p) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun p => normalErrorKernel_nonneg p)
        hstep hgeom
    calc
      (∑' n : ℕ, ∫ p in sSmall n, normalErrorKernel p)
          ≤ ∑' n : ℕ, (1024 * Real.pi ^ 2 * 2) * ((1 / 4 : ℝ) ^ n) :=
            Summable.tsum_le_tsum hstep hsum_raw hgeom
      _ = (1024 * Real.pi ^ 2 * 2) * ((1 - (1 / 4 : ℝ))⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1024 * Real.pi ^ 2 * (8 / 3) := by ring
  -- 2. Large dyadic shells `sLarge n = shell6D (2^{n + 1})` covering `{m > 1}`:
  -- Using `exp u ≥ u^4 / 24` for `u ≥ 0`!
  have hexp_ge_quartic : ∀ u : ℝ, 0 ≤ u → u ^ 4 / 24 ≤ Real.exp u := by
    have hf1 : ∀ b ≥ 0, 0 ≤ Real.exp b - (1 + b) := fun b _ => by
      linarith [Real.add_one_le_exp b]
    have hf2 : ∀ b ≥ 0, 0 ≤ Real.exp b - (1 + b + b ^ 2 / 2) := by
      intro b hb
      refine nonneg_of_hasDerivAt_nonneg_Icc
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2))
        (fun t => Real.exp t - (1 + t)) hb (by simp) (fun x _ => ?_) (fun x hx => hf1 x hx.1)
      have hp : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x :=
        hasDerivAt_of_eq
          (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2))
          (fun _ => rfl) (by norm_num)
      exact hasDerivAt_of_eq ((Real.hasDerivAt_exp x).sub hp) (fun _ => rfl) rfl
    have hf3 : ∀ b ≥ 0, 0 ≤ Real.exp b - (1 + b + b ^ 2 / 2 + b ^ 3 / 6) := by
      intro b hb
      refine nonneg_of_hasDerivAt_nonneg_Icc
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2)) hb (by simp)
        (fun x _ => ?_) (fun x hx => hf2 x hx.1)
      have hp : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 / 6) (1 + x + x ^ 2 / 2) x :=
        hasDerivAt_of_eq
          ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6))
          (fun _ => rfl) (by norm_num; ring)
      exact hasDerivAt_of_eq ((Real.hasDerivAt_exp x).sub hp) (fun _ => rfl) rfl
    intro u hu
    have hf4 : 0 ≤ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) := by
      refine nonneg_of_hasDerivAt_nonneg_Icc
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
        (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) hu (by simp)
        (fun x _ => ?_) (fun x hx => hf3 x hx.1)
      have hp : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6) x :=
        hasDerivAt_of_eq
          (((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 4 x).div_const 24))
          (fun _ => rfl) (by norm_num; ring)
      exact hasDerivAt_of_eq ((Real.hasDerivAt_exp x).sub hp) (fun _ => rfl) rfl
    have hpos_low : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
    linarith
  let sLarge : ℕ → Set (R3 × R3) := fun n => shell6D ((2 : ℝ) ^ (n + 1))
  have hlarge_disj : Pairwise (fun i j => Disjoint (sLarge i) (sLarge j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    dsimp [sLarge, shell6D] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1 + 1) ≤ (2 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ one_le_two (Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1)
      have hhalf : (2 : ℝ) ^ (j + 1) / 2 = (2 : ℝ) ^ j := by rw [pow_succ]; ring
      have hpow' : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
      linarith
    · have hhalf : (2 : ℝ) ^ (i + 1) / 2 = (2 : ℝ) ^ i := by rw [pow_succ]; ring
      have hpow' : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
      linarith
  have hlarge_term_le : ∀ n : ℕ,
      (∫ p in sLarge n, ‖normalErrorKernel p‖) ≤
        (1024 * Real.pi ^ 2 * 6144) * ((1 / 2 : ℝ) ^ n) := by
    intro n
    set r := (2 : ℝ) ^ (n + 1)
    have hr_ge2 : 2 ≤ r := by
      dsimp [r]
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le n))
    have hr_pos : 0 < r := by linarith
    have hsb := hshell_bound r hr_pos
    have hnorm_eq :
        (∫ p in sLarge n, ‖normalErrorKernel p‖) = ∫ p in sLarge n, normalErrorKernel p :=
      setIntegral_congr_fun (shell6D_measurable _) fun p _ =>
        Real.norm_of_nonneg (normalErrorKernel_nonneg p)
    rw [hnorm_eq]
    have hexp_inv : Real.exp (-r / 4) ≤ 6144 / r ^ 4 := by
      have hq := hexp_ge_quartic (r / 4) (by positivity)
      have h1 : r ^ 4 / 6144 ≤ Real.exp (r / 4) := by linarith
      have hinv : Real.exp (-r / 4) = (Real.exp (r / 4))⁻¹ := by
        rw [show -r / 4 = -(r / 4) by ring, Real.exp_neg]
      rw [hinv]
      have hpos : 0 < r ^ 4 / 6144 := by positivity
      calc
        (Real.exp (r / 4))⁻¹ ≤ (r ^ 4 / 6144)⁻¹ := inv_anti₀ hpos h1
        _ = 6144 / r ^ 4 := by field_simp [ne_of_gt hr_pos]
    have hfac : r ^ 2 * (1 + r) * Real.exp (-r / 4) ≤ 6144 * ((1 / 2 : ℝ) ^ n) := by
      have h1r : 1 + r ≤ 2 * r := by linarith
      calc
        r ^ 2 * (1 + r) * Real.exp (-r / 4)
            ≤ (r ^ 2 * (2 * r)) * (6144 / r ^ 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1r (sq_nonneg r)) hexp_inv
                (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = 12288 / r := by field_simp [ne_of_gt hr_pos]; ring
        _ = 6144 * ((1 / 2 : ℝ) ^ n) := by
            dsimp [r]
            rw [pow_succ, one_div, inv_pow]
            field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
            ring
    exact le_trans hsb.2 (by nlinarith)
  have hlarge_sum : Summable (fun n : ℕ => ∫ p in sLarge n, ‖normalErrorKernel p‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hlarge_term_le ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hlarge_int : IntegrableOn normalErrorKernel (⋃ n : ℕ, sLarge n) :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hshell_bound ((2 : ℝ) ^ (n + 1)) (by positivity)).1) hlarge_sum
  have hlarge_val :
      (∫ p in ⋃ n : ℕ, sLarge n, normalErrorKernel p) ≤ 1024 * Real.pi ^ 2 * 12288 := by
    rw [integral_iUnion (fun n => shell6D_measurable _) hlarge_disj hlarge_int]
    have hgeom : Summable (fun n : ℕ => (1024 * Real.pi ^ 2 * 6144) * ((1 / 2 : ℝ) ^ n)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hstep : ∀ n : ℕ,
        (∫ p in sLarge n, normalErrorKernel p) ≤
          (1024 * Real.pi ^ 2 * 6144) * ((1 / 2 : ℝ) ^ n) := by
      intro n
      have hnorm_eq :
          (∫ p in sLarge n, ‖normalErrorKernel p‖) = ∫ p in sLarge n, normalErrorKernel p :=
        setIntegral_congr_fun (shell6D_measurable _) fun p _ =>
          Real.norm_of_nonneg (normalErrorKernel_nonneg p)
      rw [← hnorm_eq]
      exact hlarge_term_le n
    have hsum_raw : Summable (fun n : ℕ => ∫ p in sLarge n, normalErrorKernel p) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun p => normalErrorKernel_nonneg p)
        hstep hgeom
    calc
      (∑' n : ℕ, ∫ p in sLarge n, normalErrorKernel p)
          ≤ ∑' n : ℕ, (1024 * Real.pi ^ 2 * 6144) * ((1 / 2 : ℝ) ^ n) :=
            Summable.tsum_le_tsum hstep hsum_raw hgeom
      _ = (1024 * Real.pi ^ 2 * 6144) * ((1 - (1 / 2 : ℝ))⁻¹) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1024 * Real.pi ^ 2 * 12288 := by ring
  -- 3. Exhaust `(R3 × R3) \ {(0, 0)}` by `(⋃ n, sSmall n) ∪ (⋃ n, sLarge n)`:
  have hdisj_SL : Disjoint (⋃ n : ℕ, sSmall n) (⋃ n : ℕ, sLarge n) := by
    rw [Set.disjoint_left]
    intro p hps hpl
    rw [mem_iUnion] at hps hpl
    rcases hps with ⟨i, hi⟩
    rcases hpl with ⟨j, hj⟩
    dsimp [sSmall, sLarge, shell6D] at hi hj
    have hle1 : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hge1 : 1 ≤ (2 : ℝ) ^ (j + 1) / 2 := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      linarith
    linarith
  have hcover : ((⋃ n : ℕ, sSmall n) ∪ (⋃ n : ℕ, sLarge n)) = ({(0, 0)}ᶜ : Set (R3 × R3)) := by
    ext p
    simp only [mem_union, mem_iUnion, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro (⟨n, hlo, _⟩ | ⟨n, hlo, _⟩) h0
      · subst h0
        simp only [norm_zero, max_self] at hlo
        have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n / 2 := by positivity
        linarith
      · subst h0
        simp only [norm_zero, max_self] at hlo
        have : (0 : ℝ) < (2 : ℝ) ^ (n + 1) / 2 := by positivity
        linarith
    · intro hp_ne
      set m := max ‖p.1‖ ‖p.2‖
      have hm_pos : 0 < m := by
        by_contra hnp
        push Not at hnp
        have hz0 : p.1 = 0 := norm_le_zero_iff.mp (le_trans (le_max_left _ _) hnp)
        have hw0 : p.2 = 0 := norm_le_zero_iff.mp (le_trans (le_max_right _ _) hnp)
        exact hp_ne (Prod.ext hz0 hw0)
      by_cases hm1 : m ≤ 1
      · left
        -- Smallest `n : ℕ` with `(2⁻¹)^(n + 1) < m`, using `Nat.find`!
        have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < m := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hm_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
          exact ⟨k, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hk⟩
        classical
        let n := Nat.find hex
        have hn_lt : (2 : ℝ)⁻¹ ^ (n + 1) < m := Nat.find_spec hex
        have hn_le : m ≤ (2 : ℝ)⁻¹ ^ n := by
          rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
          · simpa [hn0] using hm1
          · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn_pos)
            have hkn : k < n := by omega
            have hnot := Nat.find_min hex hkn
            push Not at hnot
            rwa [hk_eq]
        refine ⟨n, ?_, hn_le⟩
        have : (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n / 2 := by ring
        linarith
      · right
        push Not at hm1
        have hex : ∃ n : ℕ, m ≤ (2 : ℝ) ^ (n + 1) := by
          obtain ⟨k, hk⟩ := exists_lt_nsmul zero_lt_one m
          refine ⟨k, ?_⟩
          have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            have hnat : k ≤ 2 ^ (k + 1) := le_of_lt (lt_trans (Nat.lt_succ_self k) (Nat.lt_two_pow_self))
            exact_mod_cast hnat
          simp only [nsmul_eq_mul, mul_one] at hk
          linarith
        classical
        let n := Nat.find hex
        have hn_le : m ≤ (2 : ℝ) ^ (n + 1) := Nat.find_spec hex
        have hn_gt : (2 : ℝ) ^ (n + 1) / 2 < m := by
          rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
          · simpa [hn0] using hm1
          · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn_pos)
            have hkn : k < n := by omega
            have hnot := Nat.find_min hex hkn
            push Not at hnot
            rw [Nat.succ_eq_add_one] at hk_eq
            rw [hk_eq]
            have : (2 : ℝ) ^ (k + 1 + 1) / 2 = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
            linarith
        exact ⟨n, hn_gt, hn_le⟩
  have hcompl_ae : ({(0, 0)}ᶜ : Set (R3 × R3)) =ᵐ[volume] (univ : Set (R3 × R3)) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.mpr (subset_univ _), measure_empty]
    · have hdiff : (univ : Set (R3 × R3)) \ ({(0, 0)}ᶜ) = ({0} : Set R3) ×ˢ ({0} : Set R3) := by
        ext ⟨z, w⟩
        simp [Prod.ext_iff]
      rw [hdiff]
      change ((volume : Measure R3).prod volume) (({0} : Set R3) ×ˢ ({0} : Set R3)) = 0
      rw [Measure.prod_prod, measure_singleton (0 : R3), zero_mul]
  have hunion_int : IntegrableOn normalErrorKernel ({(0, 0)}ᶜ : Set (R3 × R3)) := by
    rw [← hcover]
    exact hsmall_int.union hlarge_int
  have hglob_int : Integrable normalErrorKernel (volume : Measure (R3 × R3)) := by
    rw [← integrableOn_univ]
    exact (integrableOn_congr_set_ae hcompl_ae).mp hunion_int
  refine ⟨hglob_int, ?_⟩
  rw [← setIntegral_univ, ← setIntegral_congr_set hcompl_ae, ← hcover,
    setIntegral_union hdisj_SL (MeasurableSet.iUnion fun _ => shell6D_measurable _)
      hsmall_int hlarge_int]
  linarith [hsmall_val, hlarge_val]

private theorem measurable_mul' {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) :=
  hf.mul hg

private theorem measurable_sub' {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x - g x) :=
  hf.sub hg

private theorem measurable_yukawaG_sq_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => (Ordered.Curvature.yukawaG (f x)) ^ 2) := by
  have hG : Measurable Ordered.Curvature.yukawaG :=
    (measurable_id.neg.exp).div (measurable_const.mul measurable_id)
  exact (hG.comp hf).pow_const 2

private theorem measure_singularHyperplanes_zero_R3_prod :
    (volume : Measure (R3 × R3))
      ((({0} : Set R3) ×ˢ (univ : Set R3)) ∪
        ((univ : Set R3) ×ˢ ({0} : Set R3)) ∪
        {p : R3 × R3 | p.1 - p.2 = 0}) = 0 := by
  let Z1 : Set (R3 × R3) := ({0} : Set R3) ×ˢ (univ : Set R3)
  let Z2 : Set (R3 × R3) := (univ : Set R3) ×ˢ ({0} : Set R3)
  let Z3 : Set (R3 × R3) := {p | p.1 - p.2 = 0}
  have hZ1_null : (volume : Measure (R3 × R3)) Z1 = 0 := by
    change ((volume : Measure R3).prod volume) Z1 = 0
    rw [Measure.prod_prod, measure_singleton 0, zero_mul]
  have hZ2_null : (volume : Measure (R3 × R3)) Z2 = 0 := by
    change ((volume : Measure R3).prod volume) Z2 = 0
    rw [Measure.prod_prod, measure_singleton 0, mul_zero]
  have hZ3_null : (volume : Measure (R3 × R3)) Z3 = 0 := by
    change ((volume : Measure R3).prod volume) Z3 = 0
    have hZ3_meas : MeasurableSet Z3 :=
      (measurableSet_singleton (0 : R3)).preimage (continuous_fst.sub continuous_snd).measurable
    rw [Measure.prod_apply hZ3_meas]
    have hslice : ∀ z : R3, (volume : Measure R3) (Prod.mk z ⁻¹' Z3) = 0 := by
      intro z
      have hset : Prod.mk z ⁻¹' Z3 = {z} := by
        ext w
        simp [Z3, sub_eq_zero, eq_comm]
      rw [hset]
      exact measure_singleton z
    simp [hslice]
  refine le_antisymm ?_ zero_le
  calc
    (volume : Measure (R3 × R3)) (Z1 ∪ Z2 ∪ Z3)
        ≤ (volume : Measure (R3 × R3)) (Z1 ∪ Z2) + (volume : Measure (R3 × R3)) Z3 :=
          measure_union_le _ _
    _ ≤ (volume : Measure (R3 × R3)) Z1 + (volume : Measure (R3 × R3)) Z2 +
          (volume : Measure (R3 × R3)) Z3 :=
        add_le_add (measure_union_le _ _) le_rfl
    _ = 0 := by simp [hZ1_null, hZ2_null, hZ3_null]

/-- Euclidean 6D squared-edge triangle integrand `G(‖z‖)^2 G(‖w‖)^2 G(‖z - w‖)^2` on `ℝ³ × ℝ³`. -/
def euclideanTriangleIntegrand (p : R3 × R3) : ℝ :=
  (Ordered.Curvature.yukawaG ‖p.1‖) ^ 2 *
    (Ordered.Curvature.yukawaG ‖p.2‖) ^ 2 *
    (Ordered.Curvature.yukawaG ‖p.1 - p.2‖) ^ 2

theorem euclideanTriangleIntegrand_nonneg (p : R3 × R3) :
    0 ≤ euclideanTriangleIntegrand p := by
  unfold euclideanTriangleIntegrand
  positivity

theorem euclideanTriangleIntegrand_measurable : Measurable euclideanTriangleIntegrand := by
  have hn1_m : Measurable (fun p : R3 × R3 => ‖p.1‖) :=
    continuous_norm.measurable.comp measurable_fst
  have hn2_m : Measurable (fun p : R3 × R3 => ‖p.2‖) :=
    continuous_norm.measurable.comp measurable_snd
  have hn12_m : Measurable (fun p : R3 × R3 => ‖p.1 - p.2‖) := by
    have hsub : Measurable (fun p : R3 × R3 => p.1 - p.2) := measurable_fst.sub measurable_snd
    exact continuous_norm.measurable.comp hsub
  exact measurable_mul'
    (measurable_mul' (measurable_yukawaG_sq_comp hn1_m) (measurable_yukawaG_sq_comp hn2_m))
    (measurable_yukawaG_sq_comp hn12_m)

private theorem normalJacobianFactor_measurable (R : ℝ) :
    Measurable (fun z : R3 => sinc (normalSphereRadius z / R)) := by
  have hsinc_m : Measurable sinc := by
    unfold sinc
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Real.continuous_sin.measurable.div measurable_id)
  have hrad_m : Measurable normalSphereRadius := by
    unfold normalSphereRadius
    exact (((measurable_coord_R3 1).pow_const 2).add
      ((measurable_coord_R3 2).pow_const 2)).sqrt
  exact hsinc_m.comp (hrad_m.div_const R)

private theorem normalProductJacobian_measurable (R : ℝ) :
    Measurable (fun p : R3 × R3 => normalProductJacobian R p.1 p.2) :=
  measurable_mul'
    ((normalJacobianFactor_measurable R).comp measurable_fst)
    ((normalJacobianFactor_measurable R).comp measurable_snd)

private theorem normalCylinderEdges_measurable (R : ℝ) :
    Measurable (fun p : R3 × R3 =>
      (Ordered.Curvature.yukawaG (cylNormalDist R p.1 0)) ^ 2 *
        (Ordered.Curvature.yukawaG (cylNormalDist R p.2 0)) ^ 2 *
        (Ordered.Curvature.yukawaG (cylNormalDist R p.1 p.2)) ^ 2) :=
  measurable_mul'
    (measurable_mul'
      (measurable_yukawaG_sq_comp (cylNormalDist_fst_zero_measurable R))
      (measurable_yukawaG_sq_comp (cylNormalDist_snd_zero_measurable R)))
    (measurable_yukawaG_sq_comp (cylNormalDist_measurable R))

private theorem normalTriangleDiff_measurable (R : ℝ) :
    Measurable (fun p : R3 × R3 =>
      normalProductJacobian R p.1 p.2 *
        ((Ordered.Curvature.yukawaG (cylNormalDist R p.1 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.2 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.1 p.2)) ^ 2) -
      ((Ordered.Curvature.yukawaG ‖p.1‖) ^ 2 *
        (Ordered.Curvature.yukawaG ‖p.2‖) ^ 2 *
        (Ordered.Curvature.yukawaG ‖p.1 - p.2‖) ^ 2)) :=
  measurable_sub'
    (measurable_mul' (normalProductJacobian_measurable R) (normalCylinderEdges_measurable R))
    euclideanTriangleIntegrand_measurable

private theorem normal_error_reassoc (A R B C : ℝ) :
    ((A / R ^ 2) * B) / C = (A * R⁻¹ ^ 2) * (B * (1 / C)) := by
  rw [div_eq_mul_inv A, inv_pow]
  ring

/-- **Uniform-in-Cutoff 6D Normal-Region Triangle Integral Comparison (the paper)**:
for ANY `R > 0`, `0 < c_0 ≤ 1 / 2`, and ANY measurable cutoff set `Ω ⊆ ℝ³ × ℝ³` (independent of `η`),
integrating `normal_coords_cylinder_triangle_pointwise_bound_R3` over `Ω ∩ {max ‖z‖ ‖w‖ ≤ c_0 R}`
yields an explicit `O(R^{-2})` error! -/
theorem normal_region_triangle_integral_comparison_R3
    {R c0 : ℝ} (hR : 0 < R) (_hc0_pos : 0 < c0) (hc0_le : c0 ≤ 1 / 2)
    (Ω : Set (R3 × R3)) (hΩ_meas : MeasurableSet Ω) :
    let E : Set (R3 × R3) := Ω ∩ {p | max ‖p.1‖ ‖p.2‖ ≤ c0 * R}
    let diff : R3 × R3 → ℝ := fun p =>
      normalProductJacobian R p.1 p.2 *
        ((Ordered.Curvature.yukawaG (cylNormalDist R p.1 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.2 0)) ^ 2 *
          (Ordered.Curvature.yukawaG (cylNormalDist R p.1 p.2)) ^ 2) -
      ((Ordered.Curvature.yukawaG ‖p.1‖) ^ 2 *
        (Ordered.Curvature.yukawaG ‖p.2‖) ^ 2 *
        (Ordered.Curvature.yukawaG ‖p.1 - p.2‖) ^ 2)
    IntegrableOn diff E (volume : Measure (R3 × R3)) ∧
      |∫ p in E, diff p| ≤
        ((2326 / (16 * Real.pi ^ 2) ^ 3) * (1024 * Real.pi ^ 2 * (8 / 3 + 12288))) * R⁻¹ ^ 2 := by
  intro E diff
  have hm_meas : Measurable (fun p : R3 × R3 => max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).measurable.max
      (continuous_norm.comp continuous_snd).measurable
  have hE_meas : MeasurableSet E :=
    hΩ_meas.inter (measurableSet_le hm_meas measurable_const)
  have hglob := integrable_and_integral_normalErrorKernel_R3_prod
  let κ : ℝ := (2326 / (16 * Real.pi ^ 2) ^ 3) * R⁻¹ ^ 2
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  have hdom_E : IntegrableOn (fun p => κ * normalErrorKernel p) E :=
    (hglob.1.const_mul κ).integrableOn
  have hae_pt : ∀ᵐ p ∂(volume : Measure (R3 × R3)).restrict E,
      |diff p| ≤ κ * normalErrorKernel p := by
    have hZ_rest :
        ((volume : Measure (R3 × R3)).restrict E)
          ((({0} : Set R3) ×ˢ (univ : Set R3)) ∪
            ((univ : Set R3) ×ˢ ({0} : Set R3)) ∪
            {p : R3 × R3 | p.1 - p.2 = 0}) = 0 :=
      le_antisymm
        ((Measure.restrict_apply_le E _).trans
          (le_of_eq measure_singularHyperplanes_zero_R3_prod))
        zero_le
    filter_upwards [ae_restrict_mem hE_meas, compl_mem_ae_iff.mpr hZ_rest] with p hp hp_nz
    simp only [mem_compl_iff, mem_union, mem_prod, mem_singleton_iff, mem_univ,
      and_true, true_and, mem_ofPred_eq, not_or] at hp_nz
    rcases hp_nz with ⟨⟨hp1, hp2⟩, hp3⟩
    have hm_le : max ‖p.1‖ ‖p.2‖ ≤ R / 2 := by
      calc
        max ‖p.1‖ ‖p.2‖ ≤ c0 * R := hp.2
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hc0_le (le_of_lt hR)
        _ = R / 2 := by ring
    exact le_trans
      (normal_coords_cylinder_triangle_pointwise_bound_R3 hR
        (norm_pos_iff.mpr hp1) (norm_pos_iff.mpr hp2) (norm_pos_iff.mpr hp3) hm_le)
      (le_of_eq (normal_error_reassoc _ _ _ _))
  have hint : IntegrableOn diff E := by
    refine Integrable.mono' hdom_E (normalTriangleDiff_measurable R).aestronglyMeasurable.restrict ?_
    filter_upwards [hae_pt] with p hp
    rwa [Real.norm_eq_abs]
  refine ⟨hint, ?_⟩
  calc
    |∫ p in E, diff p|
        ≤ ∫ p in E, |diff p| := abs_integral_le_integral_abs
    _ ≤ ∫ p in E, κ * normalErrorKernel p :=
        integral_mono_ae hint.abs hdom_E hae_pt
    _ ≤ ∫ p : R3 × R3, κ * normalErrorKernel p := by
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set (hglob.1.const_mul κ).integrableOn
          (Filter.Eventually.of_forall fun p => mul_nonneg hκ_nn (normalErrorKernel_nonneg p))
          (Filter.Eventually.of_forall fun _ _ => mem_univ _)
    _ = κ * ∫ p : R3 × R3, normalErrorKernel p := integral_const_mul _ _
    _ ≤ κ * (1024 * Real.pi ^ 2 * (8 / 3 + 12288)) :=
        mul_le_mul_of_nonneg_left hglob.2 hκ_nn
    _ = ((2326 / (16 * Real.pi ^ 2) ^ 3) * (1024 * Real.pi ^ 2 * (8 / 3 + 12288))) * R⁻¹ ^ 2 :=
        mul_right_comm (2326 / (16 * Real.pi ^ 2) ^ 3) (R⁻¹ ^ 2)
          (1024 * Real.pi ^ 2 * (8 / 3 + 12288))

/-- **6D Integrability Away from the Full Diagonal & Exponential Tail Bound for the Euclidean `G`
Triangle on `{max ‖z‖ ‖w‖ > L}` (the paper)**:
for EVERY `L > 0` (both `L = η` for any positive cutoff and `L = c_0 R` for the normal-chart tail),
`euclideanTriangleIntegrand` is `IntegrableOn` `{max ‖z‖ ‖w‖ > L}` (with no cutoff needed on
individual codimension-3 edges!) and for any set `Ω ⊆ ℝ³ × ℝ³`,
`∫_{Ω ∩ {m > L}} G(‖z‖)^2 G(‖w‖)^2 G(‖z - w‖)^2 ≤ (1024 π^2 / (16 π^2)^3) (e^{-4 L} / (1 - e^{-4 L})) ≤ (128 π^2 / ((16 π^2)^3 L^2))`. -/
theorem integrableOn_and_euclidean_triangle_exponential_tail_R3
    {L : ℝ} (hL : 0 < L) :
    IntegrableOn euclideanTriangleIntegrand {p : R3 × R3 | L < max ‖p.1‖ ‖p.2‖}
        (volume : Measure (R3 × R3)) ∧
      ∀ Ω : Set (R3 × R3),
        (∫ p in Ω ∩ {p | L < max ‖p.1‖ ‖p.2‖}, euclideanTriangleIntegrand p) ≤
          (1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) *
            (Real.exp (-4 * L) / (1 - Real.exp (-4 * L))) ∧
        (1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) *
            (Real.exp (-4 * L) / (1 - Real.exp (-4 * L))) ≤
          (128 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) / L ^ 2 := by
  have hunit := integrableOn_and_setIntegral_triSingKernel_unitShell6D
  have hpt_G_le : ∀ p : R3 × R3,
      euclideanTriangleIntegrand p ≤
        (1 / (16 * Real.pi ^ 2) ^ 3) * Real.exp (-4 * max ‖p.1‖ ‖p.2‖) * triSingKernel p := by
    intro ⟨z, w⟩
    unfold euclideanTriangleIntegrand triSingKernel Ordered.Curvature.yukawaG
    dsimp only
    by_cases h0 : ‖z‖ = 0 ∨ ‖w‖ = 0 ∨ ‖z - w‖ = 0
    · rcases h0 with h | h | h
      · simp only [h, mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
        positivity
      · simp only [h, mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
        positivity
      · simp only [h, mul_zero, div_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        positivity
    · push Not at h0
      rcases h0 with ⟨hz0, hw0, hzw0⟩
      rw [div_pow, div_pow, div_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul]
      have hsum_ge : 2 * max ‖z‖ ‖w‖ ≤ ‖z‖ + ‖w‖ + ‖z - w‖ := by
        rcases max_cases ‖z‖ ‖w‖ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]
          have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
            calc
              ‖z‖ = ‖w + (z - w)‖ := by abel_nf
              _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
          linarith
        · rw [hm]
          have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
            calc
              ‖w‖ = ‖z - (z - w)‖ := by abel_nf
              _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le _ _
          linarith
      have hexp_le :
          Real.exp (((2 : ℕ) : ℝ) * -‖z‖) * Real.exp (((2 : ℕ) : ℝ) * -‖w‖) *
              Real.exp (((2 : ℕ) : ℝ) * -‖z - w‖) ≤
            Real.exp (-4 * max ‖z‖ ‖w‖) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith
      have hrew_lhs :
          (Real.exp (((2 : ℕ) : ℝ) * -‖z‖) / (4 * Real.pi * ‖z‖) ^ 2) *
              (Real.exp (((2 : ℕ) : ℝ) * -‖w‖) / (4 * Real.pi * ‖w‖) ^ 2) *
              (Real.exp (((2 : ℕ) : ℝ) * -‖z - w‖) / (4 * Real.pi * ‖z - w‖) ^ 2) =
            (1 / (16 * Real.pi ^ 2) ^ 3) *
              (Real.exp (((2 : ℕ) : ℝ) * -‖z‖) * Real.exp (((2 : ℕ) : ℝ) * -‖w‖) *
                Real.exp (((2 : ℕ) : ℝ) * -‖z - w‖)) *
              (1 / (‖z‖ ^ 2 * ‖w‖ ^ 2 * ‖z - w‖ ^ 2)) := by
        ring
      rw [hrew_lhs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
  -- Decompose `{L < max ‖p.1‖ ‖p.2‖} = ⋃ n : ℕ, shell6D (2^{n + 1} * L)`:
  let sTail : ℕ → Set (R3 × R3) := fun n => shell6D ((2 : ℝ) ^ (n + 1) * L)
  have htail_disj : Pairwise (fun i j => Disjoint (sTail i) (sTail j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    dsimp [sTail, shell6D] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
      have hhalf : ((2 : ℝ) ^ (j + 1) * L) / 2 = (2 : ℝ) ^ j * L := by rw [pow_succ]; ring
      have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hL)
      linarith
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
      have hhalf : ((2 : ℝ) ^ (i + 1) * L) / 2 = (2 : ℝ) ^ i * L := by rw [pow_succ]; ring
      have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hL)
      linarith
  have hcover_tail : (⋃ n : ℕ, sTail n) = {p : R3 × R3 | L < max ‖p.1‖ ‖p.2‖} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hlo, _⟩
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      have hhalf : ((2 : ℝ) ^ (n + 1) * L) / 2 = (2 : ℝ) ^ n * L := by rw [pow_succ]; ring
      have hL_le : L ≤ (2 : ℝ) ^ n * L := by simpa using mul_le_mul_of_nonneg_right hge1 (le_of_lt hL)
      linarith
    · intro hmL
      set m := max ‖p.1‖ ‖p.2‖
      have hex : ∃ n : ℕ, m ≤ (2 : ℝ) ^ (n + 1) * L := by
        obtain ⟨k, hk⟩ := exists_lt_nsmul zero_lt_one (m / L)
        refine ⟨k, ?_⟩
        have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have hnat : k ≤ 2 ^ (k + 1) := le_of_lt (lt_trans (Nat.lt_succ_self k) (Nat.lt_two_pow_self))
          exact_mod_cast hnat
        simp only [nsmul_eq_mul, mul_one] at hk
        have hdiv_le : m / L ≤ (2 : ℝ) ^ (k + 1) := le_of_lt (lt_of_lt_of_le hk hk')
        exact (div_le_iff₀ hL).mp hdiv_le
      classical
      let n := Nat.find hex
      have hn_le : m ≤ (2 : ℝ) ^ (n + 1) * L := Nat.find_spec hex
      have hn_gt : ((2 : ℝ) ^ (n + 1) * L) / 2 < m := by
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · simp only [hn0, zero_add, pow_one]
          linarith
        · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn_pos)
          have hkn : k < n := by omega
          have hnot := Nat.find_min hex hkn
          push Not at hnot
          rw [Nat.succ_eq_add_one] at hk_eq
          rw [hk_eq]
          have : ((2 : ℝ) ^ (k + 1 + 1) * L) / 2 = (2 : ℝ) ^ (k + 1) * L := by
            rw [pow_succ]; ring
          linarith
      exact ⟨n, hn_gt, hn_le⟩
  set q := Real.exp (-4 * L)
  have hq_nn : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have hq_lt1 : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have htwo_ge_succ : ∀ n : ℕ, ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
        push_cast
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        linarith
  have hshell_tail : ∀ n : ℕ,
      IntegrableOn euclideanTriangleIntegrand (sTail n) (volume : Measure (R3 × R3)) ∧
        (∫ p in sTail n, euclideanTriangleIntegrand p) ≤
          ((1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * q) * q ^ n := by
    intro n
    have hr_pos : 0 < (2 : ℝ) ^ (n + 1) * L := by positivity
    have hs := integrableOn_and_setIntegral_triSingKernel_shell6D hr_pos
    have hpt_n : ∀ p ∈ sTail n,
        euclideanTriangleIntegrand p ≤
          ((1 / (16 * Real.pi ^ 2) ^ 3) * (q * q ^ n)) * triSingKernel p := by
      intro p ⟨hlo, _⟩
      have hhalf : ((2 : ℝ) ^ (n + 1) * L) / 2 = (2 : ℝ) ^ n * L := by rw [pow_succ]; ring
      have hm_ge : ((n : ℝ) + 1) * L ≤ max ‖p.1‖ ‖p.2‖ := by
        calc
          ((n : ℝ) + 1) * L ≤ (2 : ℝ) ^ n * L :=
            mul_le_mul_of_nonneg_right (htwo_ge_succ n) (le_of_lt hL)
          _ ≤ max ‖p.1‖ ‖p.2‖ := by linarith
      have hexp_q : Real.exp (-4 * max ‖p.1‖ ‖p.2‖) ≤ q * q ^ n := by
        have hqn : q * q ^ n = Real.exp (-4 * L * ((n : ℝ) + 1)) := by
          dsimp [q]
          rw [← pow_succ', ← Real.exp_natCast_mul]
          push_cast
          ring_nf
        rw [hqn]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc
        euclideanTriangleIntegrand p
            ≤ (1 / (16 * Real.pi ^ 2) ^ 3) * Real.exp (-4 * max ‖p.1‖ ‖p.2‖) * triSingKernel p :=
              hpt_G_le p
        _ ≤ ((1 / (16 * Real.pi ^ 2) ^ 3) * (q * q ^ n)) * triSingKernel p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_q (by positivity))
              (triSingKernel_nonneg p)
    have hint_n : IntegrableOn euclideanTriangleIntegrand (sTail n) := by
      refine Integrable.mono' (hs.1.const_mul ((1 / (16 * Real.pi ^ 2) ^ 3) * (q * q ^ n)))
        euclideanTriangleIntegrand_measurable.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem (shell6D_measurable _)] with p hp
      rw [Real.norm_of_nonneg (euclideanTriangleIntegrand_nonneg p)]
      exact hpt_n p hp
    refine ⟨hint_n, ?_⟩
    calc
      (∫ p in sTail n, euclideanTriangleIntegrand p)
          ≤ ∫ p in sTail n, ((1 / (16 * Real.pi ^ 2) ^ 3) * (q * q ^ n)) * triSingKernel p :=
            setIntegral_mono_on hint_n (hs.1.const_mul _) (shell6D_measurable _) hpt_n
      _ = ((1 / (16 * Real.pi ^ 2) ^ 3) * (q * q ^ n)) * ∫ p in sTail n, triSingKernel p :=
          integral_const_mul _ _
      _ ≤ ((1 / (16 * Real.pi ^ 2) ^ 3) * (q * q ^ n)) * (1024 * Real.pi ^ 2) := by
          rw [hs.2]
          exact mul_le_mul_of_nonneg_left hunit.2 (by positivity)
      _ = ((1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * q) * q ^ n := by ring
  have hgeom_tail :
      Summable (fun n : ℕ => ((1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * q) * q ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
  have hnorm_step : ∀ n : ℕ,
      (∫ p in sTail n, ‖euclideanTriangleIntegrand p‖) ≤
        ((1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * q) * q ^ n := by
    intro n
    have heq : (∫ p in sTail n, ‖euclideanTriangleIntegrand p‖) =
        ∫ p in sTail n, euclideanTriangleIntegrand p :=
      setIntegral_congr_fun (shell6D_measurable _) fun p _ =>
        Real.norm_of_nonneg (euclideanTriangleIntegrand_nonneg p)
    rw [heq]
    exact (hshell_tail n).2
  have hsum_norm : Summable (fun n : ℕ => ∫ p in sTail n, ‖euclideanTriangleIntegrand p‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      hnorm_step hgeom_tail
  have htail_int_union : IntegrableOn euclideanTriangleIntegrand (⋃ n : ℕ, sTail n) :=
    integrableOn_iUnion_of_summable_integral_norm (fun n => (hshell_tail n).1) hsum_norm
  have htail_int : IntegrableOn euclideanTriangleIntegrand {p | L < max ‖p.1‖ ‖p.2‖} := by
    rwa [← hcover_tail]
  have htail_total :
      (∫ p in {p : R3 × R3 | L < max ‖p.1‖ ‖p.2‖}, euclideanTriangleIntegrand p) ≤
        (1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (q / (1 - q)) := by
    rw [← hcover_tail, integral_iUnion (fun _ => shell6D_measurable _) htail_disj htail_int_union]
    have hsum_raw : Summable (fun n : ℕ => ∫ p in sTail n, euclideanTriangleIntegrand p) :=
      Summable.of_nonneg_of_le
        (fun _ => integral_nonneg fun p => euclideanTriangleIntegrand_nonneg p)
        (fun n => (hshell_tail n).2) hgeom_tail
    calc
      (∑' n : ℕ, ∫ p in sTail n, euclideanTriangleIntegrand p)
          ≤ ∑' n : ℕ, ((1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * q) * q ^ n :=
            Summable.tsum_le_tsum (fun n => (hshell_tail n).2) hsum_raw hgeom_tail
      _ = ((1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * q) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
      _ = (1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (q / (1 - q)) := by ring
  refine ⟨htail_int, fun Ω => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ htail_total
    exact setIntegral_mono_set htail_int
      (Filter.Eventually.of_forall fun p => euclideanTriangleIntegrand_nonneg p)
      (Filter.Eventually.of_forall fun _ hp => hp.2)
  · -- Quadratic bound `q / (1 - q) = 1 / (e^{4 L} - 1) ≤ 1 / (8 L^2)`:
    have hexp_quad : 1 + 8 * L ^ 2 ≤ Real.exp (4 * L) := by
      have hf1 : ∀ b ≥ 0, 0 ≤ Real.exp b - (1 + b) := fun b _ => by
        linarith [Real.add_one_le_exp b]
      have hf2 : 0 ≤ Real.exp (4 * L) - (1 + (4 * L) + (4 * L) ^ 2 / 2) := by
        refine nonneg_of_hasDerivAt_nonneg_Icc
          (fun t => Real.exp t - (1 + t + t ^ 2 / 2))
          (fun t => Real.exp t - (1 + t))
          (by positivity : 0 ≤ 4 * L) (by simp)
          (fun x _ => ?_) (fun x hx => hf1 x hx.1)
        have hp : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + x) x :=
          hasDerivAt_of_eq
            (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
              ((hasDerivAt_pow 2 x).div_const 2))
            (fun _ => rfl) (by norm_num)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_exp x).sub hp) (fun _ => rfl) rfl
      linarith
    have hq_inv : q / (1 - q) = 1 / (Real.exp (4 * L) - 1) := by
      dsimp [q]
      have hprod : Real.exp (-4 * L) * Real.exp (4 * L) = 1 := by
        rw [← Real.exp_add]
        have : -4 * L + 4 * L = 0 := by ring
        rw [this, Real.exp_zero]
      have h1 : 1 - Real.exp (-4 * L) ≠ 0 := by dsimp [q] at hq_lt1; linarith
      have h2 : Real.exp (4 * L) - 1 ≠ 0 := by
        have : 0 < 8 * L ^ 2 := by positivity
        linarith
      rw [div_eq_div_iff h1 h2]
      calc
        Real.exp (-4 * L) * (Real.exp (4 * L) - 1)
            = Real.exp (-4 * L) * Real.exp (4 * L) - Real.exp (-4 * L) := by ring
        _ = 1 - Real.exp (-4 * L) := by rw [hprod]
        _ = 1 * (1 - Real.exp (-4 * L)) := (one_mul _).symm
    have hquot_le : q / (1 - q) ≤ 1 / (8 * L ^ 2) := by
      rw [hq_inv]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc
      (1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (q / (1 - q))
          ≤ (1024 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) * (1 / (8 * L ^ 2)) :=
            mul_le_mul_of_nonneg_left hquot_le (by positivity)
      _ = (128 * Real.pi ^ 2 / (16 * Real.pi ^ 2) ^ 3) / L ^ 2 := by ring

/-- **Cylinder `U` Triangle Exponential Tail Bound Outside the Normal Region (the paper)**:
on any `[SFinite μ]` measure space `(α, μ)` (e.g. `ℝ × S_R^2`), when `D(i, j) ≥ L` or `D(l, i) ≥ L`
(`L > 0`, e.g. `L = (2/5) c_0 R` via `sin_ge_two_fifths_mul`), the long edge absorbs `e^{-3 L / 2} / (4π L)`,
leaving one unsquared half-decay kernel `U_{1/2}` and two squared half-decay kernels `U_{1/2}^2`,
bounded by `schur_L43_to_L2_pairing_continuum`! -/
theorem cylinder_U_triangle_exponential_tail_continuum
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (D χ : α → α → ℝ)
    (hD_nn : ∀ a b, 0 ≤ D a b) (hD_symm : ∀ a b, D a b = D b a)
    (hχ_01 : ∀ a b, 0 ≤ χ a b ∧ χ a b ≤ 1) (_hχ_symm : ∀ a b, χ a b = χ b a)
    (hD_meas : Measurable (Function.uncurry D))
    (hχ_meas : Measurable (Function.uncurry χ))
    {L c2h c83h : ℝ} (hL : 0 < L) (_hc2h : 0 ≤ c2h) (hc83h : 0 ≤ c83h)
    (hL2_half_int : ∀ a,
      Integrable (fun b => (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ 2) μ)
    (hL2_half_le : ∀ a,
      (∫ b, (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ 2 ∂μ) ≤ c2h ^ 2)
    (hL83_half_int : ∀ a,
      Integrable
        (fun b => (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ (8 / 3 : ℝ)) μ)
    (hL83_half_le : ∀ a,
      (∫ b, (if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) ^ (8 / 3 : ℝ) ∂μ) ≤
        c83h ^ (8 / 3 : ℝ))
    (i : α) :
    let U : α → α → ℝ := fun a b =>
      if D a b = 0 then 0 else χ a b * Ordered.Curvature.yukawaG (D a b)
    let Tail : Set (α × α) := {p | L ≤ max (D i p.1) (D p.2 i)}
    IntegrableOn (fun p : α × α => (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) Tail (μ.prod μ) ∧
      (∫ p in Tail, (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 ∂(μ.prod μ)) ≤
        (Real.exp (-3 * L / 2) / (2 * Real.pi * L)) * c2h * c83h ^ 4 := by
  intro U Tail
  let H : α → α → ℝ := fun a b =>
    if D a b = 0 then 0 else Real.exp (-D a b / 2) / (4 * Real.pi * D a b)
  have hH_nn : ∀ a b, 0 ≤ H a b := by
    intro a b
    dsimp [H]
    by_cases h0 : D a b = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have : 0 < D a b := lt_of_le_of_ne (hD_nn a b) (Ne.symm h0)
      positivity
  have hH_symm : ∀ a b, H a b = H b a := by
    intro a b; dsimp [H]; rw [hD_symm a b]
  have hH_meas : Measurable (Function.uncurry H) := by
    have hz : MeasurableSet {p : α × α | D p.1 p.2 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage hD_meas
    exact Measurable.ite hz measurable_const
      (((hD_meas.neg.div_const 2).exp).div (measurable_const.mul hD_meas))
  have hU_meas : Measurable (Function.uncurry U) := by
    have hz : MeasurableSet {p : α × α | D p.1 p.2 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage hD_meas
    have hG : Measurable Ordered.Curvature.yukawaG :=
      (measurable_id.neg.exp).div (measurable_const.mul measurable_id)
    exact Measurable.ite hz measurable_const (hχ_meas.mul (hG.comp hD_meas))
  have hU_le_H2 : ∀ a b, (U a b) ^ 2 ≤ (H a b) ^ 2 := by
    intro a b
    dsimp [U, H]
    by_cases h0 : D a b = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hd_pos : 0 < D a b := lt_of_le_of_ne (hD_nn a b) (Ne.symm h0)
      unfold Ordered.Curvature.yukawaG
      have h1 : χ a b * (Real.exp (-D a b) / (4 * Real.pi * D a b)) ≤
          Real.exp (-D a b / 2) / (4 * Real.pi * D a b) := by
        calc
          χ a b * (Real.exp (-D a b) / (4 * Real.pi * D a b))
              ≤ 1 * (Real.exp (-D a b) / (4 * Real.pi * D a b)) :=
                mul_le_mul_of_nonneg_right (hχ_01 a b).2 (by positivity)
          _ = Real.exp (-D a b) / (4 * Real.pi * D a b) := one_mul _
          _ ≤ Real.exp (-D a b / 2) / (4 * Real.pi * D a b) :=
              div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg (hχ_01 a b).1 (by positivity)) h1 2
  have hU_absorb : ∀ a b, L ≤ D a b →
      (U a b) ^ 2 ≤ (Real.exp (-3 * L / 2) / (4 * Real.pi * L)) * H a b := by
    intro a b hDL
    have hd_pos : 0 < D a b := lt_of_lt_of_le hL hDL
    have hd0 : D a b ≠ 0 := ne_of_gt hd_pos
    dsimp [U, H]
    simp only [hd0, ↓reduceIte]
    unfold Ordered.Curvature.yukawaG
    have hχ2 : (χ a b) ^ 2 ≤ 1 := by
      calc
        (χ a b) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hχ_01 a b).1 (hχ_01 a b).2 2
        _ = 1 := one_pow 2
    have hexp_split : (Real.exp (-D a b)) ^ 2 = Real.exp (-3 * D a b / 2) * Real.exp (-D a b / 2) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hexp_L : Real.exp (-3 * D a b / 2) ≤ Real.exp (-3 * L / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hden_L : 1 / (4 * Real.pi * D a b) ≤ 1 / (4 * Real.pi * L) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hDL (by positivity))
    calc
      (χ a b * (Real.exp (-D a b) / (4 * Real.pi * D a b))) ^ 2
          = (χ a b) ^ 2 *
              ((Real.exp (-3 * D a b / 2) * (1 / (4 * Real.pi * D a b))) *
                (Real.exp (-D a b / 2) / (4 * Real.pi * D a b))) := by
            rw [mul_pow, div_pow, hexp_split]
            ring
      _ ≤ 1 *
            ((Real.exp (-3 * L / 2) * (1 / (4 * Real.pi * L))) *
              (Real.exp (-D a b / 2) / (4 * Real.pi * D a b))) := by
          refine mul_le_mul hχ2 ?_ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_L hden_L (by positivity) (le_of_lt (Real.exp_pos _)))
            (by positivity)
      _ = (Real.exp (-3 * L / 2) / (4 * Real.pi * L)) *
            (Real.exp (-D a b / 2) / (4 * Real.pi * D a b)) := by ring
  -- Apply `schur_L43_to_L2_pairing_continuum` to `(j, l) ↦ H(i, j) * H(j, l)^2 * H(l, i)^2`:
  set γ := c83h ^ (1 / 3 : ℝ)
  have hγ_nn : 0 ≤ γ := Real.rpow_nonneg hc83h _
  have hγ3 : γ ^ 3 = c83h := by
    dsimp [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc83h]; norm_num
  have hγ8 : c83h ^ (8 / 3 : ℝ) = γ ^ 8 := by
    dsimp [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hc83h]; congr 1; norm_num
  have hsq_43 : ∀ {y : ℝ}, 0 ≤ y → (y ^ 2) ^ (4 / 3 : ℝ) = y ^ (8 / 3 : ℝ) := by
    intro y hy; rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]; congr 1; norm_num
  have hA_row_eq : ∀ j, (fun l => ((H j l) ^ 2) ^ (4 / 3 : ℝ)) = fun l => (H j l) ^ (8 / 3 : ℝ) := by
    intro j; ext l; exact hsq_43 (hH_nn j l)
  have hA_col_eq : ∀ l, (fun j => ((H j l) ^ 2) ^ (4 / 3 : ℝ)) = fun j => (H l j) ^ (8 / 3 : ℝ) := by
    intro l; ext j; rw [hH_symm j l, hsq_43 (hH_nn l j)]
  have hv_eq : (fun l => ((H l i) ^ 2) ^ (4 / 3 : ℝ)) = fun l => (H i l) ^ (8 / 3 : ℝ) := by
    ext l; rw [hH_symm l i, hsq_43 (hH_nn i l)]
  have hschur := schur_L43_to_L2_pairing_continuum μ
    (fun j => H i j) (fun l => (H l i) ^ 2) (fun j l => (H j l) ^ 2)
    (fun j => hH_nn i j) (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (hH_meas.comp (Measurable.prodMk measurable_const measurable_id))
    ((hH_meas.comp (Measurable.prodMk measurable_id measurable_const)).pow_const 2)
    (hH_meas.pow_const 2)
    (pow_nonneg hγ_nn 8) (pow_nonneg hγ_nn 8)
    (hL2_half_int i) (hL2_half_le i)
    (fun j => by rw [hA_row_eq j]; exact hL83_half_int j)
    (fun j => by rw [hA_row_eq j, ← hγ8]; exact hL83_half_le j)
    (fun l => by rw [hA_col_eq l]; exact hL83_half_int l)
    (fun l => by rw [hA_col_eq l, ← hγ8]; exact hL83_half_le l)
    (by rw [hv_eq]; exact hL83_half_int i)
    (by rw [hv_eq, ← hγ8]; exact hL83_half_le i)
  have hschur_val :
      (∫ p : α × α, H i p.1 * (H p.1 p.2) ^ 2 * (H p.2 i) ^ 2 ∂(μ.prod μ)) ≤ c2h * c83h ^ 4 := by
    have hrhs_eq : c2h ^ 2 * (γ ^ 8 * γ ^ 8) * Real.sqrt (γ ^ 8 * γ ^ 8) = (c2h * c83h ^ 4) ^ 2 := by
      have h16 : γ ^ 8 * γ ^ 8 = (γ ^ 8) ^ 2 := by ring
      rw [h16, Real.sqrt_sq (pow_nonneg hγ_nn 8)]
      calc
        c2h ^ 2 * (γ ^ 8) ^ 2 * γ ^ 8 = (c2h * (γ ^ 3) ^ 4) ^ 2 := by ring
        _ = (c2h * c83h ^ 4) ^ 2 := by rw [hγ3]
    have h2 := hschur.2
    rw [hrhs_eq] at h2
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  -- Dominate `Tail.indicator (U^2 U^2 U^2)` by `(e^{-3 L / 2} / (4π L)) * (domL + domL ∘ Prod.swap)`:
  set αL := Real.exp (-3 * L / 2) / (4 * Real.pi * L)
  have hαL_nn : 0 ≤ αL := by dsimp [αL]; positivity
  let domL : α × α → ℝ := fun p => H i p.1 * (H p.1 p.2) ^ 2 * (H p.2 i) ^ 2
  have hdomL_swap_int : Integrable (fun p : α × α => domL p.swap) (μ.prod μ) := hschur.1.swap
  have hdom_tot_int : Integrable (fun p : α × α => αL * (domL p + domL p.swap)) (μ.prod μ) :=
    (hschur.1.add hdomL_swap_int).const_mul αL
  have hTail_meas : MeasurableSet Tail :=
    measurableSet_le measurable_const
      ((hD_meas.comp (Measurable.prodMk measurable_const measurable_fst)).max
        (hD_meas.comp (Measurable.prodMk measurable_snd measurable_const)))
  have hUtri_meas : Measurable (fun p : α × α => (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2) :=
    ((((hU_meas.comp (Measurable.prodMk measurable_const measurable_fst)).pow_const 2).mul
      (hU_meas.pow_const 2)).mul
      ((hU_meas.comp (Measurable.prodMk measurable_snd measurable_const)).pow_const 2))
  have hpt_tail : ∀ p ∈ Tail,
      (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 ≤ αL * (domL p + domL p.swap) := by
    intro ⟨j, l⟩ hp
    dsimp [Tail] at hp
    rcases max_cases (D i j) (D l i) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hp
      have h1 := hU_absorb i j hp
      have h2 := hU_le_H2 j l
      have h3 := hU_le_H2 l i
      have hprod :
          (U i j) ^ 2 * (U j l) ^ 2 * (U l i) ^ 2 ≤ αL * domL (j, l) := by
        dsimp [domL]
        have hm12 := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hαL_nn (hH_nn i j))
        have hm123 := mul_le_mul hm12 h3 (sq_nonneg _)
          (mul_nonneg (mul_nonneg hαL_nn (hH_nn i j)) (sq_nonneg _))
        linarith
      have hswap_nn : 0 ≤ αL * domL (l, j) :=
        mul_nonneg hαL_nn
          (mul_nonneg (mul_nonneg (hH_nn i l) (sq_nonneg _)) (sq_nonneg _))
      dsimp [domL] at hprod hswap_nn ⊢
      linarith
    · rw [hm] at hp
      have h1 := hU_le_H2 i j
      have h2 := hU_le_H2 j l
      have h3 := hU_absorb l i hp
      have hprod :
          (U i j) ^ 2 * (U j l) ^ 2 * (U l i) ^ 2 ≤ αL * domL (l, j) := by
        dsimp [domL]
        rw [hH_symm i l, hH_symm l j, hH_symm j i]
        have hm12 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        have hm123 := mul_le_mul hm12 h3 (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
      have horig_nn : 0 ≤ αL * domL (j, l) :=
        mul_nonneg hαL_nn
          (mul_nonneg (mul_nonneg (hH_nn i j) (sq_nonneg _)) (sq_nonneg _))
      dsimp [domL] at hprod horig_nn ⊢
      linarith
  have hint_tail :
      IntegrableOn (fun p : α × α => (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2)
        Tail (μ.prod μ) := by
    refine Integrable.mono' hdom_tot_int.integrableOn hUtri_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hTail_meas] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt_tail p hp
  refine ⟨hint_tail, ?_⟩
  calc
    (∫ p in Tail, (U i p.1) ^ 2 * (U p.1 p.2) ^ 2 * (U p.2 i) ^ 2 ∂(μ.prod μ))
        ≤ ∫ p in Tail, αL * (domL p + domL p.swap) ∂(μ.prod μ) :=
          setIntegral_mono_on hint_tail hdom_tot_int.integrableOn hTail_meas hpt_tail
    _ ≤ ∫ p : α × α, αL * (domL p + domL p.swap) ∂(μ.prod μ) := by
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hdom_tot_int.integrableOn
          (Filter.Eventually.of_forall fun p =>
            mul_nonneg hαL_nn
              (add_nonneg
                (mul_nonneg (mul_nonneg (hH_nn i p.1) (sq_nonneg _)) (sq_nonneg _))
                (mul_nonneg (mul_nonneg (hH_nn i p.2) (sq_nonneg _)) (sq_nonneg _))))
          (Filter.Eventually.of_forall fun _ _ => mem_univ _)
    _ = αL * ((∫ p, domL p ∂(μ.prod μ)) + (∫ p, domL p.swap ∂(μ.prod μ))) := by
        rw [integral_const_mul, integral_add hschur.1 hdomL_swap_int]
    _ = αL * (2 * ∫ p, domL p ∂(μ.prod μ)) := by
        rw [integral_prod_swap]
        ring
    _ ≤ αL * (2 * (c2h * c83h ^ 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hschur_val zero_le_two) (by dsimp [αL]; positivity)
    _ = (Real.exp (-3 * L / 2) / (2 * Real.pi * L)) * c2h * c83h ^ 4 := by
        dsimp [αL]; ring

end Ordered.Singular

end
