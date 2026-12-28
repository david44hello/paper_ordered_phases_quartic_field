-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsScalar
public import Ordered.Proofs.FinitePartsLog
public import Ordered.Proofs.FinitePartsCylinder
public import Ordered.Proofs.FinitePartsQRho
public import Ordered.Proofs.FinitePartsBounds
public import Ordered.Proofs.FinitePartsCubic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.TypeStar

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

/-- Elementary `L^2` Cauchy-Schwarz inequality with simultaneous integrability of the product. -/
theorem integrable_and_abs_integral_mul_le_of_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun x => f x ^ 2) μ) (hg_int : Integrable (fun x => g x ^ 2) μ)
    (hf_le : (∫ x, f x ^ 2 ∂μ) ≤ A ^ 2) (hg_le : (∫ x, g x ^ 2 ∂μ) ≤ B ^ 2) :
    Integrable (fun x => f x * g x) μ ∧ |(∫ x, f x * g x ∂μ)| ≤ A * B := by
  have hpt : ∀ x : α, |f x * g x| ≤ (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := by
    intro x
    have hsq : 0 ≤ (B * |f x| - A * |g x|) ^ 2 := sq_nonneg _
    have h2AB : 0 < 2 * A * B := by positivity
    have hident :
        ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) * (2 * A * B) =
          B ^ 2 * |f x| ^ 2 + A ^ 2 * |g x| ^ 2 := by
      rw [sq_abs (f x), sq_abs (g x)]
      field_simp [hA.ne', hB.ne']
    have hmul : |f x * g x| * (2 * A * B) ≤
        ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) * (2 * A * B) := by
      rw [abs_mul, hident]
      nlinarith [hsq]
    exact le_of_mul_le_mul_right hmul h2AB
  have hmaj : Integrable (fun x => (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) μ :=
    (hf_int.const_mul (B / (2 * A))).add (hg_int.const_mul (A / (2 * B)))
  have hint : Integrable (fun x => f x * g x) μ :=
    Integrable.mono' hmaj (hf_meas.mul hg_meas) (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  calc
    |(∫ x, f x * g x ∂μ)|
      ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) ∂μ :=
        integral_mono hint.abs hmaj hpt
    _ = (B / (2 * A)) * (∫ x, f x ^ 2 ∂μ) + (A / (2 * B)) * (∫ x, g x ^ 2 ∂μ) := by
        rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by
        gcongr
    _ = A * B := by
        field_simp [hA.ne', hB.ne']
        ring

theorem abs_exp_sub_one_le_two_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hbounds := abs_le.mp hu
  rcases le_total 0 u with hu0 | hu0
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h3 : 1 ≤ (1 + 2 * u) * Real.exp (-u) := by
      calc
        (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by nlinarith
        _ ≤ (1 + 2 * u) * Real.exp (-u) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : Real.exp u ≤ 1 + 2 * u := by
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos u).le
      have hcancel : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [one_mul, mul_assoc, hcancel, mul_one] at hmul
      exact hmul
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hu0]
    linarith
  · have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
    have h2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hu0]
    linarith

theorem abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  rcases le_total u v with huv | hvu
  · have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
    have h4 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h2]
    nlinarith [Real.exp_pos (-u)]
  · have h1 : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-u) = Real.exp (-v) * Real.exp (-(u - v)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 1 - (u - v) ≤ Real.exp (-(u - v)) := by linarith [Real.add_one_le_exp (-(u - v))]
    have h4 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), h2]
    nlinarith [Real.exp_pos (-v)]

/-- Near-diagonal `O(D^{-2})` bound on `p^{3/2} E_a^3 - U^3` for `0 < D ≤ R / 2`. -/
theorem abs_ekernel_cube_sub_ukernel_cube_le_near {R a τ : ℝ} (hR : 0 < R) (ha : 0 < a)
    {x y : E3} (hD0 : 0 < cylDist R τ x y) (hDR : cylDist R τ x y ≤ R / 2) :
    |(pFactor R τ) ^ ((3 : ℝ) / 2) * EKernel R a τ x y ^ 3 - UKernel R τ x y ^ 3| ≤
      (7 * (1 / R + 2 * a + 1) / (64 * Real.pi ^ 3)) / cylDist R τ x y ^ 2 := by
  set D := cylDist R τ x y
  set sp := Real.sqrt (pFactor R τ)
  have hsp_eq : sp = Real.exp (τ / (2 * R)) := by
    dsimp [sp, pFactor]
    rw [← Real.sqrt_sq (Real.exp_pos (τ / (2 * R))).le]
    congr 1
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hτ_le : |τ| ≤ D := abs_time_le_cylDist hR τ x y
  have hu_le : |τ / (2 * R)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * R)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsp_pos : 0 < sp := by rw [hsp_eq]; exact Real.exp_pos _
  have hsp_le2 : sp ≤ 2 := by
    rw [hsp_eq]
    have h1 : τ / (2 * R) ≤ 1 / 2 := (abs_le.mp hu_le).2
    have h2 : Real.exp (τ / (2 * R)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
      linarith [Real.exp_one_lt_d9]
    have h4 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
    exact h2.trans h4
  have hsp_sub1 : |sp - 1| ≤ D / R := by
    rw [hsp_eq]
    calc
      |Real.exp (τ / (2 * R)) - 1| ≤ 2 * |τ / (2 * R)| := abs_exp_sub_one_le_two_abs hu_le
      _ = |τ| / R := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp [hR.ne']
      _ ≤ D / R := div_le_div_of_nonneg_right hτ_le hR.le
  have hexp_diff :
      |sp * Real.exp (-a * sp * D) - Real.exp (-D)| ≤ (1 / R + 2 * a + 1) * D := by
    have hsplit :
        sp * Real.exp (-a * sp * D) - Real.exp (-D) =
          (sp - 1) * Real.exp (-(a * sp * D)) +
            (Real.exp (-(a * sp * D)) - Real.exp (-D)) := by
      have : -a * sp * D = -(a * sp * D) := by ring
      rw [this]; ring
    rw [hsplit]
    have hexp_le1 : Real.exp (-(a * sp * D)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha.le hsp_pos.le) hD0.le))
    have h1 : |(sp - 1) * Real.exp (-(a * sp * D))| ≤ (1 / R) * D := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        |sp - 1| * Real.exp (-(a * sp * D)) ≤ (D / R) * 1 :=
          mul_le_mul hsp_sub1 hexp_le1 (Real.exp_pos _).le (div_nonneg hD0.le hR.le)
        _ = (1 / R) * D := by ring
    have h2 : |Real.exp (-(a * sp * D)) - Real.exp (-D)| ≤ (2 * a + 1) * D := by
      calc
        |Real.exp (-(a * sp * D)) - Real.exp (-D)|
          ≤ |a * sp * D - D| := abs_exp_neg_sub_exp_neg_le (by positivity) hD0.le
        _ = |a * sp - 1| * D := by
            rw [show a * sp * D - D = (a * sp - 1) * D by ring, abs_mul, abs_of_pos hD0]
        _ ≤ (2 * a + 1) * D := by
            refine mul_le_mul_of_nonneg_right ?_ hD0.le
            calc
              |a * sp - 1| ≤ |a * sp| + |(1 : ℝ)| := abs_sub _ _
              _ = a * sp + 1 := by rw [abs_of_pos (mul_pos ha hsp_pos), abs_one]
              _ ≤ 2 * a + 1 := by nlinarith
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [pFactor_three_halves_mul_cube]
  set A := sp * EKernel R a τ x y
  set B := UKernel R τ x y
  have hpiD : 0 < 4 * Real.pi * D := by positivity
  have hA_nn : 0 ≤ A := by
    dsimp [A, EKernel]; positivity
  have hB_nn : 0 ≤ B := by
    dsimp [B, UKernel]; positivity
  have hA_le : A ≤ 2 / (4 * Real.pi * D) := by
    change sp * (Real.exp (-a * sp * D) / (4 * Real.pi * D)) ≤ 2 / (4 * Real.pi * D)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hpiD.le
    have hexp1 : Real.exp (-a * sp * D) ≤ 1 := by
      have : -a * sp * D ≤ 0 := by
        have hp : 0 ≤ a * sp * D := mul_nonneg (mul_nonneg ha.le hsp_pos.le) hD0.le
        linarith
      exact Real.exp_le_one_iff.mpr this
    nlinarith [Real.exp_pos (-a * sp * D)]
  have hB_le : B ≤ 1 / (4 * Real.pi * D) := by
    change Real.exp (-D) / (4 * Real.pi * D) ≤ 1 / (4 * Real.pi * D)
    apply div_le_div_of_nonneg_right _ hpiD.le
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hAB_diff : |A - B| ≤ (1 / R + 2 * a + 1) / (4 * Real.pi) := by
    have hrew : A - B = (sp * Real.exp (-a * sp * D) - Real.exp (-D)) / (4 * Real.pi * D) := by
      change sp * (Real.exp (-a * sp * D) / (4 * Real.pi * D)) -
        Real.exp (-D) / (4 * Real.pi * D) = _
      ring
    rw [hrew, abs_div, abs_of_pos hpiD]
    calc
      |sp * Real.exp (-a * sp * D) - Real.exp (-D)| / (4 * Real.pi * D)
        ≤ ((1 / R + 2 * a + 1) * D) / (4 * Real.pi * D) :=
          div_le_div_of_nonneg_right hexp_diff hpiD.le
      _ = (1 / R + 2 * a + 1) / (4 * Real.pi) := by
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp [hD0.ne', hpi]
  have hquad : A ^ 2 + A * B + B ^ 2 ≤ 7 / (16 * Real.pi ^ 2 * D ^ 2) := by
    have hsum : A ^ 2 + A * B + B ^ 2 ≤
        (2 / (4 * Real.pi * D)) ^ 2 + (2 / (4 * Real.pi * D)) * (1 / (4 * Real.pi * D)) +
          (1 / (4 * Real.pi * D)) ^ 2 := by
      nlinarith
    refine hsum.trans_eq ?_
    ring
  have hcube : A ^ 3 - B ^ 3 = (A - B) * (A ^ 2 + A * B + B ^ 2) := by ring
  have hquad_nn : 0 ≤ A ^ 2 + A * B + B ^ 2 := by positivity
  rw [hcube, abs_mul, abs_of_nonneg hquad_nn]
  calc
    |A - B| * (A ^ 2 + A * B + B ^ 2)
      ≤ ((1 / R + 2 * a + 1) / (4 * Real.pi)) * (7 / (16 * Real.pi ^ 2 * D ^ 2)) :=
        mul_le_mul hAB_diff hquad hquad_nn (by positivity)
    _ = (7 * (1 / R + 2 * a + 1) / (64 * Real.pi ^ 3)) / D ^ 2 := by ring

/-- Sandwich comparison between `{D ≥ η}` and Euclidean balls `{‖z - x‖ ≥ η_±}` for `0 < η ≤ R / 2`. -/
theorem euclidean_sandwich_of_cylDist {R η τ : ℝ} (hR : 0 < R) (hη0 : 0 < η) (hηR : η ≤ R / 2)
    (x y : Sphere3 R) :
    (η * Real.exp (η / (2 * R)) ≤ ‖pFactor R τ • (y : E3) - (x : E3)‖ →
      η ≤ cylDist R τ (x : E3) (y : E3)) ∧
    (η ≤ cylDist R τ (x : E3) (y : E3) →
      η * Real.sqrt (1 - η / R) ≤ ‖pFactor R τ • (y : E3) - (x : E3)‖) := by
  have hxR : ‖(x : E3)‖ = R := mem_sphere_zero_iff_norm.mp x.2
  have hyR : ‖(y : E3)‖ = R := mem_sphere_zero_iff_norm.mp y.2
  have hdist : ‖pFactor R τ • (y : E3) - (x : E3)‖ =
      Real.sqrt (pFactor R τ) * cylDist R τ (x : E3) (y : E3) := by
    simpa using euclidean_dist_scaled_eq hR zero_le_one τ hxR hyR
  constructor
  · intro hge
    by_contra hlt
    push Not at hlt
    have hτ : |τ| < η := lt_of_le_of_lt (abs_time_le_cylDist hR τ (x : E3) (y : E3)) hlt
    have hsp_eq : Real.sqrt (pFactor R τ) = Real.exp (τ / (2 * R)) := by
      dsimp [pFactor]
      rw [← Real.sqrt_sq (Real.exp_pos (τ / (2 * R))).le]
      congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    have hsp_le : Real.sqrt (pFactor R τ) ≤ Real.exp (η / (2 * R)) := by
      rw [hsp_eq]
      apply Real.exp_le_exp.mpr
      exact (div_le_div_of_nonneg_right ((le_abs_self τ).trans hτ.le) (by positivity))
    have hprod_lt : Real.sqrt (pFactor R τ) * cylDist R τ (x : E3) (y : E3) <
        η * Real.exp (η / (2 * R)) := by
      calc
        Real.sqrt (pFactor R τ) * cylDist R τ (x : E3) (y : E3)
          ≤ Real.exp (η / (2 * R)) * cylDist R τ (x : E3) (y : E3) :=
            mul_le_mul_of_nonneg_right hsp_le (cylDist_nonneg _ _ _ _)
        _ < Real.exp (η / (2 * R)) * η :=
            mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
        _ = η * Real.exp (η / (2 * R)) := mul_comm _ _
    linarith [hdist]
  · intro hDge
    by_contra hlt
    push Not at hlt
    have h1η : 0 ≤ 1 - η / R := by
      have : η / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
      linarith
    have hsqrt_le1 : Real.sqrt (1 - η / R) ≤ 1 := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have : 0 ≤ η / R := by positivity
      linarith
    have hzx_lt_η : ‖pFactor R τ • (y : E3) - (x : E3)‖ < η :=
      lt_of_lt_of_le hlt (by nlinarith)
    have htri : ‖(x : E3)‖ - ‖pFactor R τ • (y : E3) - (x : E3)‖ ≤ ‖pFactor R τ • (y : E3)‖ := by
      have h := norm_sub_norm_le (x : E3) (pFactor R τ • (y : E3))
      rw [norm_sub_rev] at h
      linarith
    have hp_pos : 0 < pFactor R τ := Real.exp_pos _
    have hnorm_z : ‖pFactor R τ • (y : E3)‖ = pFactor R τ * R := by
      rw [norm_smul, Real.norm_of_nonneg hp_pos.le, hyR]
    have hp_gt : 1 - η / R < pFactor R τ := by
      rw [hxR, hnorm_z] at htri
      have hR_sub : R - η < pFactor R τ * R := by linarith
      have hdiv := (div_lt_iff₀ hR).mpr hR_sub
      have hrew : (R - η) / R = 1 - η / R := by field_simp [hR.ne']
      rwa [hrew] at hdiv
    have hsp_gt : Real.sqrt (1 - η / R) < Real.sqrt (pFactor R τ) :=
      Real.sqrt_lt_sqrt h1η hp_gt
    have hprod_gt : η * Real.sqrt (1 - η / R) <
        Real.sqrt (pFactor R τ) * cylDist R τ (x : E3) (y : E3) := by
      calc
        η * Real.sqrt (1 - η / R) < η * Real.sqrt (pFactor R τ) :=
          mul_lt_mul_of_pos_left hsp_gt hη0
        _ ≤ cylDist R τ (x : E3) (y : E3) * Real.sqrt (pFactor R τ) :=
          mul_le_mul_of_nonneg_right hDge (Real.sqrt_nonneg _)
        _ = Real.sqrt (pFactor R τ) * cylDist R τ (x : E3) (y : E3) := mul_comm _ _
    linarith [hdist]

theorem cylMeasure_singleton_zero_point {R : ℝ} (x : Sphere3 R) :
    cylMeasure R ({((0 : ℝ), x)} : Set (ℝ × Sphere3 R)) = 0 := by
  unfold cylMeasure
  have heq : ({((0 : ℝ), x)} : Set (ℝ × Sphere3 R)) = {(0 : ℝ)} ×ˢ {x} := by
    ext p; cases p; simp
  rw [heq, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem cylDist_pos_ae {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    ∀ᵐ p ∂cylMeasure R, 0 < cylDist R p.1 (x : E3) (p.2 : E3) := by
  have hcompl : ∀ p : ℝ × Sphere3 R, p ≠ (0, x) → 0 < cylDist R p.1 (x : E3) (p.2 : E3) := by
    intro p hp
    have hne : p.1 ≠ 0 ∨ (p.2 : E3) ≠ (x : E3) := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 (Subtype.ext h.2))
    have hsq : 0 < p.1 ^ 2 + ‖(x : E3) - (p.2 : E3)‖ ^ 2 := by
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
      · have hxy : (x : E3) - (p.2 : E3) ≠ 0 := sub_ne_zero.mpr h2.symm
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hxy))
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le hsq (sq_add_norm_sub_sq_le_cylDistSq hR p.1 _ _))
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (cylMeasure_singleton_zero_point x)
  push Not at hp
  by_contra hne
  exact (hcompl p hne).not_ge hp

/-- Absolute integrability of `p^{3/2} E_a^3 - U^3` on `ℝ × S_R^2` for every `a > 0`, `R > 0`. -/
theorem integrable_ekernel_cube_sub_ukernel_cube {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (x : Sphere3 R) :
    Integrable (fun p : ℝ × Sphere3 R =>
      (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
        UKernel R p.1 (x : E3) (p.2 : E3) ^ 3) (cylMeasure R) := by
  let diffFn : ℝ × Sphere3 R → ℝ := fun p =>
    (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
      UKernel R p.1 (x : E3) (p.2 : E3) ^ 3
  let S_near : Set (ℝ × Sphere3 R) := {p | cylDist R p.1 (x : E3) (p.2 : E3) ≤ R / 2}
  have hD_meas : Measurable fun p : ℝ × Sphere3 R => cylDist R p.1 (x : E3) (p.2 : E3) := by
    unfold cylDist cylDistSq
    exact Real.continuous_sqrt.measurable.comp
      ((by fun_prop : Measurable fun p : ℝ × Sphere3 R =>
        4 * R ^ 2 * Real.sinh (p.1 / (2 * R)) ^ 2).add
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.pow 2).measurable))
  have hS_meas : MeasurableSet S_near := measurableSet_le hD_meas measurable_const
  have hdiff_meas : Measurable diffFn := by
    dsimp [diffFn]
    have hm1 : Measurable fun p : ℝ × Sphere3 R => (pFactor R p.1) ^ ((3 : ℝ) / 2) := by
      unfold pFactor; fun_prop
    have hmE : Measurable fun p : ℝ × Sphere3 R => EKernel R a p.1 (x : E3) (p.2 : E3) := by
      unfold EKernel
      have hmsp : Measurable fun p : ℝ × Sphere3 R => -a * Real.sqrt (pFactor R p.1) := by
        unfold pFactor; fun_prop
      exact (Real.continuous_exp.measurable.comp (hmsp.mul hD_meas)).div
        (hD_meas.const_mul (4 * Real.pi))
    have hmU : Measurable fun p : ℝ × Sphere3 R => UKernel R p.1 (x : E3) (p.2 : E3) := by
      unfold UKernel
      exact ((Real.continuous_exp.comp continuous_neg).measurable.comp hD_meas).div
        (hD_meas.const_mul (4 * Real.pi))
    exact (hm1.mul (hmE.pow_const 3)).sub (hmU.pow_const 3)
  -- Near-diagonal integrability on `S_near`
  let C_near : ℝ := 7 * (1 / R + 2 * a + 1) / (64 * Real.pi ^ 3)
  let φ_near : ℝ → ℝ := fun r => if 0 < r ∧ r ≤ R / 2 then C_near / r ^ 2 else 0
  have hφ_near_meas : Measurable φ_near :=
    Measurable.ite (measurableSet_Ioc) (by fun_prop) measurable_const
  have hφ_near_nn : ∀ r ≥ 0, 0 ≤ φ_near r := by
    intro r _
    dsimp [φ_near, C_near]
    split_ifs <;> positivity
  have hφ_near_int_E3 : Integrable (fun w : E3 => φ_near ‖w‖) (volume : Measure E3) := by
    rw [integrable_radial_E3_iff φ_near]
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) (R / 2) ∪ Ioi (R / 2) :=
      (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
    rw [hunion]
    apply IntegrableOn.union
    · refine Integrable.mono'
        (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) (R / 2)) (C := C_near)
          (hs := by simp) (hC := by simp))
        (((measurable_id.pow_const 2).mul hφ_near_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      dsimp [φ_near]
      simp only [hr.1, hr.2, and_self, ↓reduceIte,
        mul_div_cancel₀ _ (pow_ne_zero 2 hr.1.ne')]
      rw [abs_of_nonneg (by dsimp [C_near]; positivity)]
    · refine (integrableOn_zero (s := Ioi (R / 2)) (μ := volume)).congr_fun
        (fun r (hr : R / 2 < r) => ?_) measurableSet_Ioi
      dsimp [φ_near]
      have hn : ¬(0 < r ∧ r ≤ R / 2) := fun h => not_lt.mpr h.2 hr
      simp [hn]
  have hnear_base :=
    (integrable_and_integral_cylDist_le_radial hR x hφ_near_meas hφ_near_nn hφ_near_int_E3).1
  have hint_near : Integrable (S_near.indicator diffFn) (cylMeasure R) := by
    refine Integrable.mono' hnear_base (hdiff_meas.indicator hS_meas).aestronglyMeasurable ?_
    filter_upwards [cylDist_pos_ae hR x] with p hDpos
    by_cases hp : p ∈ S_near
    · rw [indicator_of_mem hp, Real.norm_eq_abs]
      have hDR : cylDist R p.1 (x : E3) (p.2 : E3) ≤ R / 2 := hp
      dsimp [φ_near]
      simp only [hDpos, hDR, and_self, ↓reduceIte]
      exact abs_ekernel_cube_sub_ukernel_cube_le_near hR ha hDpos hDR
    · rw [indicator_of_notMem hp, norm_zero]
      exact hφ_near_nn _ (cylDist_nonneg _ _ _ _)
  -- Far-region integrability on `S_nearᶜ`
  have hint_far_U :
      Integrable (S_nearᶜ.indicator fun p : ℝ × Sphere3 R =>
        UKernel R p.1 (x : E3) (p.2 : E3) ^ 3) (cylMeasure R) := by
    have hU_cut := (integrable_and_integral_cylDist_le_radial hR x
      (measurable_yukawaCubeCutoff (R / 2))
      (fun r _ => yukawaCubeCutoff_nonneg (half_pos hR) r)
      (integrable_yukawaCubeCutoff_E3 (half_pos hR))).1
    refine Integrable.mono' hU_cut
      ((by unfold UKernel; exact (((Real.continuous_exp.comp continuous_neg).measurable.comp hD_meas).div
        (hD_meas.const_mul (4 * Real.pi))).pow_const 3 :
        Measurable fun p : ℝ × Sphere3 R => UKernel R p.1 (x : E3) (p.2 : E3) ^ 3).indicator
        hS_meas.compl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S_nearᶜ
    · have hgt : R / 2 < cylDist R p.1 (x : E3) (p.2 : E3) := not_le.mp hp
      rw [indicator_of_mem hp, Real.norm_eq_abs]
      have hU_nn : 0 ≤ UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 := by
        unfold UKernel; have : 0 < cylDist R p.1 (x : E3) (p.2 : E3) := lt_trans (half_pos hR) hgt
        positivity
      rw [abs_of_nonneg hU_nn]
      dsimp [yukawaCubeCutoff, UKernel]
      simp only [hgt.le, ↓reduceIte, le_rfl]
    · rw [indicator_of_notMem hp, norm_zero]
      exact yukawaCubeCutoff_nonneg (half_pos hR) _
  let η₀ : ℝ := (R / 2) * Real.sqrt (1 - (R / 2) / R)
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀]
    have h1 : 0 < 1 - (R / 2) / R := by
      have : (R / 2) / R = 1 / 2 := by field_simp [hR.ne']
      linarith
    have h2 : 0 < Real.sqrt (1 - (R / 2) / R) := Real.sqrt_pos.mpr h1
    positivity
  let fEuc : E3 → ℝ := fun z =>
    if η₀ ≤ ‖z - (x : E3)‖ then
      Real.exp (-3 * a * ‖z - (x : E3)‖) / (4 * Real.pi * ‖z - (x : E3)‖) ^ 3
    else 0
  have hfEuc_int : Integrable fEuc (volume : Measure E3) := by
    suffices h0 : Integrable (fun w : E3 =>
        if η₀ ≤ ‖w‖ then Real.exp (-3 * a * ‖w‖) / (4 * Real.pi * ‖w‖) ^ 3 else 0)
        (volume : Measure E3) by
      simpa [fEuc] using h0.comp_sub_right (x : E3)
    let φa : ℝ → ℝ := fun r =>
      if η₀ ≤ r then Real.exp (-3 * a * r) / (4 * Real.pi * r) ^ 3 else 0
    have hφa_meas : Measurable φa := Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
    rw [integrable_radial_E3_iff φa]
    have hmaj : IntegrableOn
        (fun r : ℝ => (1 / (64 * Real.pi ^ 3 * η₀)) * Real.exp ((-3 * a) * r)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -3 * a < 0) 0).const_mul _
    refine Integrable.mono' hmaj (((measurable_id.pow_const 2).mul hφa_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    dsimp [φa]
    split_ifs with h
    · have hnn : 0 ≤ r ^ 2 * (Real.exp (-3 * a * r) / (4 * Real.pi * r) ^ 3) := by positivity
      rw [abs_of_nonneg hnn]
      have hrew : r ^ 2 * (Real.exp (-3 * a * r) / (4 * Real.pi * r) ^ 3) =
          (1 / (64 * Real.pi ^ 3 * r)) * Real.exp ((-3 * a) * r) := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hr.ne', hpi]
        ring
      rw [hrew]
      gcongr
    · simp; positivity
  have hfCyl_int :
      Integrable (fun p : ℝ × Sphere3 R =>
        (pFactor R p.1) ^ 3 * fEuc (pFactor R p.1 • (p.2 : E3))) (cylMeasure R) :=
    (integrable_cylinder_to_euclidean_iff hR fEuc).mpr hfEuc_int
  have hint_far_E :
      Integrable (S_nearᶜ.indicator fun p : ℝ × Sphere3 R =>
        (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3)
        (cylMeasure R) := by
    have hmE3 : Measurable fun p : ℝ × Sphere3 R =>
        (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 := by
      have hm1 : Measurable fun p : ℝ × Sphere3 R => (pFactor R p.1) ^ ((3 : ℝ) / 2) := by
        unfold pFactor; fun_prop
      have hmsp : Measurable fun p : ℝ × Sphere3 R => -a * Real.sqrt (pFactor R p.1) := by
        unfold pFactor; fun_prop
      have hmE : Measurable fun p : ℝ × Sphere3 R => EKernel R a p.1 (x : E3) (p.2 : E3) := by
        unfold EKernel
        exact (Real.continuous_exp.measurable.comp (hmsp.mul hD_meas)).div
          (hD_meas.const_mul (4 * Real.pi))
      exact hm1.mul (hmE.pow_const 3)
    refine Integrable.mono' hfCyl_int (hmE3.indicator hS_meas.compl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S_nearᶜ
    · have hgt : R / 2 < cylDist R p.1 (x : E3) (p.2 : E3) := not_le.mp hp
      have hsand := (euclidean_sandwich_of_cylDist hR (half_pos hR) le_rfl x p.2).2 hgt.le
      change η₀ ≤ ‖pFactor R p.1 • (p.2 : E3) - (x : E3)‖ at hsand
      rw [indicator_of_mem hp]
      have hxR : ‖(x : E3)‖ = R := mem_sphere_zero_iff_norm.mp x.2
      have hyR : ‖(p.2 : E3)‖ = R := mem_sphere_zero_iff_norm.mp p.2.2
      have hdist : ‖pFactor R p.1 • (p.2 : E3) - (x : E3)‖ =
          Real.sqrt (pFactor R p.1) * cylDist R p.1 (x : E3) (p.2 : E3) := by
        simpa using euclidean_dist_scaled_eq hR zero_le_one p.1 hxR hyR
      have hD_pos : 0 < cylDist R p.1 (x : E3) (p.2 : E3) := lt_trans (half_pos hR) hgt
      have hp_pos : 0 < pFactor R p.1 := Real.exp_pos _
      have heq_val :
          (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 =
            (pFactor R p.1) ^ 3 * fEuc (pFactor R p.1 • (p.2 : E3)) := by
        dsimp [fEuc]
        simp only [hsand, ↓reduceIte]
        rw [pFactor_three_halves_mul_cube, hdist]
        unfold EKernel
        dsimp only
        set D := cylDist R p.1 (x : E3) (p.2 : E3)
        set sp := Real.sqrt (pFactor R p.1)
        have hsp_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
        have hsp_sq : sp ^ 2 = pFactor R p.1 := Real.sq_sqrt hp_pos.le
        have hexp3 : Real.exp (-a * sp * D) ^ 3 = Real.exp (-3 * a * (sp * D)) := by
          have : (-a * sp * D) + (-a * sp * D) + (-a * sp * D) = -3 * a * (sp * D) := by ring
          rw [pow_succ, pow_succ, pow_one, ← Real.exp_add, ← Real.exp_add, this]
        have hp3 : (pFactor R p.1) ^ 3 = sp ^ 6 := by
          rw [← hsp_sq]; ring
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        rw [mul_pow, div_pow, hexp3, hp3]
        field_simp [hD_pos.ne', hsp_pos.ne', hpi]
      rw [heq_val, Real.norm_eq_abs, abs_of_nonneg]
      dsimp [fEuc]; simp only [hsand, ↓reduceIte]; positivity
    · rw [indicator_of_notMem hp, norm_zero]
      dsimp [fEuc]; split_ifs with h
      · have : 0 < ‖pFactor R p.1 • (p.2 : E3) - (x : E3)‖ := lt_of_lt_of_le hη₀_pos h
        have : 0 < pFactor R p.1 := Real.exp_pos _
        positivity
      · simp
  have hint_far : Integrable (S_nearᶜ.indicator diffFn) (cylMeasure R) := by
    have hsub : S_nearᶜ.indicator diffFn =
        (S_nearᶜ.indicator fun p : ℝ × Sphere3 R =>
          (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3) -
        (S_nearᶜ.indicator fun p : ℝ × Sphere3 R =>
          UKernel R p.1 (x : E3) (p.2 : E3) ^ 3) := by
      ext p; by_cases hp : p ∈ S_nearᶜ <;> simp [diffFn, hp]
    rw [hsub]
    exact hint_far_E.sub hint_far_U
  have hsum : diffFn = S_near.indicator diffFn + S_nearᶜ.indicator diffFn := by
    ext p; by_cases hp : p ∈ S_near <;> simp [hp]
  change Integrable diffFn (cylMeasure R)
  rw [hsum]
  exact hint_near.add hint_far

/-- The integral of `p^{3/2} E_1^3 - U^3` over `ℝ × S_R^2` is bounded by `1 / (128 π^2 R^2)`
(proved by comparing `{D ≥ η}` with Euclidean balls `{‖z - x‖ ≥ η}` and sending `η ↓ 0`). -/
theorem abs_integral_ekernel_one_cube_sub_ukernel_cube_le {R : ℝ} (hR : 0 < R) (x : Sphere3 R) :
    |(∫ p : ℝ × Sphere3 R,
        ((pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R 1 p.1 (x : E3) (p.2 : E3) ^ 3 -
          UKernel R p.1 (x : E3) (p.2 : E3) ^ 3) ∂cylMeasure R)| ≤
      1 / (128 * Real.pi ^ 2 * R ^ 2) := by
  let E13 : ℝ × Sphere3 R → ℝ := fun p =>
    (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R 1 p.1 (x : E3) (p.2 : E3) ^ 3
  let U3 : ℝ × Sphere3 R → ℝ := fun p => UKernel R p.1 (x : E3) (p.2 : E3) ^ 3
  let diffFn : ℝ × Sphere3 R → ℝ := fun p => E13 p - U3 p
  have hdiff_int : Integrable diffFn (cylMeasure R) :=
    integrable_ekernel_cube_sub_ukernel_cube hR zero_lt_one x
  have hD_meas : Measurable fun p : ℝ × Sphere3 R => cylDist R p.1 (x : E3) (p.2 : E3) := by
    unfold cylDist cylDistSq
    exact Real.continuous_sqrt.measurable.comp
      ((by fun_prop : Measurable fun p : ℝ × Sphere3 R =>
        4 * R ^ 2 * Real.sinh (p.1 / (2 * R)) ^ 2).add
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.pow 2).measurable))
  let C₁ : ℝ := 7 * (1 / R + 2 * (1 : ℝ) + 1) / (64 * Real.pi ^ 3)
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  -- Bound for every fixed cutoff `0 < η ≤ R / 2`
  have hbound_eta : ∀ η : ℝ, 0 < η → η ≤ R / 2 →
      |(∫ p : ℝ × Sphere3 R, diffFn p ∂cylMeasure R)| ≤
        4 * Real.pi * C₁ * η +
          (1 / (16 * Real.pi ^ 2)) * (Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1) +
          1 / (128 * Real.pi ^ 2 * R ^ 2) := by
    intro η hη0 hηR
    let S_ge : Set (ℝ × Sphere3 R) := {p | η ≤ cylDist R p.1 (x : E3) (p.2 : E3)}
    have hS_ge_meas : MeasurableSet S_ge := measurableSet_le measurable_const hD_meas
    have hsplit_int :
        (∫ p : ℝ × Sphere3 R, diffFn p ∂cylMeasure R) =
          (∫ p in S_geᶜ, diffFn p ∂cylMeasure R) + (∫ p in S_ge, diffFn p ∂cylMeasure R) := by
      rw [add_comm, integral_add_compl hS_ge_meas hdiff_int]
    -- 1. Near-diagonal contribution `S_geᶜ = {D < η}`
    let φ_lt : ℝ → ℝ := fun r => if 0 < r ∧ r < η then C₁ / r ^ 2 else 0
    have hφ_lt_meas : Measurable φ_lt :=
      Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
    have hφ_lt_nn : ∀ r ≥ 0, 0 ≤ φ_lt r := by
      intro r _; dsimp [φ_lt]; split_ifs <;> positivity
    have hφ_lt_int_E3 : Integrable (fun w : E3 => φ_lt ‖w‖) (volume : Measure E3) := by
      rw [integrable_radial_E3_iff φ_lt]
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) η ∪ Ioi η :=
        (Ioc_union_Ioi_eq_Ioi hη0.le).symm
      rw [hunion]
      apply IntegrableOn.union
      · refine Integrable.mono'
          (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) η) (C := C₁)
            (hs := by simp) (hC := by simp))
          (((measurable_id.pow_const 2).mul hφ_lt_meas).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        dsimp [φ_lt]
        split_ifs with h
        · rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr.1.ne'), abs_of_nonneg hC₁_nn]
        · simp [hC₁_nn]
      · refine (integrableOn_zero (s := Ioi η) (μ := volume)).congr_fun
          (fun r (hr : η < r) => ?_) measurableSet_Ioi
        dsimp [φ_lt]
        have hn : ¬(0 < r ∧ r < η) := fun h => not_lt.mpr hr.le h.2
        simp [hn]
    have hnear_rad := integrable_and_integral_cylDist_le_radial hR x hφ_lt_meas hφ_lt_nn hφ_lt_int_E3
    have hnear_le : |(∫ p in S_geᶜ, diffFn p ∂cylMeasure R)| ≤ 4 * Real.pi * C₁ * η := by
      rw [← integral_indicator hS_ge_meas.compl]
      have hind_int : Integrable (S_geᶜ.indicator diffFn) (cylMeasure R) :=
        (integrable_indicator_iff hS_ge_meas.compl).mpr hdiff_int.integrableOn
      have hae_le : ∀ᵐ p ∂cylMeasure R,
          |S_geᶜ.indicator diffFn p| ≤ φ_lt (cylDist R p.1 (x : E3) (p.2 : E3)) := by
        filter_upwards [cylDist_pos_ae hR x] with p hDpos
        by_cases hp : p ∈ S_geᶜ
        · have hDlt : cylDist R p.1 (x : E3) (p.2 : E3) < η := not_le.mp hp
          rw [indicator_of_mem hp]
          dsimp [φ_lt]
          simp only [hDpos, hDlt, and_self, ↓reduceIte]
          exact abs_ekernel_cube_sub_ukernel_cube_le_near hR zero_lt_one hDpos (hDlt.le.trans hηR)
        · rw [indicator_of_notMem hp, abs_zero]
          exact hφ_lt_nn _ (cylDist_nonneg _ _ _ _)
      have heval_lt : (∫ w : E3, φ_lt ‖w‖) = 4 * Real.pi * C₁ * η := by
        rw [integral_radial_E3 φ_lt]
        have hcongr :
            (∫ r in Ioi (0 : ℝ), r ^ 2 * φ_lt r) =
              ∫ r in Ioo (0 : ℝ) η, C₁ := by
          rw [← integral_indicator measurableSet_Ioo]
          have hsub : Measure.restrict (volume : Measure ℝ) (Ioo 0 η) =
              (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo 0 η) := by
            rw [Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
          rw [integral_indicator measurableSet_Ioo, hsub, ← integral_indicator measurableSet_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
          dsimp [φ_lt]
          by_cases hlt : r < η
          · have hmem : r ∈ Ioo (0 : ℝ) η := ⟨hr, hlt⟩
            simp only [hr, hlt, and_self, ↓reduceIte]
            rw [indicator_of_mem hmem, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
          · have hnmem : r ∉ Ioo (0 : ℝ) η := fun hm => hlt hm.2
            simp only [hlt, and_false, ↓reduceIte, mul_zero]
            rw [indicator_of_notMem hnmem]
        rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero]
        ring
      calc
        |(∫ p, S_geᶜ.indicator diffFn p ∂cylMeasure R)|
          ≤ ∫ p, |S_geᶜ.indicator diffFn p| ∂cylMeasure R := abs_integral_le_integral_abs
        _ ≤ ∫ p, φ_lt (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R :=
            integral_mono_ae hind_int.abs hnear_rad.1 hae_le
        _ ≤ ∫ w : E3, φ_lt ‖w‖ := hnear_rad.2
        _ = 4 * Real.pi * C₁ * η := heval_lt
    -- 2. Far-region contribution `S_ge = {D ≥ η}`
    have hU_ind_eq :
        S_ge.indicator U3 = fun p : ℝ × Sphere3 R =>
          yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) := by
      ext p
      by_cases hp : p ∈ S_ge
      · have hge : η ≤ cylDist R p.1 (x : E3) (p.2 : E3) := hp
        rw [indicator_of_mem hp]
        dsimp [U3, yukawaCubeCutoff, UKernel]
        simp only [hge, ↓reduceIte]
      · have hn : ¬(η ≤ cylDist R p.1 (x : E3) (p.2 : E3)) := hp
        rw [indicator_of_notMem hp]
        dsimp [yukawaCubeCutoff]
        simp only [hn, ↓reduceIte]
    have hU_ge_int : IntegrableOn U3 S_ge (cylMeasure R) := by
      rw [← integrable_indicator_iff hS_ge_meas, hU_ind_eq]
      exact (integrable_and_integral_cylDist_le_radial hR x
        (measurable_yukawaCubeCutoff η) (fun r _ => yukawaCubeCutoff_nonneg hη0 r)
        (integrable_yukawaCubeCutoff_E3 hη0)).1
    have hE_ge_int : IntegrableOn E13 S_ge (cylMeasure R) := by
      have hsum_on : EqOn E13 (fun p => diffFn p + U3 p) S_ge := fun p _ => by
        dsimp [diffFn]; ring
      exact (hdiff_int.integrableOn.add hU_ge_int).congr_fun hsum_on.symm hS_ge_meas
    have hfar_split :
        (∫ p in S_ge, diffFn p ∂cylMeasure R) =
          ((∫ p in S_ge, E13 p ∂cylMeasure R) - ∫ w : E3, yukawaCubeCutoff η ‖w‖) +
            ((∫ w : E3, yukawaCubeCutoff η ‖w‖) -
              ∫ p : ℝ × Sphere3 R,
                yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R) := by
      have h1 : (∫ p in S_ge, diffFn p ∂cylMeasure R) =
          (∫ p in S_ge, E13 p ∂cylMeasure R) - (∫ p in S_ge, U3 p ∂cylMeasure R) :=
        integral_sub hE_ge_int hU_ge_int
      have h2 : (∫ p in S_ge, U3 p ∂cylMeasure R) =
          ∫ p : ℝ × Sphere3 R,
            yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R := by
        rw [← integral_indicator hS_ge_meas, hU_ind_eq]
      rw [h1, h2]
      ring
    -- 2a. Bound on `∫_{D ≥ η} E13 - ∫_{E3} yukawaCubeCutoff η` via sandwich `[η_-, η_+]`
    let ηm : ℝ := η * Real.sqrt (1 - η / R)
    let ηp : ℝ := η * Real.exp (η / (2 * R))
    have h1η : 0 < 1 - η / R := by
      have : η / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
      linarith
    have hηm_pos : 0 < ηm := mul_pos hη0 (Real.sqrt_pos.mpr h1η)
    have hηm_le_η : ηm ≤ η := by
      dsimp [ηm]
      have hle1 : Real.sqrt (1 - η / R) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [div_pos hη0 hR])
      nlinarith
    have hη_le_ηp : η ≤ ηp := by
      dsimp [ηp]
      have hge1 : 1 ≤ Real.exp (η / (2 * R)) := Real.one_le_exp (by positivity)
      nlinarith
    let kEuc : E3 → ℝ := fun z =>
      (Real.exp (-‖z - (x : E3)‖) / (4 * Real.pi * ‖z - (x : E3)‖)) ^ 3
    have hk_nn : ∀ z : E3, 0 ≤ kEuc z := fun z => by
      dsimp [kEuc]
      by_cases hz : z = (x : E3)
      · subst hz; simp
      · have : 0 < ‖z - (x : E3)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
        positivity
    have hE13_push :
        (∫ p in S_ge, E13 p ∂cylMeasure R) =
          ∫ z in (fun p : ℝ × Sphere3 R => pFactor R p.1 • (p.2 : E3)) '' S_ge, kEuc z := by
      rw [← setIntegral_cylinder_to_euclidean hR hS_ge_meas kEuc]
      refine setIntegral_congr_fun hS_ge_meas fun p hp => ?_
      have hge : η ≤ cylDist R p.1 (x : E3) (p.2 : E3) := hp
      have hD_pos : 0 < cylDist R p.1 (x : E3) (p.2 : E3) := lt_of_lt_of_le hη0 hge
      have hp_pos : 0 < pFactor R p.1 := Real.exp_pos _
      have hxR : ‖(x : E3)‖ = R := mem_sphere_zero_iff_norm.mp x.2
      have hyR : ‖(p.2 : E3)‖ = R := mem_sphere_zero_iff_norm.mp p.2.2
      have hdist : ‖pFactor R p.1 • (p.2 : E3) - (x : E3)‖ =
          Real.sqrt (pFactor R p.1) * cylDist R p.1 (x : E3) (p.2 : E3) := by
        simpa using euclidean_dist_scaled_eq hR zero_le_one p.1 hxR hyR
      dsimp [E13, kEuc]
      rw [pFactor_three_halves_mul_cube, hdist]
      unfold EKernel
      dsimp only
      set D := cylDist R p.1 (x : E3) (p.2 : E3)
      set sp := Real.sqrt (pFactor R p.1)
      have hsp_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
      have hsp_sq : sp ^ 2 = pFactor R p.1 := Real.sq_sqrt hp_pos.le
      have hp3 : (pFactor R p.1) ^ 3 = sp ^ 6 := by rw [← hsp_sq]; ring
      have hneg1 : -1 * sp * D = -(sp * D) := by ring
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      rw [hneg1, mul_pow, div_pow, div_pow, hp3]
      field_simp [hD_pos.ne', hsp_pos.ne', hpi]
    let A_r : ℝ → Set E3 := fun r => {z : E3 | r ≤ ‖z - (x : E3)‖}
    have hA_meas : ∀ r : ℝ, MeasurableSet (A_r r) := fun r =>
      measurableSet_le measurable_const ((continuous_id.sub continuous_const).norm.measurable)
    have hA_int : ∀ r : ℝ, 0 < r → IntegrableOn kEuc (A_r r) (volume : Measure E3) := by
      intro r hr
      rw [← integrable_indicator_iff (hA_meas r)]
      have heq_ind : (A_r r).indicator kEuc = fun z : E3 => yukawaCubeCutoff r ‖z - (x : E3)‖ := by
        ext z; by_cases hz : r ≤ ‖z - (x : E3)‖
        · simp [A_r, kEuc, yukawaCubeCutoff, hz]
        · simp [A_r, yukawaCubeCutoff, hz]
      rw [heq_ind]
      exact (integrable_yukawaCubeCutoff_E3 hr).comp_sub_right (x : E3)
    have hyuk_eq_A : (∫ w : E3, yukawaCubeCutoff η ‖w‖) = ∫ z in A_r η, kEuc z := by
      rw [← integral_sub_right_eq_self (fun w : E3 => yukawaCubeCutoff η ‖w‖) (x : E3),
        ← integral_indicator (hA_meas η)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : η ≤ ‖z - (x : E3)‖ <;> simp [A_r, kEuc, yukawaCubeCutoff, hz]
    let T_η : Set E3 := (fun p : ℝ × Sphere3 R => pFactor R p.1 • (p.2 : E3)) '' S_ge
    have hT_meas : MeasurableSet T_η := by
      have hT_eq : T_η = Subtype.val '' ((cylToNonzero R hR) '' S_ge) := by
        rw [← image_comp]
        exact image_congr fun q _ => (cylToNonzero_coe hR q).symm
      rw [hT_eq]
      exact (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E3)).compl).measurableSet_image.mpr
        ((cylToNonzero R hR).measurableEmbedding.measurableSet_image.mpr hS_ge_meas)
    have hT_sub_Am : T_η ⊆ A_r ηm := by
      rintro _ ⟨p, hp, rfl⟩
      exact (euclidean_sandwich_of_cylDist hR hη0 hηR x p.2).2 hp
    have hAp_sub_T : A_r ηp \ {(0 : E3)} ⊆ T_η := by
      intro z ⟨hz_ge, hz0⟩
      let q : ℝ × Sphere3 R := (cylToNonzero R hR).symm ⟨z, hz0⟩
      have hqz : pFactor R q.1 • (q.2 : E3) = z := by
        rw [← cylToNonzero_coe hR q]
        exact congrArg Subtype.val ((cylToNonzero R hR).apply_symm_apply ⟨z, hz0⟩)
      refine ⟨q, ?_, hqz⟩
      change η ≤ cylDist R q.1 (x : E3) (q.2 : E3)
      apply (euclidean_sandwich_of_cylDist hR hη0 hηR x q.2).1
      rwa [hqz]
    have hint_T_le : (∫ z in T_η, kEuc z) ≤ ∫ z in A_r ηm, kEuc z :=
      integral_mono_measure (Measure.restrict_mono hT_sub_Am le_rfl)
        (Filter.Eventually.of_forall hk_nn) (hA_int ηm hηm_pos)
    have hint_Ap_le_T : (∫ z in A_r ηp, kEuc z) ≤ ∫ z in T_η, kEuc z := by
      have h0_eq : (∫ z in A_r ηp, kEuc z) = ∫ z in A_r ηp \ {(0 : E3)}, kEuc z := by
        refine setIntegral_congr_set ?_
        have hnull : (volume : Measure E3) {(0 : E3)} = 0 := measure_singleton _
        exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hnull)).symm
      rw [h0_eq]
      exact integral_mono_measure (Measure.restrict_mono hAp_sub_T le_rfl)
        (Filter.Eventually.of_forall hk_nn) ((hA_int ηm hηm_pos).mono_set hT_sub_Am)
    have hint_Aη_le : (∫ z in A_r η, kEuc z) ≤ ∫ z in A_r ηm, kEuc z :=
      integral_mono_measure (Measure.restrict_mono (fun _ hz => le_trans hηm_le_η hz) le_rfl)
        (Filter.Eventually.of_forall hk_nn) (hA_int ηm hηm_pos)
    have hint_Ap_le_Aη : (∫ z in A_r ηp, kEuc z) ≤ ∫ z in A_r η, kEuc z :=
      integral_mono_measure (Measure.restrict_mono (fun _ hz => le_trans hη_le_ηp hz) le_rfl)
        (Filter.Eventually.of_forall hk_nn) (hA_int η hη0)
    have hsand_diff :
        |(∫ p in S_ge, E13 p ∂cylMeasure R) - ∫ w : E3, yukawaCubeCutoff η ‖w‖| ≤
          (1 / (16 * Real.pi ^ 2)) * (Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1) := by
      rw [hE13_push, hyuk_eq_A]
      have habs_le :
          |(∫ z in T_η, kEuc z) - (∫ z in A_r η, kEuc z)| ≤
            (∫ z in A_r ηm, kEuc z) - (∫ z in A_r ηp, kEuc z) := by
        rw [abs_le]
        constructor <;> linarith
      refine habs_le.trans ?_
      have hdiff_ind :
          (∫ z in A_r ηm, kEuc z) - (∫ z in A_r ηp, kEuc z) =
            ∫ w : E3, (yukawaCubeCutoff ηm ‖w‖ - yukawaCubeCutoff ηp ‖w‖) := by
        have hm_eq : (∫ z in A_r ηm, kEuc z) = ∫ w : E3, yukawaCubeCutoff ηm ‖w‖ := by
          rw [← integral_sub_right_eq_self (fun w : E3 => yukawaCubeCutoff ηm ‖w‖) (x : E3),
            ← integral_indicator (hA_meas ηm)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : ηm ≤ ‖z - (x : E3)‖ <;> simp [A_r, kEuc, yukawaCubeCutoff, hz]
        have hp_eq : (∫ z in A_r ηp, kEuc z) = ∫ w : E3, yukawaCubeCutoff ηp ‖w‖ := by
          rw [← integral_sub_right_eq_self (fun w : E3 => yukawaCubeCutoff ηp ‖w‖) (x : E3),
            ← integral_indicator (hA_meas ηp)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : ηp ≤ ‖z - (x : E3)‖ <;> simp [A_r, kEuc, yukawaCubeCutoff, hz]
        rw [hm_eq, hp_eq,
          ← integral_sub (integrable_yukawaCubeCutoff_E3 hηm_pos)
            (integrable_yukawaCubeCutoff_E3 (lt_of_lt_of_le hη0 hη_le_ηp))]
      rw [hdiff_ind, integral_radial_E3 (fun r => yukawaCubeCutoff ηm r - yukawaCubeCutoff ηp r)]
      have hmaj_ann : IntegrableOn
          (fun r : ℝ => (Ico ηm ηp).indicator (fun _ => 1 / (64 * Real.pi ^ 3 * ηm)) r)
          (Ioi (0 : ℝ)) := by
        have h1 : Integrable (Ico ηm ηp |>.indicator fun _ : ℝ => 1 / (64 * Real.pi ^ 3 * ηm))
            (volume : Measure ℝ) :=
          (integrable_indicator_iff measurableSet_Ico).mpr
            (integrableOn_const (μ := volume) (s := Ico ηm ηp)
              (C := 1 / (64 * Real.pi ^ 3 * ηm)) (hs := by simp) (hC := eNorm_ne_top))
        exact h1.integrableOn
      have hdiff_rad_int : IntegrableOn
          (fun r : ℝ => r ^ 2 * (yukawaCubeCutoff ηm r - yukawaCubeCutoff ηp r)) (Ioi (0 : ℝ)) :=
        (integrable_radial_E3_iff (fun r => yukawaCubeCutoff ηm r - yukawaCubeCutoff ηp r)).mp
          ((integrable_yukawaCubeCutoff_E3 hηm_pos).sub
            (integrable_yukawaCubeCutoff_E3 (lt_of_lt_of_le hη0 hη_le_ηp)))
      have hrad_le :
          (∫ r in Ioi (0 : ℝ), r ^ 2 * (yukawaCubeCutoff ηm r - yukawaCubeCutoff ηp r)) ≤
            ∫ r in Ioi (0 : ℝ),
              (Ico ηm ηp).indicator (fun _ => 1 / (64 * Real.pi ^ 3 * ηm)) r := by
        refine setIntegral_mono_on hdiff_rad_int hmaj_ann measurableSet_Ioi fun r (hr : 0 < r) => ?_
        dsimp [yukawaCubeCutoff]
        by_cases hm : ηm ≤ r
        · by_cases hp : ηp ≤ r
          · have hn : r ∉ Ico ηm ηp := fun h => not_lt.mpr hp h.2
            simp [hm, hp, hn]
          · have hmem : r ∈ Ico ηm ηp := ⟨hm, not_le.mp hp⟩
            simp only [hm, hp, ↓reduceIte, sub_zero]
            rw [indicator_of_mem hmem]
            have hexp_le1 : Real.exp (-r) ^ 3 ≤ 1 :=
              pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
            have hrew : r ^ 2 * (Real.exp (-r) / (4 * Real.pi * r)) ^ 3 =
                Real.exp (-r) ^ 3 / (64 * Real.pi ^ 3 * r) := by
              rw [div_pow]
              have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
              field_simp [hr.ne', hpi]
              ring
            rw [hrew]
            calc
              Real.exp (-r) ^ 3 / (64 * Real.pi ^ 3 * r)
                ≤ 1 / (64 * Real.pi ^ 3 * r) :=
                  div_le_div_of_nonneg_right hexp_le1 (by positivity)
              _ ≤ 1 / (64 * Real.pi ^ 3 * ηm) :=
                  one_div_le_one_div_of_le (by positivity) (by gcongr)
        · have hp : ¬(ηp ≤ r) := fun h => hm ((hηm_le_η.trans hη_le_ηp).trans h)
          have hn : r ∉ Ico ηm ηp := fun h => hm h.1
          simp [hm, hp, hn]
      have heval_ann :
          (∫ r in Ioi (0 : ℝ),
            (Ico ηm ηp).indicator (fun _ => 1 / (64 * Real.pi ^ 3 * ηm)) r) =
            (ηp - ηm) / (64 * Real.pi ^ 3 * ηm) := by
        have hsub_ioi : Ico ηm ηp ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hηm_pos hr.1
        rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict_of_subset hsub_ioi,
          setIntegral_const, Measure.real, Real.volume_Ico,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hηm_le_η.trans hη_le_ηp)), smul_eq_mul]
        ring
      have hratio : (ηp - ηm) / ηm = Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1 := by
        calc
          (ηp - ηm) / ηm = ηp / ηm - ηm / ηm := sub_div _ _ _
          _ = ηp / ηm - 1 := by rw [div_self hηm_pos.ne']
          _ = Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1 := by
            dsimp [ηp, ηm]
            rw [mul_div_mul_left _ _ hη0.ne']
      calc
        4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * (yukawaCubeCutoff ηm r - yukawaCubeCutoff ηp r)
          ≤ 4 * Real.pi * ((ηp - ηm) / (64 * Real.pi ^ 3 * ηm)) := by
            rw [← heval_ann]
            exact mul_le_mul_of_nonneg_left hrad_le (by positivity)
        _ = (1 / (16 * Real.pi ^ 2)) * ((ηp - ηm) / ηm) := by
            have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
            field_simp [hηm_pos.ne', hpi]
            ring
        _ = (1 / (16 * Real.pi ^ 2)) *
              (Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1) := by rw [hratio]
    -- 2b. Combine all three pieces
    have hyuk_diff := yukawa_cube_cutoff_diff_bounds hR hη0 x
    have hyuk_abs :
        |(∫ w : E3, yukawaCubeCutoff η ‖w‖) -
          ∫ p : ℝ × Sphere3 R,
            yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R| ≤
          1 / (128 * Real.pi ^ 2 * R ^ 2) := by
      rw [abs_of_nonneg hyuk_diff.1]
      exact hyuk_diff.2
    rw [hsplit_int, hfar_split]
    calc
      |(∫ p in S_geᶜ, diffFn p ∂cylMeasure R) +
        (((∫ p in S_ge, E13 p ∂cylMeasure R) - ∫ w : E3, yukawaCubeCutoff η ‖w‖) +
          ((∫ w : E3, yukawaCubeCutoff η ‖w‖) -
            ∫ p : ℝ × Sphere3 R,
              yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R))|
        ≤ |(∫ p in S_geᶜ, diffFn p ∂cylMeasure R)| +
            (|(∫ p in S_ge, E13 p ∂cylMeasure R) - ∫ w : E3, yukawaCubeCutoff η ‖w‖| +
              |(∫ w : E3, yukawaCubeCutoff η ‖w‖) -
                ∫ p : ℝ × Sphere3 R,
                  yukawaCubeCutoff η (cylDist R p.1 (x : E3) (p.2 : E3)) ∂cylMeasure R|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ 4 * Real.pi * C₁ * η +
            ((1 / (16 * Real.pi ^ 2)) * (Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1) +
              1 / (128 * Real.pi ^ 2 * R ^ 2)) :=
          add_le_add hnear_le (add_le_add hsand_diff hyuk_abs)
      _ = 4 * Real.pi * C₁ * η +
            (1 / (16 * Real.pi ^ 2)) * (Real.exp (η / (2 * R)) / Real.sqrt (1 - η / R) - 1) +
            1 / (128 * Real.pi ^ 2 * R ^ 2) := by ring
  -- Send `η_n = R / (2 * (n + 2)) → 0`
  let ηseq : ℕ → ℝ := fun n => R / (2 * ((n : ℝ) + 2))
  have hηseq_t : Tendsto ηseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  have hrhs_t :
      Tendsto (fun n : ℕ =>
        4 * Real.pi * C₁ * ηseq n +
          (1 / (16 * Real.pi ^ 2)) *
            (Real.exp (ηseq n / (2 * R)) / Real.sqrt (1 - ηseq n / R) - 1) +
          1 / (128 * Real.pi ^ 2 * R ^ 2))
        atTop (𝓝 (1 / (128 * Real.pi ^ 2 * R ^ 2))) := by
    have ht1 : Tendsto (fun n : ℕ => 4 * Real.pi * C₁ * ηseq n) atTop (𝓝 0) := by
      have h := hηseq_t.const_mul (4 * Real.pi * C₁)
      rwa [mul_zero] at h
    have ht_div2R : Tendsto (fun n : ℕ => ηseq n / (2 * R)) atTop (𝓝 0) := by
      have h := hηseq_t.div_const (2 * R)
      rwa [zero_div] at h
    have ht_exp : Tendsto (fun n : ℕ => Real.exp (ηseq n / (2 * R))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp ht_div2R
      rw [Real.exp_zero] at h
      exact h
    have ht_divR : Tendsto (fun n : ℕ => ηseq n / R) atTop (𝓝 0) := by
      have h := hηseq_t.div_const R
      rwa [zero_div] at h
    have ht_sub : Tendsto (fun n : ℕ => 1 - ηseq n / R) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ht_divR
      rwa [sub_zero] at h
    have ht_sqrt : Tendsto (fun n : ℕ => Real.sqrt (1 - ηseq n / R)) atTop (𝓝 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp ht_sub
      rw [Real.sqrt_one] at h
      exact h
    have ht_quo : Tendsto
        (fun n : ℕ => Real.exp (ηseq n / (2 * R)) / Real.sqrt (1 - ηseq n / R) - 1)
        atTop (𝓝 0) := by
      have h := (ht_exp.div ht_sqrt one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [div_one, sub_self] at h
    have ht2 : Tendsto (fun n : ℕ => (1 / (16 * Real.pi ^ 2)) *
        (Real.exp (ηseq n / (2 * R)) / Real.sqrt (1 - ηseq n / R) - 1)) atTop (𝓝 0) := by
      have h := ht_quo.const_mul (1 / (16 * Real.pi ^ 2))
      rwa [mul_zero] at h
    have hsum := (ht1.add ht2).add
      (tendsto_const_nhds (x := 1 / (128 * Real.pi ^ 2 * R ^ 2)))
    rwa [add_zero, zero_add] at hsum
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_t fun n => ?_
  have hn_pos : 0 < ηseq n := by dsimp [ηseq]; positivity
  have hn_le : ηseq n ≤ R / 2 := by
    dsimp [ηseq]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  exact hbound_eta (ηseq n) hn_pos hn_le

structure CylinderGreenKernel (R : ℝ) where
  /-- Green kernel `C(p, q)` on `(ℝ × S_R^2) × (ℝ × S_R^2)`. -/
  kernel : (ℝ × Sphere3 R) → (ℝ × Sphere3 R) → ℝ
  /-- Row measurability of `C(p, ·)`. -/
  row_measurable : ∀ p, Measurable (kernel p)
  /-- Symmetry `C(p, q) = C(q, p)`. -/
  symm : ∀ p q, kernel p q = kernel q p
  /-- `O(3)` rotation invariance on `ℝ × S_R^2`. -/
  rot_invariant : ∀ (L : E3 ≃ₗᵢ[ℝ] E3) (p q : ℝ × Sphere3 R),
    kernel (p.1, linearIsometrySphereEquiv R L p.2)
      (q.1, linearIsometrySphereEquiv R L q.2) = kernel p q

  row_sq_integrable : ∀ p, Integrable (fun q => (kernel p q) ^ 2) (cylMeasure R)
  row_sq_integral_le : ∀ p,
    (∫ q, (kernel p q) ^ 2 ∂cylMeasure R) ≤
      (1 / (16 * Real.pi * R ^ 2)) *
        ∑' j : ℕ,
          (2 * (j : ℝ) + 1) / (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) ^ ((3 : ℝ) / 2)

  row_l2_continuous : ∀ p,
    Tendsto (fun p' => ∫ q, (kernel p' q - kernel p q) ^ 2 ∂cylMeasure R) (𝓝 p) (𝓝 0)

  ukernel_sub_eq_resolvent_ferror : ∀ (x : Sphere3 R) (p : ℝ × Sphere3 R),
    p ≠ (0, x) →
      UKernel R p.1 (x : E3) (p.2 : E3) - kernel (0, x) p =
        ∫ q, kernel p q * FError R q.1 (x : E3) (q.2 : E3) ∂cylMeasure R

/-- Diagonal finite part `B_R(a)` at base point `(0, x)` via the continuous resolvent extension. -/
def cylDiagFinitePart (R : ℝ) (C : CylinderGreenKernel R) (x : Sphere3 R) (a : ℝ) : ℝ :=
  (∫ q, C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3) ∂cylMeasure R) +
    (1 - a) / (4 * Real.pi)

/-- Cubic finite part `J_R(a) = ∫ (p^{3/2} E_a^3 - C^3) dτ dσ_R(y)` at base point `(0, x)`. -/
def cylCubicFinitePart (R : ℝ) (C : CylinderGreenKernel R) (x : Sphere3 R) (a : ℝ) : ℝ :=
  ∫ p : ℝ × Sphere3 R,
    ((pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
      (C.kernel (0, x) p) ^ 3) ∂cylMeasure R

/-- Uniform `L^∞` bound `|U - C| ≤ 1 / (2 π R^2)` away from `(0, x)` for `R ≥ 1`. -/
theorem abs_ukernel_sub_green_le {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x : Sphere3 R) (p : ℝ × Sphere3 R) (hp : p ≠ (0, x)) :
    |UKernel R p.1 (x : E3) (p.2 : E3) - C.kernel (0, x) p| ≤ 1 / (2 * Real.pi * R ^ 2) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [C.ukernel_sub_eq_resolvent_ferror x p hp]
  have hrow_le : (∫ q, (C.kernel p q) ^ 2 ∂cylMeasure R) ≤ (1 / (2 * Real.sqrt Real.pi)) ^ 2 := by
    have h1 := (C.row_sq_integral_le p).trans (resolvent_row_spectral_tsum_le hR)
    have h2 : (1 / (2 * Real.sqrt Real.pi)) ^ 2 = 1 / (4 * Real.pi) := by
      rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rwa [h2]
  have hF_prop := ferror_sq_integrable_and_le hRpos x
  have hF_le : (∫ q, FError R q.1 (x : E3) (q.2 : E3) ^ 2 ∂cylMeasure R) ≤
      (1 / (Real.sqrt Real.pi * R ^ 2)) ^ 2 := by
    have h2 : (1 / (Real.sqrt Real.pi * R ^ 2)) ^ 2 = 1 / (Real.pi * R ^ 4) := by
      rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [h2]; exact hF_prop.2
  have hmF : Measurable fun q : ℝ × Sphere3 R => FError R q.1 (x : E3) (q.2 : E3) := by
    have hm1 : Measurable fun q : ℝ × Sphere3 R => cylDist R q.1 (x : E3) (q.2 : E3) := by
      unfold cylDist cylDistSq
      exact Real.continuous_sqrt.measurable.comp
        ((by fun_prop : Measurable fun q : ℝ × Sphere3 R =>
          4 * R ^ 2 * Real.sinh (q.1 / (2 * R)) ^ 2).add
          (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.pow 2).measurable))
    have hm2 : Measurable fun q : ℝ × Sphere3 R => inner ℝ (x : E3) (q.2 : E3) / R ^ 2 :=
      (((Continuous.inner continuous_const
        (continuous_subtypeVal.comp continuous_snd)).div_const (R ^ 2)).measurable)
    have hmU : Measurable fun q : ℝ × Sphere3 R => UKernel R q.1 (x : E3) (q.2 : E3) := by
      unfold UKernel
      exact ((Real.continuous_exp.comp continuous_neg).measurable.comp hm1).div
        (hm1.const_mul (4 * Real.pi))
    have hmA : Measurable fun q : ℝ × Sphere3 R =>
        AFactor R q.1 (inner ℝ (x : E3) (q.2 : E3) / R ^ 2) := by
      unfold AFactor
      exact ((by fun_prop : Measurable fun q : ℝ × Sphere3 R => Real.cosh (q.1 / R)).add hm2).div_const 2
    unfold FError
    exact ((measurable_const.sub hmA).sub ((hm1.const_add 1).div_const (4 * R ^ 2))).mul hmU
  have hcs := integrable_and_abs_integral_mul_le_of_sq_le
    (by positivity : 0 < 1 / (2 * Real.sqrt Real.pi))
    (by positivity : 0 < 1 / (Real.sqrt Real.pi * R ^ 2))
    (C.row_measurable p).aestronglyMeasurable hmF.aestronglyMeasurable
    (C.row_sq_integrable p) hF_prop.1 hrow_le hF_le
  refine hcs.2.trans_eq ?_
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hRpos.ne', hpi, hspi]
  nlinarith [hsq]

theorem integrable_and_integral_abs_ukernel_cube_sub_green_cube_le {R : ℝ} (hR : 1 ≤ R)
    (C : CylinderGreenKernel R) (x : Sphere3 R) :
    Integrable (fun p : ℝ × Sphere3 R =>
        UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3) (cylMeasure R) ∧
      (∫ p : ℝ × Sphere3 R,
          |UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3| ∂cylMeasure R) ≤
        9 / (32 * Real.pi ^ 2 * R ^ 2) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hU2 := ukernel_sq_integrable_and_le hRpos x
  have hC2_int := C.row_sq_integrable (0, x)
  have hC2_le : (∫ p, (C.kernel (0, x) p) ^ 2 ∂cylMeasure R) ≤ 1 / (4 * Real.pi) :=
    (C.row_sq_integral_le (0, x)).trans (resolvent_row_spectral_tsum_le hR)
  let maj : ℝ × Sphere3 R → ℝ := fun p =>
    (3 / (4 * Real.pi * R ^ 2)) *
      (UKernel R p.1 (x : E3) (p.2 : E3) ^ 2 + (C.kernel (0, x) p) ^ 2)
  have hmaj_int : Integrable maj (cylMeasure R) :=
    (hU2.1.add hC2_int).const_mul (3 / (4 * Real.pi * R ^ 2))
  have hae_le : ∀ᵐ p ∂cylMeasure R,
      |UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3| ≤ maj p := by
    have hae_ne : ∀ᵐ p ∂cylMeasure R, p ≠ (0, x) := by
      rw [ae_iff]
      simpa using cylMeasure_singleton_zero_point x
    filter_upwards [hae_ne] with p hp
    set u := UKernel R p.1 (x : E3) (p.2 : E3)
    set c := C.kernel (0, x) p
    have huc : |u - c| ≤ 1 / (2 * Real.pi * R ^ 2) := abs_ukernel_sub_green_le hR C x p hp
    have hquad : |u ^ 2 + u * c + c ^ 2| ≤ (3 / 2) * (u ^ 2 + c ^ 2) := by
      have h1 : 0 ≤ u ^ 2 + u * c + c ^ 2 := by nlinarith [sq_nonneg (u + c / 2), sq_nonneg c]
      rw [abs_of_nonneg h1]
      nlinarith [sq_nonneg (u - c)]
    have hfac : u ^ 3 - c ^ 3 = (u - c) * (u ^ 2 + u * c + c ^ 2) := by ring
    rw [hfac, abs_mul]
    calc
      |u - c| * |u ^ 2 + u * c + c ^ 2|
        ≤ (1 / (2 * Real.pi * R ^ 2)) * ((3 / 2) * (u ^ 2 + c ^ 2)) :=
          mul_le_mul huc hquad (abs_nonneg _) (by positivity)
      _ = maj p := by dsimp [maj, u, c]; ring
  have hmD : Measurable fun p : ℝ × Sphere3 R => cylDist R p.1 (x : E3) (p.2 : E3) := by
    unfold cylDist cylDistSq
    exact Real.continuous_sqrt.measurable.comp
      ((by fun_prop : Measurable fun p : ℝ × Sphere3 R =>
        4 * R ^ 2 * Real.sinh (p.1 / (2 * R)) ^ 2).add
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.pow 2).measurable))
  have hmU : Measurable fun p : ℝ × Sphere3 R => UKernel R p.1 (x : E3) (p.2 : E3) := by
    unfold UKernel
    exact ((Real.continuous_exp.comp continuous_neg).measurable.comp hmD).div
      (hmD.const_mul (4 * Real.pi))
  have hm_diff : Measurable fun p : ℝ × Sphere3 R =>
      UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3 :=
    (hmU.pow_const 3).sub ((C.row_measurable (0, x)).pow_const 3)
  have hint : Integrable (fun p : ℝ × Sphere3 R =>
      UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3) (cylMeasure R) :=
    Integrable.mono' hmaj_int hm_diff.aestronglyMeasurable hae_le
  refine ⟨hint, ?_⟩
  calc
    (∫ p : ℝ × Sphere3 R,
        |UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3| ∂cylMeasure R)
      ≤ ∫ p : ℝ × Sphere3 R, maj p ∂cylMeasure R :=
        integral_mono_ae hint.abs hmaj_int hae_le
    _ = (3 / (4 * Real.pi * R ^ 2)) *
          ((∫ p, UKernel R p.1 (x : E3) (p.2 : E3) ^ 2 ∂cylMeasure R) +
            (∫ p, (C.kernel (0, x) p) ^ 2 ∂cylMeasure R)) := by
        dsimp [maj]
        rw [integral_const_mul, integral_add hU2.1 hC2_int]
    _ ≤ (3 / (4 * Real.pi * R ^ 2)) * (1 / (8 * Real.pi) + 1 / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (add_le_add hU2.2 hC2_le) (by positivity)
    _ = 9 / (32 * Real.pi ^ 2 * R ^ 2) := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hRpos.ne', hpi]
        ring

theorem measurable_ferror_cyl {R : ℝ} (x : Sphere3 R) :
    Measurable fun q : ℝ × Sphere3 R => FError R q.1 (x : E3) (q.2 : E3) := by
  have hm1 : Measurable fun q : ℝ × Sphere3 R => cylDist R q.1 (x : E3) (q.2 : E3) := by
    unfold cylDist cylDistSq
    exact Real.continuous_sqrt.measurable.comp
      ((by fun_prop : Measurable fun q : ℝ × Sphere3 R =>
        4 * R ^ 2 * Real.sinh (q.1 / (2 * R)) ^ 2).add
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).norm.pow 2).measurable))
  have hm2 : Measurable fun q : ℝ × Sphere3 R => inner ℝ (x : E3) (q.2 : E3) / R ^ 2 :=
    (((Continuous.inner continuous_const
      (continuous_subtypeVal.comp continuous_snd)).div_const (R ^ 2)).measurable)
  have hmU : Measurable fun q : ℝ × Sphere3 R => UKernel R q.1 (x : E3) (q.2 : E3) := by
    unfold UKernel
    exact ((Real.continuous_exp.comp continuous_neg).measurable.comp hm1).div
      (hm1.const_mul (4 * Real.pi))
  have hmA : Measurable fun q : ℝ × Sphere3 R =>
      AFactor R q.1 (inner ℝ (x : E3) (q.2 : E3) / R ^ 2) := by
    unfold AFactor
    exact ((by fun_prop : Measurable fun q : ℝ × Sphere3 R => Real.cosh (q.1 / R)).add hm2).div_const 2
  unfold FError
  exact ((measurable_const.sub hmA).sub ((hm1.const_add 1).div_const (4 * R ^ 2))).mul hmU

theorem tendsto_ukernel_sub_green_diagonal {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x : Sphere3 R) :
    Tendsto (fun p : ℝ × Sphere3 R => UKernel R p.1 (x : E3) (p.2 : E3) - C.kernel (0, x) p)
      (𝓝[≠] ((0 : ℝ), x))
      (𝓝 (∫ q, C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3) ∂cylMeasure R)) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hF_prop := ferror_sq_integrable_and_le hRpos x
  have hcont_res :
      Tendsto (fun p : ℝ × Sphere3 R =>
        ∫ q, C.kernel p q * FError R q.1 (x : E3) (q.2 : E3) ∂cylMeasure R)
        (𝓝 ((0 : ℝ), x))
        (𝓝 (∫ q, C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3) ∂cylMeasure R)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B2 : ℝ := 1 / (Real.pi * R ^ 4)
    have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
    let δ : ℝ := ε / (2 * B2)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hl2 := Metric.tendsto_nhds.mp (C.row_l2_continuous (0, x)) (δ * ε) (mul_pos hδ_pos hε)
    filter_upwards [hl2] with p hp_dist
    rw [Real.dist_eq]
    have h1_bound : 1 / (4 * Real.pi) ≤ (1 : ℝ) ^ 2 := by
      rw [one_pow, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hp_int : Integrable (fun q => C.kernel p q * FError R q.1 (x : E3) (q.2 : E3))
        (cylMeasure R) :=
      (integrable_and_abs_integral_mul_le_of_sq_le zero_lt_one (Real.sqrt_pos.mpr hB2_pos)
        (C.row_measurable p).aestronglyMeasurable (measurable_ferror_cyl x).aestronglyMeasurable
        (C.row_sq_integrable p) hF_prop.1
        ((C.row_sq_integral_le p).trans ((resolvent_row_spectral_tsum_le hR).trans h1_bound))
        (hF_prop.2.trans_eq (Real.sq_sqrt hB2_pos.le).symm)).1
    have h0_int : Integrable (fun q => C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3))
        (cylMeasure R) :=
      (integrable_and_abs_integral_mul_le_of_sq_le zero_lt_one (Real.sqrt_pos.mpr hB2_pos)
        (C.row_measurable (0, x)).aestronglyMeasurable (measurable_ferror_cyl x).aestronglyMeasurable
        (C.row_sq_integrable (0, x)) hF_prop.1
        ((C.row_sq_integral_le (0, x)).trans ((resolvent_row_spectral_tsum_le hR).trans h1_bound))
        (hF_prop.2.trans_eq (Real.sq_sqrt hB2_pos.le).symm)).1
    rw [← integral_sub hp_int h0_int]
    have hdiff_sq_int : Integrable (fun q => (C.kernel p q - C.kernel (0, x) q) ^ 2)
        (cylMeasure R) := by
      have h2 : ∀ q, (C.kernel p q - C.kernel (0, x) q) ^ 2 ≤
          2 * ((C.kernel p q) ^ 2 + (C.kernel (0, x) q) ^ 2) := fun q => by
        nlinarith [sq_nonneg (C.kernel p q + C.kernel (0, x) q)]
      refine Integrable.mono' (((C.row_sq_integrable p).add (C.row_sq_integrable (0, x))).const_mul 2)
        (((C.row_measurable p).sub (C.row_measurable (0, x))).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h2 q)
    have hpt : ∀ q, |C.kernel p q * FError R q.1 (x : E3) (q.2 : E3) -
          C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3)| ≤
        (1 / (2 * δ)) * (C.kernel p q - C.kernel (0, x) q) ^ 2 +
          (δ / 2) * FError R q.1 (x : E3) (q.2 : E3) ^ 2 := by
      intro q
      set d := C.kernel p q - C.kernel (0, x) q
      set f := FError R q.1 (x : E3) (q.2 : E3)
      have hrew : C.kernel p q * f - C.kernel (0, x) q * f = d * f := by dsimp [d]; ring
      rw [hrew, abs_mul]
      have hsq : 0 ≤ (|d| - δ * |f|) ^ 2 := sq_nonneg _
      have hmul : (|d| * |f|) * (2 * δ) ≤
          ((1 / (2 * δ)) * d ^ 2 + (δ / 2) * f ^ 2) * (2 * δ) := by
        have hr : ((1 / (2 * δ)) * d ^ 2 + (δ / 2) * f ^ 2) * (2 * δ) =
            |d| ^ 2 + δ ^ 2 * |f| ^ 2 := by
          rw [sq_abs d, sq_abs f]
          field_simp [hδ_pos.ne']
        rw [hr]
        nlinarith [hsq]
      exact le_of_mul_le_mul_right hmul (by positivity : 0 < 2 * δ)
    have hmaj_amgm : Integrable (fun q =>
        (1 / (2 * δ)) * (C.kernel p q - C.kernel (0, x) q) ^ 2 +
          (δ / 2) * FError R q.1 (x : E3) (q.2 : E3) ^ 2) (cylMeasure R) :=
      (hdiff_sq_int.const_mul _).add (hF_prop.1.const_mul _)
    have hl2_lt : (∫ q, (C.kernel p q - C.kernel (0, x) q) ^ 2 ∂cylMeasure R) < δ * ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hp_dist
      exact hp_dist
    calc
      |∫ q, (C.kernel p q * FError R q.1 (x : E3) (q.2 : E3) -
          C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3)) ∂cylMeasure R|
        ≤ ∫ q, |C.kernel p q * FError R q.1 (x : E3) (q.2 : E3) -
            C.kernel (0, x) q * FError R q.1 (x : E3) (q.2 : E3)| ∂cylMeasure R :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q, ((1 / (2 * δ)) * (C.kernel p q - C.kernel (0, x) q) ^ 2 +
            (δ / 2) * FError R q.1 (x : E3) (q.2 : E3) ^ 2) ∂cylMeasure R :=
          integral_mono (hp_int.sub h0_int).abs hmaj_amgm hpt
      _ = (1 / (2 * δ)) * (∫ q, (C.kernel p q - C.kernel (0, x) q) ^ 2 ∂cylMeasure R) +
            (δ / 2) * (∫ q, FError R q.1 (x : E3) (q.2 : E3) ^ 2 ∂cylMeasure R) := by
          rw [integral_add (hdiff_sq_int.const_mul _) (hF_prop.1.const_mul _),
            integral_const_mul, integral_const_mul]
      _ < (1 / (2 * δ)) * (δ * ε) + (δ / 2) * B2 := by
          refine add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hl2_lt (by positivity))
            (mul_le_mul_of_nonneg_left hF_prop.2 (by positivity))
      _ = (3 / 4) * ε := by
          dsimp [δ]
          field_simp [hδ_pos.ne', hB2_pos.ne', hε.ne']
          ring
      _ < ε := by linarith
  refine (hcont_res.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (C.ukernel_sub_eq_resolvent_ferror x p hp).symm

theorem fp_main_diag_tendsto {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x : Sphere3 R) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ × Sphere3 R =>
        EKernel R a p.1 (x : E3) (p.2 : E3) - C.kernel (0, x) p)
      (𝓝[≠] ((0 : ℝ), x)) (𝓝 (cylDiagFinitePart R C x a)) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let emb : ℝ × Sphere3 R → ℝ × E3 := fun p => (p.1, (p.2 : E3))
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have ht_emb : Tendsto emb (𝓝[≠] ((0 : ℝ), x)) (𝓝[≠] ((0 : ℝ), (x : E3))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within emb
      ((hemb_cont.tendsto ((0 : ℝ), x)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    intro h
    rw [mem_singleton_iff] at h
    have h1 : p.1 = 0 := congrArg Prod.fst h
    have h2 : p.2 = x := Subtype.ext (congrArg Prod.snd h)
    exact hp (Prod.ext h1 h2)
  have hEU0 := (tendsto_EKernel_sub_UKernel_diagonal hRpos ha.le (x : E3)).comp ht_emb
  have hEU : Tendsto (fun p : ℝ × Sphere3 R =>
      EKernel R a p.1 (x : E3) (p.2 : E3) - UKernel R p.1 (x : E3) (p.2 : E3))
      (𝓝[≠] ((0 : ℝ), x)) (𝓝 ((1 - a) / (4 * Real.pi))) :=
    hEU0.congr fun _ => rfl
  have hsum := (tendsto_ukernel_sub_green_diagonal hR C x).add hEU
  unfold cylDiagFinitePart
  exact hsum.congr fun _ => by ring

theorem fp_main_cubic_integrable {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x : Sphere3 R) {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × Sphere3 R =>
      (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
        (C.kernel (0, x) p) ^ 3) (cylMeasure R) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h1 := integrable_ekernel_cube_sub_ukernel_cube hRpos ha x
  have h2 := (integrable_and_integral_abs_ukernel_cube_sub_green_cube_le hR C x).1
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Pi.add_apply]
  ring

theorem fp_main_basepoint_indep {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x x' : Sphere3 R) (a : ℝ) :
    cylDiagFinitePart R C x a = cylDiagFinitePart R C x' a ∧
      cylCubicFinitePart R C x a = cylCubicFinitePart R C x' a := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hx_eq : ‖(x : E3)‖ = ‖(x' : E3)‖ := by
    rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp x'.2]
  let L : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((x : E3) - (x' : E3)))ᗮ.reflection
  have hLx : L (x : E3) = (x' : E3) := Submodule.reflection_sub hx_eq
  have hLx_sph : linearIsometrySphereEquiv R L x = x' := Subtype.ext hLx
  let Φ : ℝ × Sphere3 R → ℝ × Sphere3 R := Prod.map id (linearIsometrySphereEquiv R L)
  have hmp_Φ : MeasurePreserving Φ (cylMeasure R) (cylMeasure R) :=
    (MeasurePreserving.id volume).prod (measurePreserving_sphereEquiv hRpos L)
  have hΦ_emb : MeasurableEmbedding Φ :=
    ((Homeomorph.refl ℝ).prodCongr (linearIsometrySphereEquiv R L)).measurableEmbedding
  have hD_rot : ∀ q : ℝ × Sphere3 R,
      cylDist R q.1 (x' : E3) (linearIsometrySphereEquiv R L q.2 : E3) =
        cylDist R q.1 (x : E3) (q.2 : E3) := by
    intro q
    dsimp [linearIsometrySphereEquiv, cylDist, cylDistSq]
    rw [← hLx, ← map_sub, L.norm_map]
  have hC_rot : ∀ q : ℝ × Sphere3 R, C.kernel (0, x') (Φ q) = C.kernel (0, x) q := by
    intro q
    rw [← hLx_sph]
    exact C.rot_invariant L (0, x) q
  constructor
  · unfold cylDiagFinitePart
    congr 1
    have hF_rot : ∀ q : ℝ × Sphere3 R,
        FError R (Φ q).1 (x' : E3) ((Φ q).2 : E3) = FError R q.1 (x : E3) (q.2 : E3) := by
      intro q
      have hinner : inner ℝ (x' : E3) ((Φ q).2 : E3) = inner ℝ (x : E3) (q.2 : E3) := by
        dsimp [Φ, linearIsometrySphereEquiv]
        rw [← hLx, L.inner_map_map]
      have hU : UKernel R (Φ q).1 (x' : E3) ((Φ q).2 : E3) = UKernel R q.1 (x : E3) (q.2 : E3) := by
        unfold UKernel; dsimp [Φ]; rw [hD_rot q]
      unfold FError
      rw [hU, hinner]
      dsimp [Φ]
      rw [hD_rot q]
    symm
    rw [← hmp_Φ.integral_comp hΦ_emb
      (fun q => C.kernel (0, x') q * FError R q.1 (x' : E3) (q.2 : E3))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only [Function.comp_apply]
    rw [hC_rot q, hF_rot q]
  · unfold cylCubicFinitePart
    symm
    rw [← hmp_Φ.integral_comp hΦ_emb
      (fun p => (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x' : E3) (p.2 : E3) ^ 3 -
        (C.kernel (0, x') p) ^ 3)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only [Function.comp_apply]
    have hE_rot : EKernel R a (Φ q).1 (x' : E3) ((Φ q).2 : E3) =
        EKernel R a q.1 (x : E3) (q.2 : E3) := by
      unfold EKernel; dsimp [Φ]; rw [hD_rot q]
    rw [hE_rot, hC_rot q]
    rfl

theorem fp_main_cubic_shift {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x : Sphere3 R) {a : ℝ} (ha : 0 < a) :
    cylCubicFinitePart R C x a =
      cylCubicFinitePart R C x 1 - Real.log a / (16 * Real.pi ^ 2) := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hint_a := fp_main_cubic_integrable hR C x ha
  have hint_1 := fp_main_cubic_integrable hR C x zero_lt_one
  suffices hdiff : cylCubicFinitePart R C x a - cylCubicFinitePart R C x 1 =
      -Real.log a / (16 * Real.pi ^ 2) by
    rw [neg_div] at hdiff
    linarith
  unfold cylCubicFinitePart
  rw [← integral_sub hint_a hint_1,
    ← integral_euclidean_yukawa_cube_diff ha (x : E3),
    ← integral_cylinder_to_euclidean hRpos
      (fun z : E3 =>
        (Real.exp (-3 * a * ‖z - (x : E3)‖) - Real.exp (-3 * ‖z - (x : E3)‖)) /
          (4 * Real.pi * ‖z - (x : E3)‖) ^ 3)]
  refine integral_congr_ae ?_
  filter_upwards [cylDist_pos_ae hRpos x] with p hD_pos
  have hp_pos : 0 < pFactor R p.1 := Real.exp_pos _
  have hxR : ‖(x : E3)‖ = R := mem_sphere_zero_iff_norm.mp x.2
  have hyR : ‖(p.2 : E3)‖ = R := mem_sphere_zero_iff_norm.mp p.2.2
  have hdist : ‖pFactor R p.1 • (p.2 : E3) - (x : E3)‖ =
      Real.sqrt (pFactor R p.1) * cylDist R p.1 (x : E3) (p.2 : E3) := by
    simpa using euclidean_dist_scaled_eq hRpos zero_le_one p.1 hxR hyR
  have hcancel_C :
      ((pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
        (C.kernel (0, x) p) ^ 3) -
      ((pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R 1 p.1 (x : E3) (p.2 : E3) ^ 3 -
        (C.kernel (0, x) p) ^ 3) =
      (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
        (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R 1 p.1 (x : E3) (p.2 : E3) ^ 3 := by
    ring
  rw [hcancel_C, pFactor_three_halves_mul_cube, pFactor_three_halves_mul_cube, hdist]
  unfold EKernel
  dsimp only
  set D := cylDist R p.1 (x : E3) (p.2 : E3)
  set sp := Real.sqrt (pFactor R p.1)
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
  have hsp_sq : sp ^ 2 = pFactor R p.1 := Real.sq_sqrt hp_pos.le
  have hp3 : (pFactor R p.1) ^ 3 = sp ^ 6 := by rw [← hsp_sq]; ring
  have hexp_a : Real.exp (-a * sp * D) ^ 3 = Real.exp (-3 * a * (sp * D)) := by
    have : (-a * sp * D) + (-a * sp * D) + (-a * sp * D) = -3 * a * (sp * D) := by ring
    rw [pow_succ, pow_succ, pow_one, ← Real.exp_add, ← Real.exp_add, this]
  have hexp_1 : Real.exp (-1 * sp * D) ^ 3 = Real.exp (-3 * (sp * D)) := by
    have : (-1 * sp * D) + (-1 * sp * D) + (-1 * sp * D) = -3 * (sp * D) := by ring
    rw [pow_succ, pow_succ, pow_one, ← Real.exp_add, ← Real.exp_add, this]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  rw [mul_pow, mul_pow, div_pow, div_pow, hexp_a, hexp_1, hp3]
  field_simp [hD_pos.ne', hsp_pos.ne', hpi]

theorem fp_main_curvature_bound {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R)
    (x : Sphere3 R) :
    |cylDiagFinitePart R C x 1| + |cylCubicFinitePart R C x 1| ≤
      (1 / (2 * Real.pi) + 37 / (128 * Real.pi ^ 2)) / R ^ 2 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hB1_le : |cylDiagFinitePart R C x 1| ≤ 1 / (2 * Real.pi * R ^ 2) := by
    have hrow_le : (∫ q, (C.kernel (0, x) q) ^ 2 ∂cylMeasure R) ≤
        (1 / (2 * Real.sqrt Real.pi)) ^ 2 := by
      have h1 := (C.row_sq_integral_le (0, x)).trans (resolvent_row_spectral_tsum_le hR)
      have h2 : (1 / (2 * Real.sqrt Real.pi)) ^ 2 = 1 / (4 * Real.pi) := by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
      rwa [h2]
    have hF_prop := ferror_sq_integrable_and_le hRpos x
    have hF_le : (∫ q, FError R q.1 (x : E3) (q.2 : E3) ^ 2 ∂cylMeasure R) ≤
        (1 / (Real.sqrt Real.pi * R ^ 2)) ^ 2 := by
      have h2 : (1 / (Real.sqrt Real.pi * R ^ 2)) ^ 2 = 1 / (Real.pi * R ^ 4) := by
        rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
      rw [h2]; exact hF_prop.2
    have hcs := integrable_and_abs_integral_mul_le_of_sq_le
      (by positivity : 0 < 1 / (2 * Real.sqrt Real.pi))
      (by positivity : 0 < 1 / (Real.sqrt Real.pi * R ^ 2))
      (C.row_measurable (0, x)).aestronglyMeasurable (measurable_ferror_cyl x).aestronglyMeasurable
      (C.row_sq_integrable (0, x)) hF_prop.1 hrow_le hF_le
    unfold cylDiagFinitePart
    rw [sub_self, zero_div, add_zero]
    refine hcs.2.trans_eq ?_
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hRpos.ne', hpi, hspi]
    nlinarith [hsq]
  have hJ1_le : |cylCubicFinitePart R C x 1| ≤ 37 / (128 * Real.pi ^ 2 * R ^ 2) := by
    have h1 := integrable_ekernel_cube_sub_ukernel_cube hRpos zero_lt_one x
    have h2 := integrable_and_integral_abs_ukernel_cube_sub_green_cube_le hR C x
    have hsplit : cylCubicFinitePart R C x 1 =
        (∫ p, ((pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R 1 p.1 (x : E3) (p.2 : E3) ^ 3 -
          UKernel R p.1 (x : E3) (p.2 : E3) ^ 3) ∂cylMeasure R) +
        (∫ p, (UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3) ∂cylMeasure R) := by
      unfold cylCubicFinitePart
      rw [← integral_add h1 h2.1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
    rw [hsplit]
    have hb1 := abs_integral_ekernel_one_cube_sub_ukernel_cube_le hRpos x
    have hb2 : |(∫ p, (UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 -
        (C.kernel (0, x) p) ^ 3) ∂cylMeasure R)| ≤ 9 / (32 * Real.pi ^ 2 * R ^ 2) :=
      abs_integral_le_integral_abs.trans h2.2
    calc
      |(∫ p, ((pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R 1 p.1 (x : E3) (p.2 : E3) ^ 3 -
          UKernel R p.1 (x : E3) (p.2 : E3) ^ 3) ∂cylMeasure R) +
        (∫ p, (UKernel R p.1 (x : E3) (p.2 : E3) ^ 3 - (C.kernel (0, x) p) ^ 3) ∂cylMeasure R)|
        ≤ 1 / (128 * Real.pi ^ 2 * R ^ 2) + 9 / (32 * Real.pi ^ 2 * R ^ 2) :=
          (abs_add_le _ _).trans (add_le_add hb1 hb2)
      _ = 37 / (128 * Real.pi ^ 2 * R ^ 2) := by
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp [hRpos.ne', hpi]
          ring
  calc
    |cylDiagFinitePart R C x 1| + |cylCubicFinitePart R C x 1|
      ≤ 1 / (2 * Real.pi * R ^ 2) + 37 / (128 * Real.pi ^ 2 * R ^ 2) :=
        add_le_add hB1_le hJ1_le
    _ = (1 / (2 * Real.pi) + 37 / (128 * Real.pi ^ 2)) / R ^ 2 := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp [hRpos.ne', hpi]

/-- **Lemma `fp:main`** (Section 10 of the paper):
Existence of the diagonal finite part `B_R(a)` and absolute integrability of the cubic finite part
`J_R(a)` on `ℝ × S_R^2`, independence of the base point `x ∈ S_R^2`, exact scaling laws
`B_R(a) = B_R(1) + (1 - a) / (4 π)` and `J_R(a) = J_R(1) - log a / (16 π^2)`, and uniform
curvature decay `|B_R(1)| + |J_R(1)| ≤ c R^{-2}` for `R ≥ 1` with explicit absolute constant `c`. -/
theorem fp_main {R : ℝ} (hR : 1 ≤ R) (C : CylinderGreenKernel R) :
    let c_abs : ℝ := 1 / (2 * Real.pi) + 37 / (128 * Real.pi ^ 2)
    (∀ (x : Sphere3 R) (a : ℝ), 0 < a →
      Tendsto (fun p : ℝ × Sphere3 R =>
          EKernel R a p.1 (x : E3) (p.2 : E3) - C.kernel (0, x) p)
        (𝓝[≠] ((0 : ℝ), x)) (𝓝 (cylDiagFinitePart R C x a))) ∧
    (∀ (x : Sphere3 R) (a : ℝ), 0 < a →
      Integrable (fun p : ℝ × Sphere3 R =>
          (pFactor R p.1) ^ ((3 : ℝ) / 2) * EKernel R a p.1 (x : E3) (p.2 : E3) ^ 3 -
            (C.kernel (0, x) p) ^ 3) (cylMeasure R)) ∧
    (∀ (x x' : Sphere3 R) (a : ℝ),
      cylDiagFinitePart R C x a = cylDiagFinitePart R C x' a ∧
        cylCubicFinitePart R C x a = cylCubicFinitePart R C x' a) ∧
    (∀ (x : Sphere3 R) (a : ℝ),
      cylDiagFinitePart R C x a = cylDiagFinitePart R C x 1 + (1 - a) / (4 * Real.pi)) ∧
    (∀ (x : Sphere3 R) (a : ℝ), 0 < a →
      cylCubicFinitePart R C x a =
        cylCubicFinitePart R C x 1 - Real.log a / (16 * Real.pi ^ 2)) ∧
    (∀ x : Sphere3 R,
      |cylDiagFinitePart R C x 1| + |cylCubicFinitePart R C x 1| ≤ c_abs / R ^ 2) :=
  ⟨fun x _ ha => fp_main_diag_tendsto hR C x ha,
   fun x _ ha => fp_main_cubic_integrable hR C x ha,
   fp_main_basepoint_indep hR C,
   fun x a => by unfold cylDiagFinitePart; ring,
   fun x _ ha => fp_main_cubic_shift hR C x ha,
   fp_main_curvature_bound hR C⟩

end Ordered.FiniteParts
