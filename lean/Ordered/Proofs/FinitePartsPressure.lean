-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FinitePartsWeighted
public import Ordered.Proofs.FinitePartsHeat
public import Mathlib.MeasureTheory.Integral.Pi

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-!
# Centered quartic Gibbs pressure comparison

This module proves the finite estimates of Section 11 given the heat and
interacting diagonal inputs. It leaves the uniform estimate (M) and
continuous approximation to separate arguments.
* `QuarticGibbsModel`: explicit finite-lattice Lebesgue quartic field model on `Ω → ℝ` with
  nonnegative continuous kinetic energy `E_kin`, positive site weights `ω_x > 0`, positive site
  quartic couplings `k_x > 0`, partition function `Z_P(r)`, interacting second moments `𝔼_r[X_x^2]`,
  and centered log partition function `ℱ(r) = log Z_P(r) + (1/2) ∑_x ω_x r_x γ_x`.
* `QuarticGibbsModel.partitionZ_pos` and `QuarticGibbsModel.hasDerivAt_centeredPressure_segment`:
  unconditional integrability, strict positivity `Z_P(r) > 0`, and exact differentiation under the
  multidimensional Lebesgue integral on `Ω → ℝ` along any mass interpolation segment
  `r(s) = (1 - s) rᵃ + s rᵇ`.
* `QuarticGibbsModel.abs_centeredPressure_sub_le`: third inequality of Lemma `pm:comparison`
  `|ℱ(rᵇ) - ℱ(rᵃ)| ≤ (C_M / 2) ∑_x ω_x |rᵇ_x - rᵃ_x|` for any two mass profiles satisfying
  the interacting diagonal comparison `(M): sup_x |𝔼_{r(s)}[X_x^2] - γ_x| ≤ C_M` along `s ∈ [0, 1]`.
* `pm_comparison_full` and `reflected_annulus_residual_pressure_bound`: conditional estimates
  combining `ProductHeatData` (`Ordered.Proofs.FinitePartsHeat`), the periodic BV weighted mass
  estimates (`Ordered.Proofs.FinitePartsWeighted`), and the centered quartic Gibbs pressure bound.
-/

/-- Integrability of `y ↦ e^{-|y|}` on `ℝ`. -/
theorem integrable_exp_neg_abs :
    Integrable (fun y : ℝ => Real.exp (-|y|)) (volume : Measure ℝ) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun y (hy : 0 < y) => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-|y|)) (Iic (0 : ℝ)) volume :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun y (hy : y ≤ 0) => by rw [abs_of_nonpos hy, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hneg.union hpos

/-- Exponent majorant constant `C(a, B) = B^2 / (2 a) + a / 2 + 1 / a` for `a > 0`. -/
def quarticDomConst (a B : ℝ) : ℝ :=
  B ^ 2 / (2 * a) + a / 2 + 1 / a

/-- Uniform 1D exponential domination for quartic-plus-quadratic densities:
for `a > 0` and `|b| ≤ B`, both `e^{-a y^4 - b y^2}` and `y^2 e^{-a y^4 - b y^2}` are bounded
pointwise on `ℝ` by `4 e^{C(a, B)} e^{-|y|}`. -/
theorem quartic_quad_exp_domination {a b B : ℝ} (ha : 0 < a) (hb : |b| ≤ B) (y : ℝ) :
    let M : ℝ := 4 * Real.exp (quarticDomConst a B)
    Real.exp (-a * y ^ 4 - b * y ^ 2) ≤ M * Real.exp (-|y|) ∧
      y ^ 2 * Real.exp (-a * y ^ 4 - b * y ^ 2) ≤ M * Real.exp (-|y|) := by
  have hb_sq : b ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hexp_bound : -a * y ^ 4 - b * y ^ 2 ≤ quarticDomConst a B - 2 * |y| := by
    have hsos : 0 ≤ (a / 2) * (y ^ 2 + b / a) ^ 2 +
        (a / 2) * (y ^ 2 - 1) ^ 2 + a * (|y| - 1 / a) ^ 2 := by positivity
    have hid :
        (a / 2) * (y ^ 2 + b / a) ^ 2 + (a / 2) * (y ^ 2 - 1) ^ 2 + a * (|y| - 1 / a) ^ 2 =
          a * y ^ 4 + b * y ^ 2 - 2 * |y| + (b ^ 2 / (2 * a) + a / 2 + 1 / a) := by
      have habs2 : |y| ^ 2 = y ^ 2 := sq_abs y
      field_simp [ha.ne']
      nlinarith [habs2]
    have h1 : -a * y ^ 4 - b * y ^ 2 ≤ (b ^ 2 / (2 * a) + a / 2 + 1 / a) - 2 * |y| := by
      linarith
    have h2 : b ^ 2 / (2 * a) ≤ B ^ 2 / (2 * a) :=
      div_le_div_of_nonneg_right hb_sq (by positivity)
    unfold quarticDomConst
    linarith
  have hy_sq_exp : y ^ 2 ≤ 4 * Real.exp |y| := by
    have h1 : 1 + |y| / 2 ≤ Real.exp (|y| / 2) := by
      linarith [Real.add_one_le_exp (|y| / 2)]
    have h2 : (1 + |y| / 2) ^ 2 ≤ Real.exp (|y| / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hexp2 : Real.exp (|y| / 2) ^ 2 = Real.exp |y| := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hexp2] at h2
    have habs2 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [habs2, abs_nonneg y]
  constructor
  · have hle1 : -a * y ^ 4 - b * y ^ 2 ≤ quarticDomConst a B - |y| := by
      have := abs_nonneg y
      linarith
    calc
      Real.exp (-a * y ^ 4 - b * y ^ 2)
        ≤ Real.exp (quarticDomConst a B - |y|) := Real.exp_le_exp.mpr hle1
      _ = Real.exp (quarticDomConst a B) * Real.exp (-|y|) := by
          rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ (4 * Real.exp (quarticDomConst a B)) * Real.exp (-|y|) := by
          have := Real.exp_pos (quarticDomConst a B)
          have := Real.exp_pos (-|y|)
          nlinarith
  · calc
      y ^ 2 * Real.exp (-a * y ^ 4 - b * y ^ 2)
        ≤ (4 * Real.exp |y|) * Real.exp (quarticDomConst a B - 2 * |y|) :=
          mul_le_mul hy_sq_exp (Real.exp_le_exp.mpr hexp_bound)
            (Real.exp_pos _).le (by positivity)
      _ = (4 * Real.exp (quarticDomConst a B)) * Real.exp (-|y|) := by
          have hrew : |y| + (quarticDomConst a B - 2 * |y|) =
              quarticDomConst a B + (-|y|) := by ring
          calc
            (4 * Real.exp |y|) * Real.exp (quarticDomConst a B - 2 * |y|)
              = 4 * (Real.exp |y| * Real.exp (quarticDomConst a B - 2 * |y|)) := by ring
            _ = 4 * Real.exp (|y| + (quarticDomConst a B - 2 * |y|)) := by
                rw [← Real.exp_add]
            _ = (4 * Real.exp (quarticDomConst a B)) * Real.exp (-|y|) := by
                rw [hrew, Real.exp_add]; ring

structure QuarticGibbsModel (Ω : Type*) [Fintype Ω] where
  /-- Positive site volume weights `ω_x > 0` (e.g., `ε w_i` on `(ℤ / M ℤ) × I`). -/
  ω : Ω → ℝ
  /-- Positive site quartic couplings `k_x > 0`. -/
  k : Ω → ℝ
  /-- Free reference diagonal variances `γ_x` used in the centered quadratic `(X_x^2 - γ_x) / 2`. -/
  γ : Ω → ℝ
  /-- Continuous nonnegative lattice kinetic energy `E_kin(X) ≥ 0` (e.g., `⟨X, L X⟩ / 2`). -/
  E_kin : (Ω → ℝ) → ℝ
  hω_pos : ∀ x : Ω, 0 < ω x
  hk_pos : ∀ x : Ω, 0 < k x
  hE_cont : Continuous E_kin
  hE_nn : ∀ X : Ω → ℝ, 0 ≤ E_kin X

namespace QuarticGibbsModel

variable {Ω : Type*} [Fintype Ω] (G : QuarticGibbsModel Ω)

/-- Unnormalized quartic Boltzmann weight
`exp(-E_kin(X) - ∑_x ω_x (k_x X_x^4 + r_x X_x^2 / 2))`. -/
def weight (r : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  Real.exp (-G.E_kin X - ∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + r x * (X x) ^ 2 / 2))

/-- Partition function `Z_P(r) = ∫_{Ω → ℝ} weight(r, X) dX`. -/
def partitionZ (r : Ω → ℝ) : ℝ :=
  ∫ X : Ω → ℝ, G.weight r X

/-- Interacting diagonal second moment `𝔼_r[X_x^2]`. -/
def secondMoment (r : Ω → ℝ) (x : Ω) : ℝ :=
  (∫ X : Ω → ℝ, (X x) ^ 2 * G.weight r X) / G.partitionZ r

def centeredPressure (r : Ω → ℝ) : ℝ :=
  Real.log (G.partitionZ r) + (1 / 2) * ∑ x : Ω, G.ω x * r x * G.γ x

/-- Product exponential majorant on `Ω → ℝ` for any mass bound `R_max ≥ 0`. -/
def domMajorant (R_max : ℝ) (X : Ω → ℝ) : ℝ :=
  ∏ x : Ω,
    (4 * Real.exp (quarticDomConst (G.ω x * G.k x) (G.ω x * R_max / 2))) *
      Real.exp (-|X x|)

/-- Integrability of `domMajorant R_max` on `Ω → ℝ`. -/
theorem integrable_domMajorant (R_max : ℝ) :
    Integrable (G.domMajorant R_max) (volume : Measure (Ω → ℝ)) := by
  unfold domMajorant
  exact Integrable.fintype_prod
    (f := fun (x : Ω) (y : ℝ) =>
      (4 * Real.exp (quarticDomConst (G.ω x * G.k x) (G.ω x * R_max / 2))) *
        Real.exp (-|y|))
    (μ := fun _ : Ω => (volume : Measure ℝ))
    (fun x => integrable_exp_neg_abs.const_mul _)

/-- Pointwise domination of both `weight r X` and `(X x₀)^2 * weight r X` by `domMajorant R_max X`
whenever `∀ x, |r x| ≤ R_max`. -/
theorem weight_and_sq_le_domMajorant {r : Ω → ℝ} {R_max : ℝ}
    (hr : ∀ x : Ω, |r x| ≤ R_max) (X : Ω → ℝ) :
    G.weight r X ≤ G.domMajorant R_max X ∧
      ∀ x₀ : Ω, (X x₀) ^ 2 * G.weight r X ≤ G.domMajorant R_max X := by
  let factor : Ω → ℝ := fun x =>
    Real.exp (-(G.ω x * G.k x) * (X x) ^ 4 - (G.ω x * r x / 2) * (X x) ^ 2)
  let boundFactor : Ω → ℝ := fun x =>
    (4 * Real.exp (quarticDomConst (G.ω x * G.k x) (G.ω x * R_max / 2))) *
      Real.exp (-|X x|)
  have hfac_dom : ∀ x : Ω,
      factor x ≤ boundFactor x ∧ (X x) ^ 2 * factor x ≤ boundFactor x := by
    intro x
    have ha : 0 < G.ω x * G.k x := mul_pos (G.hω_pos x) (G.hk_pos x)
    have hb : |G.ω x * r x / 2| ≤ G.ω x * R_max / 2 := by
      have hω : 0 < G.ω x := G.hω_pos x
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [abs_div, h2, abs_mul, abs_of_pos hω]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hr x) hω.le) two_pos.le
    exact quartic_quad_exp_domination ha hb (X x)
  have hweight_le_prod : G.weight r X ≤ ∏ x : Ω, factor x := by
    unfold weight
    have hE : -G.E_kin X - ∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + r x * (X x) ^ 2 / 2) ≤
        ∑ x : Ω, (-(G.ω x * G.k x) * (X x) ^ 4 - (G.ω x * r x / 2) * (X x) ^ 2) := by
      have hsum_eq :
          -(∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + r x * (X x) ^ 2 / 2)) =
            ∑ x : Ω, (-(G.ω x * G.k x) * (X x) ^ 4 - (G.ω x * r x / 2) * (X x) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have := G.hE_nn X
      linarith
    calc
      Real.exp (-G.E_kin X - ∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + r x * (X x) ^ 2 / 2))
        ≤ Real.exp (∑ x : Ω, (-(G.ω x * G.k x) * (X x) ^ 4 - (G.ω x * r x / 2) * (X x) ^ 2)) :=
          Real.exp_le_exp.mpr hE
      _ = ∏ x : Ω, factor x := Real.exp_sum Finset.univ _
  constructor
  · refine hweight_le_prod.trans ?_
    unfold domMajorant
    exact Finset.prod_le_prod₀ (fun x _ => (Real.exp_pos _).le) fun x _ => (hfac_dom x).1
  · intro x₀
    classical
    calc
      (X x₀) ^ 2 * G.weight r X
        ≤ (X x₀) ^ 2 * ∏ x : Ω, factor x :=
          mul_le_mul_of_nonneg_left hweight_le_prod (sq_nonneg _)
      _ = ∏ x : Ω, (if x = x₀ then (X x) ^ 2 * factor x else factor x) := by
          rw [← Finset.mul_prod_erase Finset.univ factor (Finset.mem_univ x₀),
            ← mul_assoc,
            ← Finset.mul_prod_erase Finset.univ
              (fun x => if x = x₀ then (X x) ^ 2 * factor x else factor x)
              (Finset.mem_univ x₀)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun x hx => ?_
          have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
          simp [hne]
      _ ≤ ∏ x : Ω, boundFactor x := by
          refine Finset.prod_le_prod₀ (fun x _ => ?_) (fun x _ => ?_)
          · split_ifs
            · exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
            · exact (Real.exp_pos _).le
          · split_ifs
            · exact (hfac_dom x).2
            · exact (hfac_dom x).1

/-- Continuity of `X ↦ weight r X` on `Ω → ℝ`. -/
theorem continuous_weight (r : Ω → ℝ) : Continuous (G.weight r) := by
  unfold weight
  refine Real.continuous_exp.comp (G.hE_cont.neg.sub ?_)
  refine continuous_finsetSum Finset.univ fun x _ => ?_
  have hc : Continuous (fun X : Ω → ℝ => X x) := continuous_apply x
  exact continuous_const.mul
    ((continuous_const.mul (hc.pow 4)).add ((continuous_const.mul (hc.pow 2)).div_const 2))

/-- Unconditional integrability of `weight r` and `(X x)^2 * weight r` on `Ω → ℝ`. -/
theorem integrable_weight_and_sq (r : Ω → ℝ) :
    Integrable (G.weight r) (volume : Measure (Ω → ℝ)) ∧
      ∀ x : Ω, Integrable (fun X : Ω → ℝ => (X x) ^ 2 * G.weight r X)
        (volume : Measure (Ω → ℝ)) := by
  let R_max : ℝ := ∑ x : Ω, |r x|
  have hr_le : ∀ x : Ω, |r x| ≤ R_max := fun x =>
    Finset.single_le_sum (fun y _ => abs_nonneg (r y)) (Finset.mem_univ x)
  have hmaj := G.integrable_domMajorant R_max
  have hw_pos : ∀ Y : Ω → ℝ, 0 < G.weight r Y := fun _ => by unfold weight; exact Real.exp_pos _
  constructor
  · refine Integrable.mono' hmaj (G.continuous_weight r).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hw_pos X)]
    exact (G.weight_and_sq_le_domMajorant hr_le X).1
  · intro x
    have hcont_sq : Continuous (fun X : Ω → ℝ => (X x) ^ 2 * G.weight r X) :=
      ((continuous_apply x).pow 2).mul (G.continuous_weight r)
    refine Integrable.mono' hmaj hcont_sq.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun X => ?_
    have hnn : 0 ≤ (X x) ^ 2 * G.weight r X :=
      mul_nonneg (sq_nonneg _) (hw_pos X).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (G.weight_and_sq_le_domMajorant hr_le X).2 x

/-- Strict positivity `0 < Z_P(r)` of the quartic partition function for any mass profile `r`. -/
theorem partitionZ_pos (r : Ω → ℝ) : 0 < G.partitionZ r := by
  unfold partitionZ
  have hw_nn : 0 ≤ G.weight r := fun _ => by unfold weight; exact (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg hw_nn (G.integrable_weight_and_sq r).1]
  have hsupp : Function.support (G.weight r) = Set.univ := by
    ext X
    simp [Function.mem_support, weight, (Real.exp_pos _).ne']
  rw [hsupp]
  let Q : Set (Ω → ℝ) := Set.univ.pi fun _ : Ω => Icc (0 : ℝ) 1
  have hQ_meas : (volume : Measure (Ω → ℝ)) Q = 1 := by
    change (Measure.pi fun _ : Ω => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Ω => Icc (0 : ℝ) 1) = 1
    rw [Measure.pi_pi_aux (fun _ : Ω => (volume : Measure ℝ))
      (fun _ : Ω => Icc (0 : ℝ) 1) (fun _ => measurableSet_Icc)]
    simp [Real.volume_Icc]
  have h1_le : (1 : ℝ≥0∞) ≤ (volume : Measure (Ω → ℝ)) Set.univ := by
    rw [← hQ_meas]
    exact measure_mono (subset_univ Q)
  exact lt_of_lt_of_le zero_lt_one h1_le

/-- Exact derivative of the centered log partition function `ℱ((1 - s) ra + s rb)` along any
mass interpolation segment:
`d/ds ℱ(r(s)) = -(1 / 2) ∑_x ω_x (rb_x - ra_x) (𝔼_{r(s)}[X_x^2] - γ_x)`. -/
theorem hasDerivAt_centeredPressure_segment (ra rb : Ω → ℝ) (s₀ : ℝ) :
    let rSeg : ℝ → Ω → ℝ := fun s x => (1 - s) * ra x + s * rb x
    HasDerivAt (fun s : ℝ => G.centeredPressure (rSeg s))
      (-(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) *
        (G.secondMoment (rSeg s₀) x - G.γ x)) s₀ := by
  let rSeg : ℝ → Ω → ℝ := fun s x => (1 - s) * ra x + s * rb x
  let A_exp : (Ω → ℝ) → ℝ := fun X =>
    -G.E_kin X - ∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + ra x * (X x) ^ 2 / 2)
  let B_exp : (Ω → ℝ) → ℝ := fun X =>
    -(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * (X x) ^ 2
  have hF_eq : ∀ (s : ℝ) (X : Ω → ℝ),
      G.weight (rSeg s) X = Real.exp (A_exp X + s * B_exp X) := by
    intro s X
    unfold weight
    congr 1
    dsimp [A_exp, B_exp, rSeg]
    have hsum :
        ∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + ((1 - s) * ra x + s * rb x) * (X x) ^ 2 / 2) =
          (∑ x : Ω, G.ω x * (G.k x * (X x) ^ 4 + ra x * (X x) ^ 2 / 2)) +
            s * ((1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * (X x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    ring
  -- Neighborhood `Metric.ball s₀ 1` and uniform mass bound `R_max`
  let S_nbhd : Set ℝ := Metric.ball s₀ 1
  have hS_mem : S_nbhd ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
  let R_max : ℝ := (|s₀| + 2) * ∑ x : Ω, (|ra x| + |rb x|)
  have hrSeg_le : ∀ s ∈ S_nbhd, ∀ x : Ω, |rSeg s x| ≤ R_max := by
    intro s hs x
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |s₀| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub s s₀
      linarith
    have h1s_abs : |1 - s| ≤ |s₀| + 2 := by
      have h1 : |1 - s| ≤ |1| + |s| := abs_sub _ _
      rw [abs_one] at h1
      linarith
    have hsingle : |ra x| + |rb x| ≤ ∑ y : Ω, (|ra y| + |rb y|) :=
      Finset.single_le_sum (f := fun y : Ω => |ra y| + |rb y|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ x)
    dsimp [rSeg]
    calc
      |(1 - s) * ra x + s * rb x|
        ≤ |(1 - s) * ra x| + |s * rb x| := abs_add_le _ _
      _ = |1 - s| * |ra x| + |s| * |rb x| := by rw [abs_mul, abs_mul]
      _ ≤ (|s₀| + 2) * |ra x| + (|s₀| + 2) * |rb x| := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right h1s_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      _ = (|s₀| + 2) * (|ra x| + |rb x|) := by ring
      _ ≤ R_max := mul_le_mul_of_nonneg_left hsingle (by positivity)
  let F' : ℝ → (Ω → ℝ) → ℝ := fun s X => B_exp X * G.weight (rSeg s) X
  let C_diff : ℝ := (1 / 2) * ∑ x : Ω, G.ω x * |rb x - ra x|
  let boundFn : (Ω → ℝ) → ℝ := fun X => C_diff * G.domMajorant R_max X
  have hcont_B : Continuous B_exp := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun x _ => ?_)
    exact continuous_const.mul ((continuous_apply x).pow 2)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun X => G.weight (rSeg s) X) volume :=
    Filter.Eventually.of_forall fun s => (G.continuous_weight (rSeg s)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
    (hcont_B.mul (G.continuous_weight (rSeg s₀))).aestronglyMeasurable
  have hbound : ∀ᵐ X ∂(volume : Measure (Ω → ℝ)), ∀ s ∈ S_nbhd, ‖F' s X‖ ≤ boundFn X := by
    refine Filter.Eventually.of_forall fun X s hs => ?_
    have hdom := G.weight_and_sq_le_domMajorant (hrSeg_le s hs) X
    have hw_pos : 0 < G.weight (rSeg s) X := by unfold weight; exact Real.exp_pos _
    rw [Real.norm_eq_abs]
    dsimp [F', B_exp, boundFn, C_diff]
    rw [abs_mul, abs_of_pos hw_pos]
    have habs_B :
        |-(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * (X x) ^ 2| ≤
          (1 / 2) * ∑ x : Ω, G.ω x * |rb x - ra x| * (X x) ^ 2 := by
      have h1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [abs_mul, h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (G.hω_pos x), abs_of_nonneg (sq_nonneg (X x))]
    calc
      |-(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * (X x) ^ 2| * G.weight (rSeg s) X
        ≤ ((1 / 2) * ∑ x : Ω, G.ω x * |rb x - ra x| * (X x) ^ 2) * G.weight (rSeg s) X :=
          mul_le_mul_of_nonneg_right habs_B hw_pos.le
      _ = (1 / 2) * ∑ x : Ω, (G.ω x * |rb x - ra x|) * ((X x) ^ 2 * G.weight (rSeg s) X) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (1 / 2) * ∑ x : Ω, (G.ω x * |rb x - ra x|) * G.domMajorant R_max X := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hdom.2 x)
            (mul_nonneg (G.hω_pos x).le (abs_nonneg _))
      _ = ((1 / 2) * ∑ x : Ω, G.ω x * |rb x - ra x|) * G.domMajorant R_max X := by
          rw [← Finset.sum_mul]; ring
  have hdiff : ∀ᵐ X ∂(volume : Measure (Ω → ℝ)),
      ∀ s ∈ S_nbhd, HasDerivAt (fun t => G.weight (rSeg t) X) (F' s X) s := by
    refine Filter.Eventually.of_forall fun X s _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => A_exp X + t * B_exp X) (B_exp X) s := by
      have h1 : HasDerivAt (fun t : ℝ => t * B_exp X) (1 * B_exp X) s :=
        (hasDerivAt_id s).mul_const (B_exp X)
      exact (h1.const_add (A_exp X)).congr_deriv (one_mul _)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (A_exp X + t * B_exp X))
        (Real.exp (A_exp X + s * B_exp X) * B_exp X) s := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (A_exp X + s * B_exp X)).comp s hlin
    have hcongr : (fun t : ℝ => Real.exp (A_exp X + t * B_exp X)) =
        fun t : ℝ => G.weight (rSeg t) X := by
      ext t; exact (hF_eq t X).symm
    rw [hcongr] at hexp
    refine hexp.congr_deriv ?_
    dsimp [F']
    rw [hF_eq s X, mul_comm]
  have hd_Z_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hS_mem hF_meas (G.integrable_weight_and_sq (rSeg s₀)).1 hF'_meas
    hbound ((G.integrable_domMajorant R_max).const_mul C_diff) hdiff
  have hZ_pos : 0 < G.partitionZ (rSeg s₀) := G.partitionZ_pos (rSeg s₀)
  have hint_F' :
      (∫ X : Ω → ℝ, F' s₀ X) =
        -(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) *
          (∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) := by
    have hrew : (fun X : Ω → ℝ => F' s₀ X) =
        fun X : Ω → ℝ => -(1 / 2) *
          ∑ x : Ω, (G.ω x * (rb x - ra x)) * ((X x) ^ 2 * G.weight (rSeg s₀) X) := by
      ext X
      dsimp [F', B_exp]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew, integral_const_mul,
      integral_finsetSum Finset.univ fun x _ =>
        ((G.integrable_weight_and_sq (rSeg s₀)).2 x).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, mul_assoc]
  have hd_logZ : HasDerivAt (fun s : ℝ => Real.log (G.partitionZ (rSeg s)))
      ((∫ X : Ω → ℝ, F' s₀ X) / G.partitionZ (rSeg s₀)) s₀ :=
    hd_Z_pair.2.log hZ_pos.ne'
  -- Linear centering term `(1 / 2) * ∑ x : Ω, G.ω x * rSeg s x * G.γ x`
  let L₀ : ℝ := (1 / 2) * ∑ x : Ω, G.ω x * ra x * G.γ x
  let L₁ : ℝ := (1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * G.γ x
  have hL_eq : (fun s : ℝ => (1 / 2) * ∑ x : Ω, G.ω x * rSeg s x * G.γ x) =
      fun s : ℝ => L₀ + s * L₁ := by
    ext s
    dsimp [L₀, L₁, rSeg]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hd_center : HasDerivAt
      (fun s : ℝ => (1 / 2) * ∑ x : Ω, G.ω x * rSeg s x * G.γ x) L₁ s₀ := by
    rw [hL_eq]
    exact (((hasDerivAt_id s₀).mul_const L₁).const_add L₀).congr_deriv (one_mul _)
  have hd_total : HasDerivAt (fun s : ℝ => G.centeredPressure (rSeg s))
      ((∫ X : Ω → ℝ, F' s₀ X) / G.partitionZ (rSeg s₀) + L₁) s₀ :=
    hd_logZ.add hd_center
  refine hd_total.congr_deriv ?_
  rw [hint_F']
  dsimp [L₁, secondMoment]
  rw [neg_mul, neg_div, mul_div_assoc, Finset.sum_div]
  have hsum_sub :
      -((1 / 2) * ∑ x : Ω,
          G.ω x * (rb x - ra x) *
            (∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀)) +
        (1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * G.γ x =
      -(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) *
        ((∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀) - G.γ x) := by
    have : -(1 / 2 : ℝ) * ∑ x : Ω, G.ω x * (rb x - ra x) *
        ((∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀) - G.γ x) =
      -((1 / 2) * ∑ x : Ω,
          (G.ω x * (rb x - ra x) *
            ((∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀)) -
            G.ω x * (rb x - ra x) * G.γ x)) := by
      have hcongr :
          (∑ x : Ω, G.ω x * (rb x - ra x) *
              ((∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀) - G.γ x)) =
            ∑ x : Ω,
              (G.ω x * (rb x - ra x) *
                ((∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀)) -
                G.ω x * (rb x - ra x) * G.γ x) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hcongr]
      ring
    rw [this, Finset.sum_sub_distrib]
    have hmul_div :
        (∑ x : Ω,
            G.ω x * (rb x - ra x) *
              (∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀)) =
          ∑ x : Ω,
            G.ω x * (rb x - ra x) *
              ((∫ X : Ω → ℝ, (X x) ^ 2 * G.weight (rSeg s₀) X) / G.partitionZ (rSeg s₀)) :=
      Finset.sum_congr rfl fun x _ => mul_div_assoc _ _ _
    rw [hmul_div]
    ring
  exact hsum_sub

theorem abs_centeredPressure_sub_le (ra rb : Ω → ℝ) {C_M : ℝ} (_hC_M : 0 ≤ C_M)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Ω,
      |G.secondMoment (fun y => (1 - s) * ra y + s * rb y) x - G.γ x| ≤ C_M) :
    |G.centeredPressure rb - G.centeredPressure ra| ≤
      (C_M / 2) * ∑ x : Ω, G.ω x * |rb x - ra x| := by
  let rSeg : ℝ → Ω → ℝ := fun s x => (1 - s) * ra x + s * rb x
  let φ : ℝ → ℝ := fun s => G.centeredPressure (rSeg s)
  let φ' : ℝ → ℝ := fun s =>
    -(1 / 2) * ∑ x : Ω, G.ω x * (rb x - ra x) * (G.secondMoment (rSeg s) x - G.γ x)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' s) (Icc (0 : ℝ) 1) s :=
    fun s _ => (G.hasDerivAt_centeredPressure_segment ra rb s).hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖φ' s‖ ≤ (C_M / 2) * ∑ x : Ω, G.ω x * |rb x - ra x| := by
    intro s hs
    rw [Real.norm_eq_abs]
    dsimp [φ']
    have h1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [abs_mul, h1]
    calc
      (1 / 2) * |∑ x : Ω, G.ω x * (rb x - ra x) * (G.secondMoment (rSeg s) x - G.γ x)|
        ≤ (1 / 2) * ∑ x : Ω, |G.ω x * (rb x - ra x) * (G.secondMoment (rSeg s) x - G.γ x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / 2) * ∑ x : Ω, (G.ω x * |rb x - ra x| * C_M) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
          rw [abs_mul, abs_mul, abs_of_pos (G.hω_pos x)]
          exact mul_le_mul_of_nonneg_left (hM s hs x)
            (mul_nonneg (G.hω_pos x).le (abs_nonneg _))
      _ = (C_M / 2) * ∑ x : Ω, G.ω x * |rb x - ra x| := by
          rw [← Finset.sum_mul]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have hφ0 : φ 0 = G.centeredPressure ra := by
    dsimp [φ, rSeg]
    congr 1; ext x; ring
  have hφ1 : φ 1 = G.centeredPressure rb := by
    dsimp [φ, rSeg]
    congr 1; ext x; ring
  rw [hφ0, hφ1, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

end QuarticGibbsModel

/-- The three bounds in Lemma `pm:comparison` assuming (M).
Combining `ProductHeatData I` (`Ordered.Proofs.FinitePartsHeat`), the periodic BV weighted-mass
bounds (`Ordered.Proofs.FinitePartsWeighted`), and `QuarticGibbsModel (Fin M × I)`, on any period
`P = M ε` (`M ≥ 1`) with spatial weights `w_i > 0` (`A = ∑_i w_i`), Lipschitz `P`-periodic `k`
with `0 ≤ k ≤ k_+` and BV derivative `k'`, and interacting diagonal bound `(M)` with constant
`C_M ≥ 0`:
1. `‖r^1 - r^0‖_∞ ≤ c_sup K`;
2. `∫ |r^1 - r^0| dx ≤ c_l1 A |D k'|(ℝ / P ℤ)`;
3. `|ℱ(r^1) - ℱ(r^0)| ≤ (C_M / 2) ∫ |r^1 - r^0| dx ≤ (C_M / 2) c_l1 A |D k'|(ℝ / P ℤ)`;
with explicit constants `c_sup, c_l1` depending only on `k_+, C_tm, C_sp` (independent of `P, M, ε`,
`d`, and the spatial graph `I`). -/
theorem pm_comparison_full {I : Type*} [Fintype I] (H : ProductHeatData I)
    {M : ℕ} (hM_pos : 1 ≤ M) {P k_plus K C_M : ℝ} (hP_eq : P = (M : ℝ) * H.ε)
    (hK : 0 ≤ K) (hC_M : 0 ≤ C_M)
    {γ : I → ℝ} {k k' : ℝ → ℝ} {d : ℤ → I → ℝ}
    (hk_nn : ∀ t : ℝ, 0 ≤ k t) (hk_le : ∀ t : ℝ, k t ≤ k_plus)
    (hk_lip : ∀ t s : ℝ, |k t - k s| ≤ K * |t - s|)
    (hk_per : ∀ t : ℝ, k (t + P) = k t)
    (hk'_per : ∀ t : ℝ, k' (t + P) = k' t)
    (hk'_meas : Measurable k')
    (hk'_bv : BoundedVariationOn k' (Icc 0 P))
    (hk_ftc : ∀ a b : ℝ, a ≤ b → k b - k a = ∫ u in a..b, k' u)
    (G : QuarticGibbsModel (Fin M × I))
    (hG_ω : ∀ p : Fin M × I, G.ω p = H.ε * H.w p.2)
    (hdiag_M : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin M × I,
      |G.secondMoment
        (fun q => (1 - s) * massR0 H.ε γ (H.cubicRow 1) k d (q.1.1 : ℤ) q.2 +
          s * massR1 H.ε γ (H.cubicRow 1) k d (q.1.1 : ℤ) q.2) p - G.γ p| ≤ C_M) :
    let c₁ : ℝ := 4608 * Real.exp 1 * (H.C_tm * H.C_sp) ^ 2
    let c₂ : ℝ := 1536 * (H.C_tm * H.C_sp) ^ 2
    let r₀_P : Fin M × I → ℝ := fun p => massR0 H.ε γ (H.cubicRow 1) k d (p.1.1 : ℤ) p.2
    let r₁_P : Fin M × I → ℝ := fun p => massR1 H.ε γ (H.cubicRow 1) k d (p.1.1 : ℤ) p.2
    (∀ (m : ℤ) (i : I),
      |massR1 H.ε γ (H.cubicRow 1) k d m i - massR0 H.ε γ (H.cubicRow 1) k d m i| ≤
        (96 * k_plus * c₁) * K) ∧
    ((∑ p : Fin M × I, G.ω p * |r₁_P p - r₀_P p|) ≤
      (48 * k_plus * c₂) * (∑ i : I, H.w i) * (eVariationOn k' (Icc 0 P)).toReal) ∧
    (|G.centeredPressure r₁_P - G.centeredPressure r₀_P| ≤
      (C_M / 2) * ∑ p : Fin M × I, G.ω p * |r₁_P p - r₀_P p|) ∧
    (|G.centeredPressure r₁_P - G.centeredPressure r₀_P| ≤
      ((C_M / 2) * (48 * k_plus * c₂)) * (∑ i : I, H.w i) *
        (eVariationOn k' (Icc 0 P)).toReal) := by
  let c₁ : ℝ := 4608 * Real.exp 1 * (H.C_tm * H.C_sp) ^ 2
  let c₂ : ℝ := 1536 * (H.C_tm * H.C_sp) ^ 2
  let r₀_P : Fin M × I → ℝ := fun p => massR0 H.ε γ (H.cubicRow 1) k d (p.1.1 : ℤ) p.2
  let r₁_P : Fin M × I → ℝ := fun p => massR1 H.ε γ (H.cubicRow 1) k d (p.1.1 : ℤ) p.2
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp [c₁]; have := H.hC_tm_pos; have := H.hC_sp_pos; positivity
  have hB_props := fun i : I => H.cubicRow_moments_le le_rfl i
  have hB_symm := fun (i : I) (n : ℤ) => H.cubicRow_nonneg_and_even zero_lt_one i n
  have hsup : ∀ (m : ℤ) (i : I),
      |massR1 H.ε γ (H.cubicRow 1) k d m i - massR0 H.ε γ (H.cubicRow 1) k d m i| ≤
        (96 * k_plus * c₁) * K := by
    intro m i
    simpa only [mul_assoc] using
      pm_comparison_sup H.hε_pos hK hc₁_nn hk_nn hk_le hk_lip
        (fun j n => (hB_symm j n).1)
        (fun j => (hB_props j).1)
        (fun j => (hB_props j).2.1.1)
        (fun j => (hB_props j).2.1.2) m i
  have hl1_range := pm_comparison_l1 (γ := γ) (d := d)
    hM_pos H.hε_pos hP_eq (fun i => (H.hw_pos i).le)
    hk_nn hk_le hk_per hk'_per hk'_meas hk'_bv hk_ftc
    (fun j n => (hB_symm j n).1)
    (fun j n => (hB_symm j n).2)
    (fun j => (hB_props j).1)
    (fun j => (hB_props j).2.2.1)
    (fun j => (hB_props j).2.2.2)
  have hl1_fin :
      (∑ p : Fin M × I, G.ω p * |r₁_P p - r₀_P p|) =
        ∑ m ∈ Finset.range M, ∑ i : I,
          H.ε * H.w i *
            |massR1 H.ε γ (H.cubicRow 1) k d (m : ℤ) i -
              massR0 H.ε γ (H.cubicRow 1) k d (m : ℤ) i| := by
    rw [Fintype.sum_prod_type]
    simp_rw [hG_ω]
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ => ∑ i : I,
        H.ε * H.w i *
          |massR1 H.ε γ (H.cubicRow 1) k d (m : ℤ) i -
            massR0 H.ε γ (H.cubicRow 1) k d (m : ℤ) i|) M]
  have hl1 :
      (∑ p : Fin M × I, G.ω p * |r₁_P p - r₀_P p|) ≤
        (48 * k_plus * c₂) * (∑ i : I, H.w i) * (eVariationOn k' (Icc 0 P)).toReal := by
    rw [hl1_fin]
    dsimp only [c₂]
    simpa only [mul_assoc] using hl1_range
  have hpress := G.abs_centeredPressure_sub_le r₀_P r₁_P hC_M hdiag_M
  have hpress_bv :
      |G.centeredPressure r₁_P - G.centeredPressure r₀_P| ≤
        ((C_M / 2) * (48 * k_plus * c₂)) * (∑ i : I, H.w i) *
          (eVariationOn k' (Icc 0 P)).toReal := by
    calc
      |G.centeredPressure r₁_P - G.centeredPressure r₀_P|
        ≤ (C_M / 2) * ∑ p : Fin M × I, G.ω p * |r₁_P p - r₀_P p| := hpress
      _ ≤ (C_M / 2) *
            ((48 * k_plus * c₂) * (∑ i : I, H.w i) * (eVariationOn k' (Icc 0 P)).toReal) :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = ((C_M / 2) * (48 * k_plus * c₂)) * (∑ i : I, H.w i) *
            (eVariationOn k' (Icc 0 P)).toReal := by ring
  exact ⟨hsup, hl1, hpress, hpress_bv⟩

theorem reflected_annulus_residual_pressure_bound {I : Type*} [Fintype I]
    {M : ℕ} {ε P R C_P C_M C_d : ℝ}
    (_hε : 0 < ε) (hR : 0 < R) (hP_eq : P = (M : ℝ) * ε) (hP_le : P ≤ C_P * R)
    (hC_M : 0 ≤ C_M) (hC_d : 0 ≤ C_d)
    {w : I → ℝ} (_hw_nn : ∀ i : I, 0 ≤ w i) (hw_area : ∑ i : I, w i = 4 * Real.pi * R ^ 2)
    (G : QuarticGibbsModel (Fin M × I))
    (hG_ω : ∀ p : Fin M × I, G.ω p = ε * w p.2)
    {ra rb : Fin M × I → ℝ}
    (hr_diff : ∀ p : Fin M × I, |rb p - ra p| ≤ C_d / R ^ 2)
    (hdiag_M : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin M × I,
      |G.secondMoment (fun q => (1 - s) * ra q + s * rb q) p - G.γ p| ≤ C_M) :
    |G.centeredPressure rb - G.centeredPressure ra| ≤
      (2 * Real.pi * C_M * C_P * C_d) * R := by
  have hpress := G.abs_centeredPressure_sub_le ra rb hC_M hdiag_M
  have hl1_le :
      (∑ p : Fin M × I, G.ω p * |rb p - ra p|) ≤ 4 * Real.pi * C_d * P := by
    calc
      (∑ p : Fin M × I, G.ω p * |rb p - ra p|)
        ≤ ∑ p : Fin M × I, G.ω p * (C_d / R ^ 2) :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (hr_diff p) (G.hω_pos p).le
      _ = (∑ p : Fin M × I, ε * w p.2) * (C_d / R ^ 2) := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun p _ => by rw [hG_ω p]
      _ = ((M : ℝ) * ε) * (∑ i : I, w i) * (C_d / R ^ 2) := by
          rw [Fintype.sum_prod_type]
          have hconst :
              (∑ _m : Fin M, ∑ i : I, ε * w i) = (M : ℝ) * (ε * ∑ i : I, w i) := by
            simp [Finset.mul_sum, nsmul_eq_mul]
          rw [hconst]
          ring
      _ = 4 * Real.pi * C_d * P := by
          rw [← hP_eq, hw_area]
          field_simp [hR.ne']
  calc
    |G.centeredPressure rb - G.centeredPressure ra|
      ≤ (C_M / 2) * (4 * Real.pi * C_d * P) :=
        hpress.trans (mul_le_mul_of_nonneg_left hl1_le (by positivity))
    _ ≤ (C_M / 2) * (4 * Real.pi * C_d * (C_P * R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hP_le (by positivity)) (by positivity)
    _ = (2 * Real.pi * C_M * C_P * C_d) * R := by ring

end Ordered.FiniteParts
