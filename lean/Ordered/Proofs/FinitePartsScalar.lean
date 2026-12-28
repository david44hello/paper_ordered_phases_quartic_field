-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

-- Copyright (C) Dave Goel 2026--now. See LICENSE.


@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open Filter Topology

/-- Three-dimensional Euclidean space used for the physical cylinder `ℝ × S_R^2` and `ℝ^3`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Radial dilation factor `p(τ) = exp(τ / R)` on the physical cylinder `ℝ × S_R^2`. -/
def pFactor (R τ : ℝ) : ℝ :=
  Real.exp (τ / R)

/-- Squared chordal-hyperbolic distance `D^2 = 4 R^2 sinh^2(τ / (2 R)) + ‖x - y‖^2` on `ℝ × S_R^2`. -/
def cylDistSq (R τ : ℝ) (x y : E3) : ℝ :=
  4 * R ^ 2 * Real.sinh (τ / (2 * R)) ^ 2 + ‖x - y‖ ^ 2

/-- Distance `D = √(4 R^2 sinh^2(τ / (2 R)) + ‖x - y‖^2)` on `ℝ × S_R^2`. -/
def cylDist (R τ : ℝ) (x y : E3) : ℝ :=
  Real.sqrt (cylDistSq R τ x y)

/-- Scaled Euclidean mass-one comparison kernel `E_a = exp(-a √p D) / (4 π D)` on `ℝ × S_R^2`. -/
def EKernel (R a τ : ℝ) (x y : E3) : ℝ :=
  let D := cylDist R τ x y
  Real.exp (-a * Real.sqrt (pFactor R τ) * D) / (4 * Real.pi * D)

/-- Unscaled cylinder Yukawa comparison kernel `U = exp(-D) / (4 π D)` on `ℝ × S_R^2`. -/
def UKernel (R τ : ℝ) (x y : E3) : ℝ :=
  let D := cylDist R τ x y
  Real.exp (-D) / (4 * Real.pi * D)

/-- Radial Yukawa Green profile `g(r) = exp(-r) / (4 π r)`. -/
def yukawaProfile (r : ℝ) : ℝ :=
  Real.exp (-r) / (4 * Real.pi * r)

/-- Gradient-squared factor `A = (cosh(τ / R) + cos γ) / 2` from the proof of `fp:main`. -/
def AFactor (R τ cosγ : ℝ) : ℝ :=
  (Real.cosh (τ / R) + cosγ) / 2

/-- Distributional PDE remainder `F = (1 - A - (1 + D) / (4 R^2)) U` for `(1 - Δ) U = δ + F`. -/
def FError (R τ : ℝ) (x y : E3) : ℝ :=
  let D := cylDist R τ x y
  let cosγ := inner ℝ x y / R ^ 2
  (1 - AFactor R τ cosγ - (1 + D) / (4 * R ^ 2)) * UKernel R τ x y

/-- Proposed continuum residual mass `d_R(a)` from Section 10 of `the paper`. -/
def residualMass (R μ lam : ℝ) (B_R J_R : ℝ → ℝ) (a : ℝ) : ℝ :=
  1 / (4 * R ^ 2) - 1 + a ^ 2 * (1 + μ) - 12 * lam * a * B_R a + 96 * lam ^ 2 * a ^ 2 * J_R a

/-- Infinite-volume limiting residual mass `d_∞(a)` from Sections 10 and 16 of `the paper`. -/
def limitingResidualMass (μ lam a : ℝ) : ℝ :=
  -1 + a ^ 2 * (1 + μ) - (3 * lam / Real.pi) * a * (1 - a) -
    (6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 * Real.log a

theorem cylDistSq_nonneg (R τ : ℝ) (x y : E3) : 0 ≤ cylDistSq R τ x y := by
  unfold cylDistSq
  positivity

theorem cylDist_nonneg (R τ : ℝ) (x y : E3) : 0 ≤ cylDist R τ x y :=
  Real.sqrt_nonneg _

theorem two_sinh_half_sq (u : ℝ) : 2 * Real.sinh (u / 2) ^ 2 = Real.cosh u - 1 := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add, add_halves]
  have h3 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  nlinarith

/-- On `S_R^2`, `D^2 = 2 R^2 (cosh(τ / R) - ⟪x, y⟫ / R^2)`. -/
theorem cylDistSq_eq_cosh_sub_inner {R : ℝ} (hR : R ≠ 0) (τ : ℝ) {x y : E3}
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    cylDistSq R τ x y = 2 * R ^ 2 * (Real.cosh (τ / R) - inner ℝ x y / R ^ 2) := by
  unfold cylDistSq
  have hxy : ‖x - y‖ ^ 2 = 2 * R ^ 2 - 2 * inner ℝ x y := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  have harg : τ / (2 * R) = (τ / R) / 2 := by ring
  have hsinh : 4 * R ^ 2 * Real.sinh (τ / (2 * R)) ^ 2 = 2 * R ^ 2 * (Real.cosh (τ / R) - 1) := by
    rw [harg]
    nlinarith [two_sinh_half_sq (τ / R), sq_nonneg R]
  rw [hxy, hsinh]
  field_simp [hR]
  ring

/-- The Euclidean distance between `a x` and `a z` (`z = p(τ) y`) on `S_R^2` is `a √p D`. -/
theorem euclidean_dist_scaled_eq {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (τ : ℝ) {x y : E3}
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    ‖a • (pFactor R τ • y) - a • x‖ = a * Real.sqrt (pFactor R τ) * cylDist R τ x y := by
  have hp : 0 < pFactor R τ := Real.exp_pos _
  have hsq : ‖pFactor R τ • y - x‖ ^ 2 = pFactor R τ * cylDistSq R τ x y := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hp.le, real_inner_smul_left,
      real_inner_comm x y, hx, hy, cylDistSq_eq_cosh_sub_inner hR.ne' τ hx hy]
    simp only [pFactor, Real.cosh_eq]
    have hexp : Real.exp (τ / R) * Real.exp (-(τ / R)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hR.ne']
    nlinarith [hexp]
  have hnorm : ‖pFactor R τ • y - x‖ = Real.sqrt (pFactor R τ) * cylDist R τ x y := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul hp.le, cylDist]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha, hnorm, mul_assoc]

theorem abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hmono : Monotone fun t : ℝ => Real.sinh t - t := by
    apply monotone_of_deriv_nonneg
    · fun_prop
    · intro t
      have hd : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  rcases le_total 0 u with hu | hu
  · have h0 : 0 ≤ Real.sinh u - u := by simpa using hmono hu
    have hsu : 0 ≤ Real.sinh u := by linarith
    rw [abs_of_nonneg hu, abs_of_nonneg hsu]
    linarith
  · have h0 : 0 ≤ Real.sinh (-u) - (-u) := by simpa using hmono (neg_nonneg.mpr hu)
    rw [Real.sinh_neg] at h0
    have hsu : Real.sinh u ≤ 0 := by linarith
    rw [abs_of_nonpos hu, abs_of_nonpos hsu]
    linarith

theorem sq_add_norm_sub_sq_le_cylDistSq {R : ℝ} (hR : 0 < R) (τ : ℝ) (x y : E3) :
    τ ^ 2 + ‖x - y‖ ^ 2 ≤ cylDistSq R τ x y := by
  unfold cylDistSq
  have h1 : |τ / (2 * R)| ≤ |Real.sinh (τ / (2 * R))| := abs_le_abs_sinh _
  have h2 : (τ / (2 * R)) ^ 2 ≤ Real.sinh (τ / (2 * R)) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr h1
  have h3 : τ ^ 2 = 4 * R ^ 2 * (τ / (2 * R)) ^ 2 := by
    field_simp [hR.ne']
    ring
  nlinarith [sq_nonneg R]

theorem abs_time_le_cylDist {R : ℝ} (hR : 0 < R) (τ : ℝ) (x y : E3) :
    |τ| ≤ cylDist R τ x y := by
  rw [← Real.sqrt_sq_eq_abs, cylDist]
  apply Real.sqrt_le_sqrt
  linarith [sq_add_norm_sub_sq_le_cylDistSq hR τ x y, sq_nonneg ‖x - y‖]

/-- Curvature bound `|1 - A| ≤ D^2 / (4 R^2)` from Section 10 of `the paper`. -/
theorem abs_one_sub_AFactor_le {R τ cosγ : ℝ} (hR : R ≠ 0) (_hc1 : -1 ≤ cosγ) (hc2 : cosγ ≤ 1) :
    |1 - AFactor R τ cosγ| ≤ 2 * R ^ 2 * (Real.cosh (τ / R) - cosγ) / (4 * R ^ 2) := by
  have hcosh : 1 ≤ Real.cosh (τ / R) := Real.one_le_cosh _
  have hR2 : 0 < 4 * R ^ 2 := by positivity
  have hrhs : 2 * R ^ 2 * (Real.cosh (τ / R) - cosγ) / (4 * R ^ 2) =
      (Real.cosh (τ / R) - cosγ) / 2 := by
    field_simp [hR]
    ring
  rw [hrhs, AFactor, abs_le]
  constructor <;> linarith

/-- Pointwise bound `|F| ≤ ((1 + D + D^2) / (4 R^2)) U` on `ℝ × S_R^2`. -/
theorem abs_FError_le {R τ : ℝ} (hR : 0 < R) {x y : E3} (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    |FError R τ x y| ≤
      (1 + cylDist R τ x y + cylDist R τ x y ^ 2) / (4 * R ^ 2) * UKernel R τ x y := by
  set D := cylDist R τ x y
  set cosγ := inner ℝ x y / R ^ 2
  have hcs : |inner ℝ x y| ≤ R ^ 2 := by
    calc
      |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ = R ^ 2 := by rw [hx, hy]; ring
  have hcos : |cosγ| ≤ 1 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hR)]
    exact (div_le_one (sq_pos_of_pos hR)).mpr hcs
  have hcBounds := abs_le.mp hcos
  have hDsq : D ^ 2 = 2 * R ^ 2 * (Real.cosh (τ / R) - cosγ) := by
    dsimp only [D, cylDist]
    rw [Real.sq_sqrt (cylDistSq_nonneg R τ x y), cylDistSq_eq_cosh_sub_inner hR.ne' τ hx hy]
  have hA : |1 - AFactor R τ cosγ| ≤ D ^ 2 / (4 * R ^ 2) := by
    rw [hDsq]
    exact abs_one_sub_AFactor_le hR.ne' hcBounds.1 hcBounds.2
  have hD_nn : 0 ≤ D := cylDist_nonneg R τ x y
  have hU_nn : 0 ≤ UKernel R τ x y := by
    unfold UKernel
    positivity
  have hcoef :
      |1 - AFactor R τ cosγ - (1 + D) / (4 * R ^ 2)| ≤ (1 + D + D ^ 2) / (4 * R ^ 2) := by
    have hpos : 0 ≤ (1 + D) / (4 * R ^ 2) := by positivity
    calc
      |1 - AFactor R τ cosγ - (1 + D) / (4 * R ^ 2)|
        ≤ |1 - AFactor R τ cosγ| + |(1 + D) / (4 * R ^ 2)| := abs_sub _ _
      _ ≤ D ^ 2 / (4 * R ^ 2) + (1 + D) / (4 * R ^ 2) := by
        rw [abs_of_nonneg hpos]
        exact add_le_add_left hA _
      _ = (1 + D + D ^ 2) / (4 * R ^ 2) := by ring
  unfold FError
  rw [abs_mul, abs_of_nonneg hU_nn]
  exact mul_le_mul_of_nonneg_right hcoef hU_nn

/-- Cylinder gradient-squared identity `|∇ D|^2 = A` and Laplacian `Δ D = 2 A / D - D / (4 R^2)`. -/
theorem cylDist_grad_sq_and_laplacian {R τ γ D : ℝ} (hR : R ≠ 0) (hD : D ≠ 0)
    (hDsq : D ^ 2 = 2 * R ^ 2 * (Real.cosh (τ / R) - Real.cos γ)) :
    (R * Real.sinh (τ / R) / D) ^ 2 + (R * Real.sin γ / D) ^ 2 = AFactor R τ (Real.cos γ) ∧
      (2 * Real.cosh (τ / R) + 4 * Real.cos γ - 2 * AFactor R τ (Real.cos γ)) / (2 * D) =
        2 * AFactor R τ (Real.cos γ) / D - D / (4 * R ^ 2) := by
  have hhyp : Real.cosh (τ / R) ^ 2 - Real.sinh (τ / R) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (τ / R)
  have htrig : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
  constructor
  · unfold AFactor
    field_simp [hD]
    rw [hDsq]
    nlinarith [hhyp, htrig, sq_nonneg R]
  · unfold AFactor
    field_simp [hD, hR]
    nlinarith [hDsq]

/-- Exact differential operator identity `(1 - Δ) U = (1 - A - (1 + D) / (4 R^2)) U` away from `D = 0`. -/
theorem yukawaProfile_cylinder_helmholtz {R A r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) :
    yukawaProfile r -
        (A * deriv (deriv yukawaProfile) r +
          (2 * A / r - r / (4 * R ^ 2)) * deriv yukawaProfile r) =
      (1 - A - (1 + r) / (4 * R ^ 2)) * yukawaProfile r := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd1_all : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt yukawaProfile (-(1 + s) * Real.exp (-s) / (4 * Real.pi * s ^ 2)) s := by
    intro s hs
    unfold yukawaProfile
    have hnum : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hden : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) s := by
      simpa using (hasDerivAt_id' s).const_mul (4 * Real.pi)
    have hden_ne : 4 * Real.pi * s ≠ 0 := mul_ne_zero hpi hs
    convert hnum.div hden hden_ne using 1
    field_simp [hs, Real.pi_ne_zero]
    ring
  have hd1 : deriv yukawaProfile r = -(1 + r) * Real.exp (-r) / (4 * Real.pi * r ^ 2) :=
    (hd1_all r hr).deriv
  have h_eq : deriv yukawaProfile =ᶠ[𝓝 r]
      fun s : ℝ => -(1 + s) * Real.exp (-s) / (4 * Real.pi * s ^ 2) := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact (hd1_all s hs).deriv
  have hd2 : deriv (deriv yukawaProfile) r =
      (r ^ 2 + 2 * r + 2) * Real.exp (-r) / (4 * Real.pi * r ^ 3) := by
    rw [h_eq.deriv_eq]
    have hlin : HasDerivAt (fun s : ℝ => -(1 + s)) (-1) r := by
      convert ((hasDerivAt_id' r).const_add 1).neg using 1
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-r)) r := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)
    have hnum : HasDerivAt (fun s : ℝ => -(1 + s) * Real.exp (-s)) (r * Real.exp (-r)) r := by
      convert hlin.mul hexp using 1
      ring
    have hden : HasDerivAt (fun s : ℝ => 4 * Real.pi * s ^ 2) (8 * Real.pi * r) r := by
      convert ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi)) using 1
      ring
    have hden_ne : 4 * Real.pi * r ^ 2 ≠ 0 := mul_ne_zero hpi (pow_ne_zero 2 hr)
    refine (hnum.div hden hden_ne).deriv.trans ?_
    field_simp [hr, Real.pi_ne_zero]
    ring
  rw [hd1, hd2, yukawaProfile]
  field_simp [hR, hr, Real.pi_ne_zero]
  ring

theorem exp_neg_sub_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - 1 + u ∧ Real.exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  have hg : ∀ t : ℝ, 0 ≤ Real.exp (-t) - 1 + t := fun t => by
    linarith [Real.add_one_le_exp (-t)]
  refine ⟨hg u, ?_⟩
  have hh_mono : MonotoneOn (fun t : ℝ => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hd : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - Real.exp (-s))
          (Real.exp (-t) - 1 + t) t := by
        convert (h1.add h2).sub h3 using 1
        ring
      rw [hd.deriv]
      exact hg t
  have hh0 : 0 ≤ 1 - u + u ^ 2 / 2 - Real.exp (-u) := by
    have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have humem : u ∈ Set.Ici (0 : ℝ) := hu
    simpa using hh_mono h0mem humem hu
  linarith

/-- Quantitative diagonal rate for `(E_a - U) - (1 - a)/(4π)`. -/
theorem abs_EKernel_sub_UKernel_sub_le {R a τ : ℝ} (ha : 0 ≤ a) {x y : E3}
    (hD : 0 < cylDist R τ x y) :
    |EKernel R a τ x y - UKernel R τ x y - (1 - a) / (4 * Real.pi)| ≤
      a * |Real.sqrt (pFactor R τ) - 1| / (4 * Real.pi) +
        (a ^ 2 * pFactor R τ + 1) * cylDist R τ x y / (8 * Real.pi) := by
  have hDne : cylDist R τ x y ≠ 0 := hD.ne'
  set D := cylDist R τ x y
  set sp := Real.sqrt (pFactor R τ)
  have hsp : 0 ≤ sp := Real.sqrt_nonneg _
  have hu1 : 0 ≤ a * sp * D := by positivity
  have hb1 := exp_neg_sub_one_add_bounds hu1
  have hb2 := exp_neg_sub_one_add_bounds hD.le
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hpiD : (0 : ℝ) < 4 * Real.pi * D := by positivity
  have hdecomp :
      EKernel R a τ x y - UKernel R τ x y - (1 - a) / (4 * Real.pi) =
        a * (1 - sp) / (4 * Real.pi) +
          ((Real.exp (-(a * sp * D)) - 1 + a * sp * D) - (Real.exp (-D) - 1 + D)) /
            (4 * Real.pi * D) := by
    change Real.exp (-a * sp * D) / (4 * Real.pi * D) - Real.exp (-D) / (4 * Real.pi * D) -
        (1 - a) / (4 * Real.pi) = _
    have hpine : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hDne, hpine]
    ring
  rw [hdecomp]
  have hrem :
      |(Real.exp (-(a * sp * D)) - 1 + a * sp * D) - (Real.exp (-D) - 1 + D)| ≤
        ((a * sp * D) ^ 2 / 2 + D ^ 2 / 2) := by
    have h_abs1 : |Real.exp (-(a * sp * D)) - 1 + a * sp * D| ≤ (a * sp * D) ^ 2 / 2 := by
      rw [abs_of_nonneg hb1.1]; exact hb1.2
    have h_abs2 : |Real.exp (-D) - 1 + D| ≤ D ^ 2 / 2 := by
      rw [abs_of_nonneg hb2.1]; exact hb2.2
    exact (abs_sub _ _).trans (add_le_add h_abs1 h_abs2)
  have hsp_sq : sp ^ 2 = pFactor R τ := Real.sq_sqrt (Real.exp_pos _).le
  calc
    |a * (1 - sp) / (4 * Real.pi) +
        ((Real.exp (-(a * sp * D)) - 1 + a * sp * D) - (Real.exp (-D) - 1 + D)) /
          (4 * Real.pi * D)|
      ≤ |a * (1 - sp) / (4 * Real.pi)| +
          |((Real.exp (-(a * sp * D)) - 1 + a * sp * D) - (Real.exp (-D) - 1 + D)) /
            (4 * Real.pi * D)| := abs_add_le _ _
    _ ≤ a * |sp - 1| / (4 * Real.pi) +
          ((a * sp * D) ^ 2 / 2 + D ^ 2 / 2) / (4 * Real.pi * D) := by
      gcongr
      · rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hpi, abs_sub_comm]
      · rw [abs_div, abs_of_pos hpiD]
        exact div_le_div_of_nonneg_right hrem hpiD.le
    _ = a * |sp - 1| / (4 * Real.pi) + (a ^ 2 * pFactor R τ + 1) * D / (8 * Real.pi) := by
      have hpine : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp [hD.ne', hpine]
      rw [← hsp_sq]
      ring

/-- Scalar diagonal finite-part limit: `(E_a - U)(τ, y) → (1 - a) / (4π)` as `(τ, y) → (0, x)`
away from `(0, x)`. -/
theorem tendsto_EKernel_sub_UKernel_diagonal {R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (x : E3) :
    Tendsto (fun p : ℝ × E3 => EKernel R a p.1 x p.2 - UKernel R p.1 x p.2)
      (𝓝[≠] (0, x)) (𝓝 ((1 - a) / (4 * Real.pi))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hD_cont : Continuous fun p : ℝ × E3 => cylDist R p.1 x p.2 := by
    unfold cylDist cylDistSq
    fun_prop
  have hD0 : cylDist R 0 x x = 0 := by simp [cylDist, cylDistSq]
  have hp_cont : Continuous fun p : ℝ × E3 => pFactor R p.1 := by
    unfold pFactor; fun_prop
  have hp0 : pFactor R 0 = 1 := by simp [pFactor]
  have hbound_tendsto :
      Tendsto (fun p : ℝ × E3 =>
        a * |Real.sqrt (pFactor R p.1) - 1| / (4 * Real.pi) +
          (a ^ 2 * pFactor R p.1 + 1) * cylDist R p.1 x p.2 / (8 * Real.pi))
        (𝓝[≠] (0, x)) (𝓝 0) := by
    let g : ℝ × E3 → ℝ := fun p =>
      a * |Real.sqrt (pFactor R p.1) - 1| / (4 * Real.pi) +
        (a ^ 2 * pFactor R p.1 + 1) * cylDist R p.1 x p.2 / (8 * Real.pi)
    have hc : Continuous g := by dsimp [g]; fun_prop
    have hval : g (0, x) = 0 := by simp [g, hp0, hD0]
    have ht : Tendsto g (𝓝 (0, x)) (𝓝 (g (0, x))) := hc.tendsto (0, x)
    rw [hval] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hbound_tendsto
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hDpos : 0 < cylDist R p.1 x p.2 := by
    have hne : p.1 ≠ 0 ∨ p.2 ≠ x := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1 h.2)
    have hsq : 0 < p.1 ^ 2 + ‖x - p.2‖ ^ 2 := by
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
      · have hxy : x - p.2 ≠ 0 := sub_ne_zero.mpr h2.symm
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hxy))
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le hsq (sq_add_norm_sub_sq_le_cylDistSq hR p.1 x p.2))
  simpa [Real.norm_eq_abs] using abs_EKernel_sub_UKernel_sub_le ha hDpos

/-- Diagonal shift identity `B_R(a) = B_R(1) + (1 - a)/(4π)` directly from `E_1 - C → B_1`. -/
theorem tendsto_EKernel_sub_green_of_one {R a B1 : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (x : E3)
    (C : ℝ × E3 → ℝ)
    (h1 : Tendsto (fun p : ℝ × E3 => EKernel R 1 p.1 x p.2 - C p) (𝓝[≠] (0, x)) (𝓝 B1)) :
    Tendsto (fun p : ℝ × E3 => EKernel R a p.1 x p.2 - C p)
      (𝓝[≠] (0, x)) (𝓝 (B1 + (1 - a) / (4 * Real.pi))) := by
  have haU := tendsto_EKernel_sub_UKernel_diagonal hR ha x
  have h1U := tendsto_EKernel_sub_UKernel_diagonal hR (zero_le_one) x
  have hdiff :
      Tendsto (fun p : ℝ × E3 =>
        (EKernel R 1 p.1 x p.2 - C p) +
          ((EKernel R a p.1 x p.2 - UKernel R p.1 x p.2) -
            (EKernel R 1 p.1 x p.2 - UKernel R p.1 x p.2)))
        (𝓝[≠] (0, x)) (𝓝 (B1 + ((1 - a) / (4 * Real.pi) - (1 - 1) / (4 * Real.pi)))) :=
    h1.add (haU.sub h1U)
  convert hdiff using 2 <;> ring

/-- Exact residual mass decomposition `d_R(a) = d_∞(a) + (1/(4R^2) - 12 λ a B_R(1) + 96 λ^2 a^2 J_R(1))`. -/
theorem residualMass_eq_limiting_add_poly (R μ lam : ℝ) (B_R J_R : ℝ → ℝ) (a : ℝ)
    (hB : B_R a = B_R 1 + (1 - a) / (4 * Real.pi))
    (hJ : J_R a = J_R 1 - Real.log a / (16 * Real.pi ^ 2)) :
    residualMass R μ lam B_R J_R a =
      limitingResidualMass μ lam a +
        (1 / (4 * R ^ 2) - 12 * lam * a * B_R 1 + 96 * lam ^ 2 * a ^ 2 * J_R 1) := by
  unfold residualMass limitingResidualMass
  rw [hB, hJ]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Quadratic polynomial remainder `e_R(a) = d_R(a) - d_∞(a)` and uniform `O(R^{-2})` bounds
on `[0, A_max]` for `e_R` and all its `a`-derivatives. -/
def residualMassErrorPoly (R lam B1 J1 a : ℝ) : ℝ :=
  1 / (4 * R ^ 2) - 12 * lam * a * B1 + 96 * lam ^ 2 * a ^ 2 * J1

theorem residualMassErrorPoly_bounds {R lam B1 J1 Amax c : ℝ}
    (hR : 1 ≤ R) (hlam : 0 ≤ lam) (hA : 0 ≤ Amax) (hc : 0 ≤ c)
    (hBJ : |B1| + |J1| ≤ c / R ^ 2) :
    (∀ a ∈ Set.Icc (0 : ℝ) Amax,
      |residualMassErrorPoly R lam B1 J1 a| ≤
        (1 / 4 + 12 * lam * Amax * c + 96 * lam ^ 2 * Amax ^ 2 * c) / R ^ 2) ∧
    (∀ a ∈ Set.Icc (0 : ℝ) Amax,
      |deriv (residualMassErrorPoly R lam B1 J1) a| ≤
        (12 * lam * c + 192 * lam ^ 2 * Amax * c) / R ^ 2) ∧
    (∀ a : ℝ,
      |deriv (deriv (residualMassErrorPoly R lam B1 J1)) a| ≤
        (192 * lam ^ 2 * c) / R ^ 2) := by
  have hB : |B1| ≤ c / R ^ 2 := le_trans (le_add_of_nonneg_right (abs_nonneg J1)) hBJ
  have hJ : |J1| ≤ c / R ^ 2 := le_trans (le_add_of_nonneg_left (abs_nonneg B1)) hBJ
  have hd1 : ∀ a : ℝ, deriv (residualMassErrorPoly R lam B1 J1) a =
      -12 * lam * B1 + 192 * lam ^ 2 * J1 * a := by
    intro a
    unfold residualMassErrorPoly
    have h0 : HasDerivAt (fun _ : ℝ => 1 / (4 * R ^ 2)) 0 a := hasDerivAt_const a _
    have h1 : HasDerivAt (fun s : ℝ => 12 * lam * s * B1) (12 * lam * B1) a := by
      convert ((hasDerivAt_id' a).const_mul (12 * lam)).mul_const B1 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => 96 * lam ^ 2 * s ^ 2 * J1) (192 * lam ^ 2 * J1 * a) a := by
      convert (((hasDerivAt_pow 2 a).const_mul (96 * lam ^ 2)).mul_const J1) using 1
      ring
    exact ((h0.sub h1).add h2).deriv.trans (by ring)
  have hd2 : ∀ a : ℝ, deriv (deriv (residualMassErrorPoly R lam B1 J1)) a =
      192 * lam ^ 2 * J1 := by
    intro a
    have heq : deriv (residualMassErrorPoly R lam B1 J1) =
        fun s : ℝ => -12 * lam * B1 + 192 * lam ^ 2 * J1 * s := funext hd1
    rw [heq]
    have h0 : HasDerivAt (fun _ : ℝ => -12 * lam * B1) 0 a := hasDerivAt_const a _
    have h1 : HasDerivAt (fun s : ℝ => 192 * lam ^ 2 * J1 * s) (192 * lam ^ 2 * J1) a := by
      simpa using (hasDerivAt_id' a).const_mul (192 * lam ^ 2 * J1)
    exact (h0.add h1).deriv.trans (by ring)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    unfold residualMassErrorPoly
    have ha_abs : |a| ≤ Amax := by rw [abs_of_nonneg ha.1]; exact ha.2
    have ha2 : a ^ 2 ≤ Amax ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hA]; exact ha_abs)
    calc
      |1 / (4 * R ^ 2) - 12 * lam * a * B1 + 96 * lam ^ 2 * a ^ 2 * J1|
        ≤ |1 / (4 * R ^ 2) - 12 * lam * a * B1| + |96 * lam ^ 2 * a ^ 2 * J1| := abs_add_le _ _
      _ ≤ |1 / (4 * R ^ 2)| + |12 * lam * a * B1| + |96 * lam ^ 2 * a ^ 2 * J1| :=
        add_le_add_left (abs_sub _ _) _
      _ = 1 / (4 * R ^ 2) + 12 * lam * |a| * |B1| + 96 * lam ^ 2 * a ^ 2 * |J1| := by
        have h1 : 0 ≤ 1 / (4 * R ^ 2) := by positivity
        have h2 : 0 ≤ 12 * lam := by positivity
        have h3 : 0 ≤ 96 * lam ^ 2 * a ^ 2 := by positivity
        rw [abs_of_nonneg h1, abs_mul, abs_mul, abs_of_nonneg h2,
          abs_mul, abs_of_nonneg h3]
      _ ≤ 1 / (4 * R ^ 2) + 12 * lam * Amax * (c / R ^ 2) +
            96 * lam ^ 2 * Amax ^ 2 * (c / R ^ 2) := by
        gcongr
      _ = (1 / 4 + 12 * lam * Amax * c + 96 * lam ^ 2 * Amax ^ 2 * c) / R ^ 2 := by
        have hRne : R ≠ 0 := by linarith
        field_simp [hRne]
  · intro a ha
    rw [hd1 a]
    have ha_abs : |a| ≤ Amax := by rw [abs_of_nonneg ha.1]; exact ha.2
    calc
      |-12 * lam * B1 + 192 * lam ^ 2 * J1 * a|
        ≤ |-12 * lam * B1| + |192 * lam ^ 2 * J1 * a| := abs_add_le _ _
      _ = 12 * lam * |B1| + 192 * lam ^ 2 * |J1| * |a| := by
        have h1 : 0 ≤ 12 * lam := by positivity
        have h2 : 0 ≤ 192 * lam ^ 2 := by positivity
        rw [show -12 * lam * B1 = -(12 * lam * B1) by ring, abs_neg, abs_mul,
          abs_of_nonneg h1, abs_mul, abs_mul, abs_of_nonneg h2]
      _ ≤ 12 * lam * (c / R ^ 2) + 192 * lam ^ 2 * (c / R ^ 2) * Amax := by gcongr
      _ = (12 * lam * c + 192 * lam ^ 2 * Amax * c) / R ^ 2 := by ring
  · intro a
    rw [hd2 a, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 192 * lam ^ 2)]
    calc
      192 * lam ^ 2 * |J1| ≤ 192 * lam ^ 2 * (c / R ^ 2) := by gcongr
      _ = (192 * lam ^ 2 * c) / R ^ 2 := by ring

/-- Exact chart cancellation from Section 16 (`match:section`) using the Section 10 formulas. -/
theorem residualMass_chart_cancellation {R μ lam a p : ℝ} (hR : R ≠ 0) (hp : p ≠ 0)
    (B_R J_R : ℝ → ℝ)
    (hBa : B_R a = B_R 1 + (1 - a) / (4 * Real.pi))
    (hBp : B_R p = B_R 1 + (1 - p) / (4 * Real.pi))
    (hJa : J_R a = J_R 1 - Real.log a / (16 * Real.pi ^ 2))
    (hJp : J_R p = J_R 1 - Real.log p / (16 * Real.pi ^ 2))
    (ha_pos : 0 < a) (hp_pos : 0 < p) :
    p⁻¹ ^ 2 * (1 - 1 / (4 * R ^ 2)) - 1 + p⁻¹ ^ 2 * residualMass R μ lam B_R J_R a +
      12 * lam * (a / p) * (B_R p / p) - 96 * lam ^ 2 * (a / p) ^ 2 * J_R p =
      limitingResidualMass μ lam (a / p) := by
  unfold residualMass limitingResidualMass
  rw [hBa, hBp, hJa, hJp, Real.log_div ha_pos.ne' hp_pos.ne']
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hR, hp, hpi]
  ring

end Ordered.FiniteParts
