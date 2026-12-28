-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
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
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

-- Section 24 from invariant slab probabilities and equivariant transfers.

/-!
# Signed angular estimates for one adjacent pair of slab states (Section 24)

* `sine_le_correlation` bounds the signed integral for a single measure-preserving map.
* `angular_of_fourier` uses the scalar mode expansions and transfer bounds.
* `Rotation.angular` proves these expansions from a strongly continuous circle action.
* `SlabRotation.angular` combines both inequalities for a nonnegative amplitude.
* `sl_angular` and `sl_angular_pair` take the two marginal laws or their joint law.

The input about the physical transfer consists of equivariance and the bound `rate α n`
on the space of vectors transforming by character `n`. The angular projection is constructed
by integration against the conjugate character. No decomposition is required as input.
-/

@[expose] public section
noncomputable section
namespace Ordered.Angular

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Real

/-- Unit complex phase at a real angle in radians. -/
def wave (u : ℝ) : ℂ := Complex.exp (u * Complex.I)

@[simp] lemma norm_wave (u : ℝ) : ‖wave u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I u

@[simp] lemma im_wave (u : ℝ) : (wave u).im = Real.sin u :=
  Complex.exp_ofReal_mul_I_im u

lemma conj_wave_mul (u v : ℝ) : conj (wave u) * wave v = wave (v - u) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring_nf

/-- The amplitude can vanish, so there is no division by it anywhere in the projection. -/
def phasor (a u : ℝ) : ℂ := a * wave u

lemma norm_phasor {a : ℝ} (ha : 0 ≤ a) (u : ℝ) : ‖phasor a u‖ = a := by
  rw [phasor, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

lemma phasor_inner_im (a b u v : ℝ) :
    (⟪phasor a u, phasor b v⟫_ℂ).im = a * b * Real.sin (v - u) := by
  have h : ⟪phasor a u, phasor b v⟫_ℂ = ((a * b : ℝ) : ℂ) * wave (v - u) := by
    rw [RCLike.inner_apply, phasor, phasor, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
      ← conj_wave_mul]
    ring
  rw [h, Complex.im_ofReal_mul, im_wave]

/-- Project onto the perpendicular to the second ray. -/
lemma projection (a b u v : ℝ) :
    |a * Real.sin (v - u)| ≤ ‖phasor a u - phasor b v‖ := by
  have h := Complex.abs_im_le_norm (⟪wave v, phasor a u - phasor b v⟫_ℂ)
  refine le_trans (b := |(⟪wave v, phasor a u - phasor b v⟫_ℂ).im|) ?_
    (h.trans ((norm_inner_le_norm _ _).trans (by rw [norm_wave, one_mul])))
  have hv : wave v = phasor 1 v := by simp [phasor]
  rw [hv, inner_sub_right, Complex.sub_im, phasor_inner_im, phasor_inner_im, sub_self,
    Real.sin_zero, mul_zero, sub_zero, one_mul, ← neg_sub v u, Real.sin_neg, mul_neg, abs_neg]

lemma projection_sq (a b u v : ℝ) :
    a ^ 2 * Real.sin (v - u) ^ 2 ≤ ‖phasor a u - phasor b v‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (projection a b u v) 2

/-- Both factors of the error are bounded pointwise by the displacement. -/
lemma pointwise_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    |a ^ 2 * Real.sin (v - u) - (⟪phasor a u, phasor b v⟫_ℂ).im| ≤
      ‖phasor a u - phasor b v‖ ^ 2 := by
  have hab := abs_norm_sub_norm_le (phasor a u) (phasor b v)
  rw [norm_phasor ha, norm_phasor hb] at hab
  rw [phasor_inner_im, show a ^ 2 * Real.sin (v - u) - a * b * Real.sin (v - u) =
    (a - b) * (a * Real.sin (v - u)) by ring, abs_mul, sq]
  exact mul_le_mul hab (projection a b u v) (abs_nonneg _) (norm_nonneg _)

lemma trig_bound (u : ℝ) :
    |Real.sin u| + ‖1 - wave u‖ ^ 2 ≤ 5 * min |u| 1 := by
  rcases le_total |u| 1 with hu | hu
  · rw [min_eq_left hu]
    have h : ‖1 - wave u‖ ≤ |u| := by
      rw [norm_sub_rev, wave, mul_comm, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have hs : ‖1 - wave u‖ ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [abs_nonneg u, Real.abs_sin_le_abs (x := u)]
  · rw [min_eq_right hu]
    have h := norm_sub_le (1 : ℂ) (wave u)
    rw [norm_one, norm_wave] at h
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2, Real.abs_sin_le_one u]

lemma exp_gap_bound (u : ℝ) :
    (1 - Real.exp (-1 / 2)) * min |u| 1 ≤ 1 - Real.exp (-|u| / 2) := by
  rcases le_total |u| 1 with hu | hu
  · rw [min_eq_left hu]
    have h := convexOn_exp.2 (Set.mem_univ (-1 / 2 : ℝ)) (Set.mem_univ (0 : ℝ))
      (abs_nonneg u) (sub_nonneg.mpr hu) (by ring)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Real.exp_zero, show |u| * (-1 / 2) = -|u| / 2 by ring] at h
    linarith
  · rw [min_eq_right hu, mul_one]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _

/-- The constant in (sl:angular). -/
def C₀ : ℝ := 10 / (1 - Real.exp (-1 / 2))

lemma gap_pos : 0 < 1 - Real.exp (-1 / 2) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

lemma C₀_pos : 0 < C₀ := div_pos (by norm_num) gap_pos

lemma scalar_bound (u : ℝ) :
    |Real.sin u| + ‖1 - wave u‖ ^ 2 ≤ C₀ / 2 * (1 - Real.exp (-|u| / 2)) := by
  refine (trig_bound u).trans ?_
  calc
    _ = C₀ / 2 * ((1 - Real.exp (-1 / 2)) * min |u| 1) := by
      unfold C₀
      rw [← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ gap_pos.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_gap_bound u) (half_pos C₀_pos).le

section Slab

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a θ : X → ℝ} {U : X → X}

/-- The signed expectation under the marginal with density `a²` in the base measure. -/
def sine (μ : Measure X) (a θ : X → ℝ) (U : X → X) : ℝ :=
  ∫ x, a x ^ 2 * Real.sin (θ (U x) - θ x) ∂μ

lemma phasor_memLp (ha : MemLp a 2 μ) (hθ : Measurable θ) :
    MemLp (fun x ↦ phasor (a x) (θ x)) 2 μ := by
  refine ha.congr_norm ?_ (ae_of_all _ fun x ↦ by simp [phasor])
  have hm := ha.aestronglyMeasurable.aemeasurable
  unfold phasor wave
  apply AEMeasurable.aestronglyMeasurable
  fun_prop

/-- The actual complex vector `a exp(i θ)` on a slab. -/
def state (ha : MemLp a 2 μ) (hθ : Measurable θ) : Lp ℂ 2 μ :=
  (phasor_memLp ha hθ).toLp _

lemma state_ae (ha : MemLp a 2 μ) (hθ : Measurable θ) :
    state ha hθ =ᵐ[μ] (fun x ↦ phasor (a x) (θ x)) :=
  (phasor_memLp ha hθ).coeFn_toLp

lemma l2_sq (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g g)]
  simp only [inner_self_eq_norm_sq]

lemma state_norm_sq (ha : MemLp a 2 μ) (hθ : Measurable θ) :
    ‖state ha hθ‖ ^ 2 = ∫ x, a x ^ 2 ∂μ := by
  rw [l2_sq]
  refine integral_congr_ae ?_
  filter_upwards [state_ae ha hθ] with x hx
  simp [hx, phasor]

lemma state_unit (ha : MemLp a 2 μ) (hθ : Measurable θ)
    (hmass : ∫ x, a x ^ 2 ∂μ = 1) : ‖state ha hθ‖ = 1 := by
  have h := (state_norm_sq ha hθ).trans hmass
  nlinarith [norm_nonneg (state ha hθ)]

lemma rotated_state_ae (ha : MemLp a 2 μ) (hθ : Measurable θ)
    (hU : MeasurePreserving U μ μ) :
    Lp.compMeasurePreserving U hU (state ha hθ) =ᵐ[μ]
      (fun x ↦ phasor (a (U x)) (θ (U x))) :=
  (Lp.coeFn_compMeasurePreserving _ _).trans
    (hU.quasiMeasurePreserving.ae_eq_comp (state_ae ha hθ))

lemma imaginary_eq_integral (ha : MemLp a 2 μ) (hθ : Measurable θ)
    (hU : MeasurePreserving U μ μ) :
    let g := state ha hθ
    let Ug := Lp.compMeasurePreserving U hU g
    (⟪g, Ug⟫_ℂ).im = ∫ x, a x * a (U x) * Real.sin (θ (U x) - θ x) ∂μ := by
  intro g Ug
  change RCLike.im ⟪g, Ug⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def, ← integral_im (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g Ug)]
  refine integral_congr_ae ?_
  filter_upwards [state_ae ha hθ, rotated_state_ae ha hθ hU] with x hx hy
  dsimp only [Ug, g]
  rw [hx, hy]
  exact phasor_inner_im _ _ _ _

lemma displacement_eq_integral (ha : MemLp a 2 μ) (hθ : Measurable θ)
    (hU : MeasurePreserving U μ μ) :
    let g := state ha hθ
    let Ug := Lp.compMeasurePreserving U hU g
    ‖g - Ug‖ ^ 2 = ∫ x, ‖phasor (a x) (θ x) - phasor (a (U x)) (θ (U x))‖ ^ 2 ∂μ := by
  intro g Ug
  rw [l2_sq]
  refine integral_congr_ae ?_
  filter_upwards [state_ae ha hθ, rotated_state_ae ha hθ hU, Lp.coeFn_sub g Ug] with x hx hy hz
  simp only [hz, Pi.sub_apply, Ug, g, hx, hy]

/-- Integrate the pointwise projection error before taking absolute values of the
two signed integrals. This keeps the coefficient of the squared displacement equal to one. -/
theorem sine_error (ha : MemLp a 2 μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hθ : Measurable θ) (hU : MeasurePreserving U μ μ) :
    let g := state ha hθ
    let Ug := Lp.compMeasurePreserving U hU g
    |sine μ a θ U - (⟪g, Ug⟫_ℂ).im| ≤ ‖g - Ug‖ ^ 2 := by
  intro g Ug
  have hs : Integrable (fun x ↦ a x ^ 2 * Real.sin (θ (U x) - θ x)) μ :=
    ha.integrable_sq.mul_bdd (Real.continuous_sin.measurable.comp
      ((hθ.comp hU.measurable).sub hθ)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.abs_sin_le_one _)
  have hinner := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) g Ug
  change |sine μ a θ U - RCLike.im ⟪g, Ug⟫_ℂ| ≤ _
  rw [sine, MeasureTheory.L2.inner_def, ← integral_im hinner,
    ← integral_sub hs hinner.im, ← Real.norm_eq_abs, l2_sq]
  apply norm_integral_le_of_norm_le
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g - Ug))).mp (Lp.memLp _))
  have hg : g =ᵐ[μ] (fun x ↦ phasor (a x) (θ x)) := state_ae ha hθ
  have hug : Ug =ᵐ[μ] (fun x ↦ phasor (a (U x)) (θ (U x))) := rotated_state_ae ha hθ hU
  filter_upwards [hg, hug, Lp.coeFn_sub g Ug, hpos, hU.quasiMeasurePreserving.ae hpos]
    with x hx hy hz hp hq
  simp only [hz, Pi.sub_apply, hx, hy]
  exact pointwise_error hp hq _ _

/-- The first line of (sl:angular). No boundedness of the observable or amplitude is needed. -/
theorem sine_le_correlation (ha : MemLp a 2 μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hθ : Measurable θ) (hU : MeasurePreserving U μ μ) :
    let g := state ha hθ
    let Ug := Lp.compMeasurePreserving U hU g
    |sine μ a θ U| ≤ |(⟪g, Ug⟫_ℂ).im| + ‖g - Ug‖ ^ 2 := by
  intro g Ug
  have herr : |sine μ a θ U - (⟪g, Ug⟫_ℂ).im| ≤ ‖g - Ug‖ ^ 2 :=
    sine_error ha hpos hθ hU
  linarith [abs_sub_abs_le_abs_sub (sine μ a θ U) (⟪g, Ug⟫_ℂ).im]

end Slab

/-! ## Fourier analysis of the circle action

The Hilbert space need not be a space of functions on the circle. We apply scalar Fourier
inversion on the circle to the matrix coefficients of the action. Orthogonality gives
the absolute summability needed for inversion at a prescribed angle.
-/

abbrev Angle := AddCircle (2 * π)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma fourier_radians (n : ℤ) (α : ℝ) :
    AddCircle.fourier n (α : Angle) = wave (α * n) := by
  rw [AddCircle.fourier_coe_apply, wave]
  congr 1
  push_cast
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff (mul_ne_zero (by norm_num) hπ)]
  ring

lemma character_add (n : ℤ) (s t : Angle) :
    AddCircle.fourier n (s + t) = AddCircle.fourier n s * AddCircle.fourier n t := by
  simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma character_neg (n : ℤ) (t : Angle) :
    AddCircle.fourier n (-t) = conj (AddCircle.fourier n t) := by
  rw [← AddCircle.fourier_neg, AddCircle.fourier_apply, AddCircle.fourier_apply, neg_smul, smul_neg]

/-- A strongly continuous circle action on a complex Hilbert space. -/
structure Rotation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : Angle → H →ₗᵢ[ℂ] H
  zero : ∀ x, act 0 x = x
  add : ∀ s t x, act s (act t x) = act (s + t) x
  continuous : ∀ x, Continuous (fun t ↦ act t x)

namespace Rotation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (R : Rotation H)

/-- Character space membership, with no restriction on the multiplicity. -/
def IsMode (n : ℤ) (x : H) : Prop := ∀ t, R.act t x = AddCircle.fourier n t • x

/-- The angular projection of `x` is the vector Fourier coefficient of its orbit. -/
def mode (x : H) (n : ℤ) : H := AddCircle.fourierCoeff (fun t ↦ R.act t x) n

omit [CompleteSpace H] in
lemma integrable_orbit (x : H) (n : ℤ) :
    Integrable (fun t ↦ AddCircle.fourier (-n) t • R.act t x) AddCircle.haarAddCircle :=
  ((R.continuous x).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (.of_compactSpace _)).fourier_smul (-n)

lemma mode_isMode (x : H) (n : ℤ) : R.IsMode n (R.mode x n) := by
  intro t
  unfold mode AddCircle.fourierCoeff
  rw [← LinearIsometry.integral_comp_comm, ← integral_smul]
  conv_rhs => rw [← integral_add_left_eq_self _ t]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [map_smul, R.add, character_add, smul_smul, ← mul_assoc, ← AddCircle.fourier_add,
    add_neg_cancel, AddCircle.fourier_zero, one_mul]

/-- The scalar orbit matrix coefficient used for Fourier inversion. -/
def matrix (x y : H) : C(Angle, ℂ) :=
  ⟨fun t ↦ ⟪x, R.act t y⟫_ℂ, continuous_const.inner (R.continuous y)⟩

lemma coeff_matrix (x y : H) (n : ℤ) :
    AddCircle.fourierCoeff (R.matrix x y) n = ⟪x, R.mode y n⟫_ℂ := by
  unfold mode AddCircle.fourierCoeff
  rw [← integral_inner (𝕜 := ℂ) (R.integrable_orbit y n)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [inner_smul_right]
  rfl

lemma inner_mode_of_isMode {x : H} {m : ℤ} (hx : R.IsMode m x) (y : H) (n : ℤ) :
    ⟪x, R.mode y n⟫_ℂ = if n = m then ⟪x, y⟫_ℂ else 0 := by
  have heq : ⇑(R.matrix x y) = (fun t ↦ ⟪x, y⟫_ℂ * AddCircle.fourier m t) := by
    funext t
    change ⟪x, R.act t y⟫_ℂ = _
    have h := (R.act t).inner_map_map (R.act (-t) x) y
    rw [R.add, add_neg_cancel, R.zero, hx (-t), character_neg, inner_smul_left,
      starRingEnd_self_apply, mul_comm] at h
    exact h
  rw [← R.coeff_matrix, heq, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier,
    Pi.single_apply]
  split <;> simp

lemma inner_mode (x y : H) (n : ℤ) :
    ⟪x, R.mode y n⟫_ℂ = ⟪R.mode x n, R.mode y n⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_conj_symm (R.mode x n),
    R.inner_mode_of_isMode (R.mode_isMode y n), ite_eq_left rfl]

lemma remainder_sq (x : H) (s : Finset ℤ) :
    ‖(∑ n ∈ s, R.mode x n) - x‖ ^ 2 = ‖x‖ ^ 2 - ∑ n ∈ s, ‖R.mode x n‖ ^ 2 := by
  let z := ∑ n ∈ s, R.mode x n
  have hinner : ⟪z, z⟫_ℂ = ⟪z, x⟫_ℂ := by
    change ⟪∑ n ∈ s, R.mode x n, z⟫_ℂ = ⟪∑ n ∈ s, R.mode x n, x⟫_ℂ
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    unfold z
    rw [inner_sum]
    simp only [R.inner_mode_of_isMode (R.mode_isMode x n), Finset.sum_ite_eq', ite_eq_left hn]
  have hnorm : (∑ n ∈ s, ‖R.mode x n‖ ^ 2) = ‖z‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) z, hinner, inner_re_symm]
    unfold z
    rw [inner_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [R.inner_mode, inner_self_eq_norm_sq]
  change ‖z - x‖ ^ 2 = _
  rw [norm_sub_sq (𝕜 := ℂ), ← hinner, inner_self_eq_norm_sq, hnorm]
  ring

lemma bessel (x : H) (s : Finset ℤ) : ∑ n ∈ s, ‖R.mode x n‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  sub_nonneg.mp ((R.remainder_sq x s) ▸ sq_nonneg _)

lemma summable_mode_sq (x : H) : Summable (fun n ↦ ‖R.mode x n‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (R.bessel x)

lemma summable_coeff_matrix (x y : H) : Summable (AddCircle.fourierCoeff (R.matrix x y)) := by
  refine Summable.of_norm_bounded ((R.summable_mode_sq x).add (R.summable_mode_sq y)) ?_
  intro n
  rw [R.coeff_matrix, R.inner_mode]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖R.mode x n‖ - ‖R.mode y n‖)]

/-- Fourier expansion at every angle, including zero. -/
theorem hasSum_matrix (x y : H) (t : Angle) :
    HasSum (fun n ↦ ⟪R.mode x n, R.mode y n⟫_ℂ * AddCircle.fourier n t) ⟪x, R.act t y⟫_ℂ := by
  have h := AddCircle.hasSum_fourier_series_apply_of_summable (R.summable_coeff_matrix x y) t
  have hc (n : ℤ) := (R.coeff_matrix x y n).trans (R.inner_mode x y n)
  simp only [hc, smul_eq_mul] at h
  exact h

theorem hasSum_inner (x y : H) :
    HasSum (fun n ↦ ⟪R.mode x n, R.mode y n⟫_ℂ) ⟪x, y⟫_ℂ := by
  simpa only [R.zero, AddCircle.fourier_eval_zero, mul_one] using R.hasSum_matrix x y 0

theorem parseval (x : H) : HasSum (fun n ↦ ‖R.mode x n‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (RCLike.reCLM (K := ℂ)).hasSum (R.hasSum_inner x x)
  simpa only [RCLike.reCLM_apply, inner_self_eq_norm_sq] using h

/-- The orthogonal expansion itself converges unconditionally in the Hilbert space. -/
theorem hasSum_mode (x : H) : HasSum (R.mode x) x := by
  have h := R.parseval x
  unfold HasSum at h ⊢
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).sub h).sqrt
  simpa only [← R.remainder_sq, sub_self, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs

omit [CompleteSpace H] in
lemma mode_sub (x y : H) (n : ℤ) :
    R.mode (x - y) n = R.mode x n - R.mode y n := by
  unfold mode AddCircle.fourierCoeff
  simp only [map_sub, smul_sub]
  exact integral_sub (R.integrable_orbit x n) (R.integrable_orbit y n)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (S : Rotation K)

/-- An equivariant transfer sends each character projection to the same projection. -/
lemma mode_map (L : K →L[ℂ] H) (hcomm : ∀ t y, R.act t (L y) = L (S.act t y))
    (y : K) (n : ℤ) : R.mode (L y) n = L (S.mode y n) := by
  unfold mode AddCircle.fourierCoeff
  rw [← L.integral_comp_comm (S.integrable_orbit y n)]
  simp only [map_smul, hcomm]

lemma mode_act (x : H) (t : Angle) (n : ℤ) :
    R.mode (R.act t x) n = AddCircle.fourier n t • R.mode x n := by
  have hcomm : ∀ s y, R.act s (R.act t y) = R.act t (R.act s y) := by
    intro s y
    rw [R.add, R.add, add_comm]
  exact (R.mode_map R (R.act t).toContinuousLinearMap hcomm x n).trans (R.mode_isMode x n t)

theorem hasSum_imaginary (x : H) (α : ℝ) :
    HasSum (fun n ↦ ‖R.mode x n‖ ^ 2 * Real.sin (α * n)) (⟪x, R.act α x⟫_ℂ).im := by
  refine (Complex.imCLM.hasSum (R.hasSum_matrix x x α)).congr_fun fun n ↦ ?_
  rw [Complex.imCLM_apply, fourier_radians, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, Complex.im_ofReal_mul, im_wave]

theorem hasSum_displacement (x : H) (α : ℝ) :
    HasSum (fun n : ℤ ↦ ‖1 - wave (α * n)‖ ^ 2 * ‖R.mode x n‖ ^ 2) (‖x - R.act α x‖ ^ 2) := by
  refine (R.parseval (x - R.act α x)).congr_fun fun n ↦ ?_
  rw [R.mode_sub, R.mode_act, fourier_radians, ← mul_pow, ← norm_smul, sub_smul, one_smul]

theorem hasSum_transfer (L : K →L[ℂ] H) (hcomm : ∀ t y, R.act t (L y) = L (S.act t y))
    (x : H) (y : K) :
    HasSum (fun n ↦ (⟪R.mode x n, L (S.mode y n)⟫_ℂ).re) (⟪x, L y⟫_ℂ).re := by
  refine (Complex.reCLM.hasSum (R.hasSum_inner x (L y))).congr_fun fun n ↦ ?_
  rw [Complex.reCLM_apply, R.mode_map S L hcomm]

end Rotation

/-! ## Comparison of the mode sums -/

/-- Transfer norm bound on character `n` across a gap of log width at least `α / 2`. -/
def rate (α : ℝ) (n : ℤ) : ℝ := Real.exp (-α * |(n : ℝ)| / 2)

lemma rate_pos (α : ℝ) (n : ℤ) : 0 < rate α n := Real.exp_pos _

lemma rate_le_one {α : ℝ} (hα : 0 ≤ α) (n : ℤ) : rate α n ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (abs_nonneg _)) (by norm_num)

lemma scalar_mode_bound {α : ℝ} (hα : 0 ≤ α) (n : ℤ) :
    |Real.sin (α * n)| + ‖1 - wave (α * n)‖ ^ 2 ≤ C₀ / 2 * (1 - rate α n) := by
  simpa only [abs_mul, abs_of_nonneg hα, neg_mul, rate] using scalar_bound (α * n)

section Comparison

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] {α : ℝ}

/-- The left vector's squared mode norms weighted by the transfer loss. -/
def loss (α : ℝ) (x : ℤ → H) : ℝ := ∑' n, (1 - rate α n) * ‖x n‖ ^ 2

omit [InnerProductSpace ℂ H] in
lemma hasSum_loss (hα : 0 ≤ α) {x : ℤ → H} (hx : HasSum (fun n ↦ ‖x n‖ ^ 2) 1) :
    HasSum (fun n ↦ (1 - rate α n) * ‖x n‖ ^ 2) (loss α x) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (sub_nonneg.mpr (rate_le_one hα n)) (sq_nonneg _))
    (fun n ↦ mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (rate_pos α n).le)) hx.summable

lemma mode_defect (hα : 0 ≤ α) (n : ℤ) (x : H) (y : K) (L : K →L[ℂ] H)
    (hL : ‖L y‖ ≤ rate α n * ‖y‖) :
    (1 - rate α n) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (⟪x, L y⟫_ℂ).re := by
  have hxy : (⟪x, L y⟫_ℂ).re ≤ ‖x‖ * (rate α n * ‖y‖) :=
    (re_inner_le_norm (𝕜 := ℂ) x (L y)).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  linarith only [hxy, mul_nonneg (rate_pos α n).le (sq_nonneg (‖x‖ - ‖y‖)),
    mul_nonneg (sub_nonneg.mpr (rate_le_one hα n)) (sq_nonneg ‖y‖)]

/-- The transfer deficit controls the weighted angular energy of the first vector. -/
theorem transfer_gap (hα : 0 ≤ α) {x : ℤ → H} {y : ℤ → K} {B : ℝ}
    (hx : HasSum (fun n ↦ ‖x n‖ ^ 2) 1) (hy : HasSum (fun n ↦ ‖y n‖ ^ 2) 1)
    (L : K →L[ℂ] H) (hL : ∀ n, ‖L (y n)‖ ≤ rate α n * ‖y n‖)
    (hB : HasSum (fun n ↦ (⟪x n, L (y n)⟫_ℂ).re) B) :
    loss α x / 2 ≤ 1 - B := by
  have h := hasSum_le (fun n ↦ mode_defect hα n (x n) (y n) L (hL n))
    (hasSum_loss hα hx) ((hx.add hy).sub (hB.mul_left 2))
  linarith

omit [InnerProductSpace ℂ H] in
/-- Compare the signed correlation and the squared displacement simultaneously.
The comparison includes convergence, so a divergent `tsum` cannot give a vacuous estimate. -/
theorem rotation_bound (hα : 0 ≤ α) {x : ℤ → H} {A D : ℝ}
    (hx : HasSum (fun n ↦ ‖x n‖ ^ 2) 1)
    (hA : HasSum (fun n ↦ ‖x n‖ ^ 2 * Real.sin (α * n)) A)
    (hD : HasSum (fun n : ℤ ↦ ‖1 - wave (α * n)‖ ^ 2 * ‖x n‖ ^ 2) D) :
    |A| + D ≤ C₀ / 2 * loss α x := by
  rw [← le_sub_iff_add_le, ← Real.norm_eq_abs]
  refine hA.norm_le_of_bounded (((hasSum_loss hα hx).mul_left (C₀ / 2)).sub hD) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right (scalar_mode_bound hα n) (sq_nonneg ‖x n‖)]

/-- The second inequality of (sl:angular), given only the indicated Fourier expansions. -/
theorem angular_of_fourier (hα : 0 ≤ α) {x : ℤ → H} {y : ℤ → K} {A D B : ℝ}
    (hx : HasSum (fun n ↦ ‖x n‖ ^ 2) 1) (hy : HasSum (fun n ↦ ‖y n‖ ^ 2) 1)
    (L : K →L[ℂ] H) (hL : ∀ n, ‖L (y n)‖ ≤ rate α n * ‖y n‖)
    (hB : HasSum (fun n ↦ (⟪x n, L (y n)⟫_ℂ).re) B)
    (hA : HasSum (fun n ↦ ‖x n‖ ^ 2 * Real.sin (α * n)) A)
    (hD : HasSum (fun n : ℤ ↦ ‖1 - wave (α * n)‖ ^ 2 * ‖x n‖ ^ 2) D) :
    |A| + D ≤ C₀ * (1 - B) := by
  refine (rotation_bound hα hx hA hD).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (transfer_gap hα hx hy L hL hB) C₀_pos.le

end Comparison

namespace Rotation

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (R : Rotation H) (S : Rotation K)

/-- Angular estimate from two unit vectors and the equivariant transfer norm bounds alone. -/
theorem angular {α : ℝ} (hα : 0 ≤ α) {x : H} {y : K} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (L : K →L[ℂ] H) (hcomm : ∀ s z, R.act s (L z) = L (S.act s z))
    (hmode : ∀ n z, S.IsMode n z → ‖L z‖ ≤ rate α n * ‖z‖) :
    |(⟪x, R.act α x⟫_ℂ).im| + ‖x - R.act α x‖ ^ 2 ≤ C₀ * (1 - (⟪x, L y⟫_ℂ).re) := by
  have hx' := R.parseval x
  have hy' := S.parseval y
  rw [hx, one_pow] at hx'
  rw [hy, one_pow] at hy'
  exact angular_of_fourier hα hx' hy' L (fun n ↦ hmode n _ (S.mode_isMode y n))
    (R.hasSum_transfer S L hcomm x y) (R.hasSum_imaginary x α) (R.hasSum_displacement x α)

end Rotation

/-! ## The invariant slab and its marginal -/

/-- Rotation of the slab variables, acting on observables by composition. -/
structure SlabRotation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] where
  U : Angle → X → X
  preserves : ∀ s, MeasurePreserving (U s) μ μ
  zero : U 0 = id
  add : ∀ s t, U (s + t) = U t ∘ U s
  continuous : ∀ g : Lp ℂ 2 μ, Continuous (fun s ↦ Lp.compMeasurePreserving (U s) (preserves s) g)

namespace SlabRotation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma comp_congr {U V : X → X} (hU : MeasurePreserving U μ μ)
    (hV : MeasurePreserving V μ μ) (h : U = V) (g : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving U hU g = Lp.compMeasurePreserving V hV g := by
  subst V
  rfl

/-- The unitary circle representation of an invariant slab probability. -/
def rotation (R : SlabRotation μ) : Rotation (Lp ℂ 2 μ) where
  act s := Lp.compMeasurePreservingₗᵢ ℂ (R.U s) (R.preserves s)
  zero g := (comp_congr (R.preserves 0) (.id μ) R.zero g).trans
    (Lp.compMeasurePreserving_id_apply g)
  add s t g := (Lp.compMeasurePreserving_comp_apply g (R.preserves t) (R.preserves s)).symm.trans
    (comp_congr _ _ (R.add s t).symm g)
  continuous := R.continuous

/-- On regular Borel slabs, continuity of the underlying circle action gives the required
strong continuity of composition in `L²`. -/
def ofContinuous [TopologicalSpace X] [BorelSpace X] [R1Space X] [μ.InnerRegularCompactLTTop]
    (U : C(Angle, C(X, X))) (hU : ∀ s, MeasurePreserving (U s) μ μ)
    (hzero : ⇑(U 0) = id) (hadd : ∀ s t, ⇑(U (s + t)) = U t ∘ U s) : SlabRotation μ where
  U s := U s
  preserves := hU
  zero := hzero
  add := hadd
  continuous g := continuous_const.compMeasurePreservingLp U.continuous hU (by simp)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Both lines of (sl:angular) on the first slab. The next slab can be any Hilbert
realization of the second unit vector and its rotations. -/
theorem angular (R : SlabRotation μ) (S : Rotation K) {α : ℝ} (hα : 0 ≤ α)
    {a θ : X → ℝ} (ha : MemLp a 2 μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hmass : ∫ x, a x ^ 2 ∂μ = 1) (hθ : Measurable θ) {y : K} (hy : ‖y‖ = 1)
    (L : K →L[ℂ] Lp ℂ 2 μ) (hcomm : ∀ s z, R.rotation.act s (L z) = L (S.act s z))
    (hmode : ∀ n z, S.IsMode n z → ‖L z‖ ≤ rate α n * ‖z‖) :
    let g := state ha hθ
    let Ug := R.rotation.act α g
    |sine μ a θ (R.U α)| ≤ |(⟪g, Ug⟫_ℂ).im| + ‖g - Ug‖ ^ 2 ∧
    |(⟪g, Ug⟫_ℂ).im| + ‖g - Ug‖ ^ 2 ≤ C₀ * (1 - (⟪g, L y⟫_ℂ).re) :=
  ⟨sine_le_correlation ha hpos hθ (R.preserves α),
    R.rotation.angular S hα (state_unit ha hθ hmass) hy L hcomm hmode⟩

end SlabRotation

section Marginal

variable {X : Type*} [MeasurableSpace X] {μ P : Measure X} {F : X → ℝ}

/-- Square root of the marginal density relative to the invariant slab base. -/
def amplitude (μ P : Measure X) (x : X) : ℝ := Real.sqrt (P.rnDeriv μ x).toReal

lemma amplitude_sq (μ P : Measure X) (x : X) :
    amplitude μ P x ^ 2 = (P.rnDeriv μ x).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

lemma amplitude_nonneg (μ P : Measure X) : ∀ᵐ x ∂μ, 0 ≤ amplitude μ P x :=
  ae_of_all _ (fun _ ↦ Real.sqrt_nonneg _)

lemma amplitude_memLp (μ P : Measure X) [IsFiniteMeasure P] :
    MemLp (amplitude μ P) 2 μ := by
  have hm : Measurable (amplitude μ P) := (Measure.measurable_rnDeriv P μ).ennreal_toReal.sqrt
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [amplitude_sq]
  exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P μ).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top P μ).ne

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

lemma amplitude_mass (hP : P ≪ μ) : ∫ x, amplitude μ P x ^ 2 ∂μ = 1 := by
  simp only [amplitude_sq, Measure.integral_toReal_rnDeriv hP, probReal_univ]

/-- The normalized vector on a slab, with the phase `t F` from the observable. -/
def marginalState (μ P : Measure X) [IsProbabilityMeasure P] (t : ℝ) (hF : Measurable F) :
    Lp ℂ 2 μ := state (amplitude_memLp μ P) (measurable_const.mul hF : Measurable (fun x ↦ t * F x))

omit [IsProbabilityMeasure μ] in
lemma marginalState_ae (t : ℝ) (hF : Measurable F) :
    marginalState μ P t hF =ᵐ[μ] (fun x ↦ phasor (amplitude μ P x) (t * F x)) :=
  state_ae _ _

lemma marginalState_unit (hP : P ≪ μ) (t : ℝ) (hF : Measurable F) :
    ‖marginalState μ P t hF‖ = 1 :=
  state_unit _ _ (amplitude_mass hP)

lemma sine_eq_expectation (hP : P ≪ μ) (t : ℝ) (F : X → ℝ) (U : X → X) :
    sine μ (amplitude μ P) (fun x ↦ t * F x) U =
      ∫ x, Real.sin (t * (F (U x) - F x)) ∂P := by
  unfold sine
  simp only [amplitude_sq, ← mul_sub]
  exact integral_toReal_rnDeriv_mul hP

/-- First line of (sl:angular), now with expectation under the actual marginal law. -/
theorem marginal_correlation (hP : P ≪ μ) (t : ℝ) (hF : Measurable F)
    {U : X → X} (hU : MeasurePreserving U μ μ) :
    let g := marginalState μ P t hF
    let Ug := Lp.compMeasurePreserving U hU g
    |∫ x, Real.sin (t * (F (U x) - F x)) ∂P| ≤ |(⟪g, Ug⟫_ℂ).im| + ‖g - Ug‖ ^ 2 := by
  rw [← sine_eq_expectation hP]
  exact sine_le_correlation (amplitude_memLp μ P) (amplitude_nonneg μ P)
    (measurable_const.mul hF) hU

variable {Y : Type*} [MeasurableSpace Y] {ν Q : Measure Y}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] {G : Y → ℝ}

/-- Equation (sl:angular) of Section 24 for two consecutive slabs. The two marginal
laws need only be absolutely continuous. No symmetry of these laws is assumed. The
transfer intertwines rotations and obeys the given norm estimate on each character. -/
theorem sl_angular (R : SlabRotation μ) (S : SlabRotation ν) {α : ℝ} (hα : 0 ≤ α)
    (hP : P ≪ μ) (hQ : Q ≪ ν) (t : ℝ) (hF : Measurable F) (hG : Measurable G)
    (L : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hcomm : ∀ s z, R.rotation.act s (L z) = L (S.rotation.act s z))
    (hmode : ∀ n z, S.rotation.IsMode n z → ‖L z‖ ≤ rate α n * ‖z‖) :
    |∫ x, Real.sin (t * (F (R.U α x) - F x)) ∂P| ≤
      (10 / (1 - Real.exp (-1 / 2))) *
        (1 - (⟪marginalState μ P t hF, L (marginalState ν Q t hG)⟫_ℂ).re) := by
  exact (marginal_correlation hP t hF (R.preserves α)).trans
    (R.rotation.angular S.rotation hα (marginalState_unit hP t hF) (marginalState_unit hQ t hG)
      L hcomm hmode)

/-- Pair-law form, for the adjacent pair of slab states under the tilted law. -/
theorem sl_angular_pair (R : SlabRotation μ) (S : SlabRotation ν) {α : ℝ} (hα : 0 ≤ α)
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] (hρ : ρ ≪ μ.prod ν)
    (t : ℝ) (hF : Measurable F) (hG : Measurable G)
    (L : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hcomm : ∀ s z, R.rotation.act s (L z) = L (S.rotation.act s z))
    (hmode : ∀ n z, S.rotation.IsMode n z → ‖L z‖ ≤ rate α n * ‖z‖) :
    |∫ z, Real.sin (t * (F (R.U α z.1) - F z.1)) ∂ρ| ≤
      C₀ * (1 - (⟪marginalState μ ρ.fst t hF, L (marginalState ν ρ.snd t hG)⟫_ℂ).re) := by
  have hfst : ρ.fst ≪ (μ.prod ν).fst := hρ.map measurable_fst
  have hsnd : ρ.snd ≪ (μ.prod ν).snd := hρ.map measurable_snd
  rw [Measure.fst_prod] at hfst
  rw [Measure.snd_prod] at hsnd
  have h := sl_angular R S hα hfst hsnd t hF hG L hcomm hmode
  have hm : Measurable (fun x ↦ Real.sin (t * (F (R.U α x) - F x))) :=
    Real.continuous_sin.measurable.comp
      (measurable_const.mul ((hF.comp (R.preserves α).measurable).sub hF))
  rw [← integral_map (measurable_fst.aemeasurable (μ := ρ)) hm.aestronglyMeasurable]
  exact h

end Marginal

end Ordered.Angular
