-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## §22. Repeated reflected intervals

The inputs retained below are meridional positivity on two tests (the constant
and the endpoint insertion), density of the propagated half tests, and agreement
of the doubled transfers on a stable vacuum sector. No spectral projection
theorem or uniform estimate for the companion test is needed. -/

open scoped InnerProductSpace

private theorem dyadic_comparison {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ m : ℕ, a ^ (2 ^ m) * c ≤ b ^ (2 ^ m) * d) : a ≤ b := by
  by_contra! hba
  rcases hb.eq_or_lt with rfl | hb
  · have h0 := h 0
    norm_num at h0
    exact (mul_pos hba hc).not_ge h0
  have hr : 1 < a / b := (one_lt_div hb).2 hba
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d / c) hr
  have hlt := hn.trans_le (pow_le_pow_right₀ hr.le (Nat.lt_two_pow_self (n := n)).le)
  rw [div_pow, div_lt_div_iff₀ hc (pow_pos hb _)] at hlt
  exact hlt.not_ge (by simpa [mul_comm] using h n)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A forward block followed by its reverse. -/
def doubleBlock (A : H →L[ℂ] H) : H →L[ℂ] H := star A * A

/-- Real diagonal matrix element of a repeated double block. -/
def moment (A : H →L[ℂ] H) (k : ℕ) (x : H) : ℝ :=
  (⟪x, (doubleBlock A ^ k) x⟫_ℂ).re

theorem moment_one (A : H →L[ℂ] H) (x : H) : moment A 1 x = ‖A x‖ ^ 2 := by
  unfold moment doubleBlock
  rw [pow_one]
  change (⟪x, A.adjoint (A x)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (A x)

theorem moment_double (A : H →L[ℂ] H) (k : ℕ) (x : H) :
    moment A (k * 2) x = ‖(doubleBlock A ^ k) x‖ ^ 2 := by
  have hs : IsSelfAdjoint (doubleBlock A ^ k) := (IsSelfAdjoint.star_mul_self A).pow k
  unfold moment
  rw [pow_mul, sq]
  change (⟪x, (doubleBlock A ^ k) ((doubleBlock A ^ k) x)⟫_ℂ).re = _
  rw [← ContinuousLinearMap.adjoint_inner_left (doubleBlock A ^ k), hs.adjoint_eq]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ((doubleBlock A ^ k) x)

theorem abs_moment_le (A : H →L[ℂ] H) (k : ℕ) (x : H) :
    |moment A k x| ≤ ‖x‖ * ‖(doubleBlock A ^ k) x‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem moment_upper (A : H →L[ℂ] H) {k : ℕ} (hk : 0 < k) (x : H) :
    |moment A k x| ≤ (‖A‖ ^ 2) ^ k * ‖x‖ ^ 2 := by
  have hd : ‖doubleBlock A‖ = ‖A‖ ^ 2 := by
    rw [sq]
    exact ContinuousLinearMap.norm_adjoint_comp_self A
  calc
    _ ≤ ‖x‖ * ‖(doubleBlock A ^ k) x‖ := abs_moment_le A k x
    _ ≤ ‖x‖ * (‖doubleBlock A ^ k‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((doubleBlock A ^ k).le_opNorm x) (norm_nonneg _)
    _ ≤ ‖x‖ * (‖doubleBlock A‖ ^ k * ‖x‖) := by
      gcongr
      exact norm_pow_le' _ hk
    _ = _ := by rw [hd]; ring

/-- Iterated ordinary Cauchy--Schwarz replaces the spectral projection step. -/
theorem moment_lower (A : H →L[ℂ] H) (x : H) (m : ℕ) :
    (‖A x‖ ^ 2) ^ (2 ^ m) * ‖x‖ ^ 2 ≤ (‖x‖ ^ 2) ^ (2 ^ m) * moment A (2 ^ m) x := by
  induction m with
  | zero => simp [moment_one, mul_comm]
  | succ m ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hpos : 0 < ‖x‖ ^ 2 := by positivity
    have hcs : moment A (2 ^ m) x ^ 2 ≤ ‖x‖ ^ 2 * moment A (2 ^ m * 2) x := by
      rw [moment_double, ← mul_pow, ← sq_abs (moment _ _ _)]
      gcongr
      exact abs_moment_le _ _ _
    apply le_of_mul_le_mul_right _ hpos
    rw [pow_succ (2 : ℕ) m, pow_mul, pow_mul]
    calc
      _ = ((‖A x‖ ^ 2) ^ (2 ^ m) * ‖x‖ ^ 2) ^ 2 := by ring
      _ ≤ ((‖x‖ ^ 2) ^ (2 ^ m) * moment A (2 ^ m) x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      _ = ((‖x‖ ^ 2) ^ (2 ^ m)) ^ 2 * moment A (2 ^ m) x ^ 2 := mul_pow _ _ _
      _ ≤ ((‖x‖ ^ 2) ^ (2 ^ m)) ^ 2 * (‖x‖ ^ 2 * moment A (2 ^ m * 2) x) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring

/-- Meridional positivity of the real linear combinations of the two
endpoint tests on every repeated block. Here `e` is the constant vacuum,
`x = P_b F` and the companion is `y = P_b (F ΘF)`, independent of the
number of repetitions. We only require the doubled mode-zero identity
on a stable subspace containing the vacuum. -/
def Reflected (K A : H →L[ℂ] H) : Prop :=
  ∃ (Z : Submodule ℂ H) (e : H) (S : Set H), e ∈ Z ∧ ‖e‖ = 1 ∧
    (∀ v ∈ Z, doubleBlock K v ∈ Z ∧ doubleBlock A v = doubleBlock K v) ∧
    Dense S ∧ ∀ x ∈ S, ∃ y : H, ∀ k : ℕ, 0 < k → ∀ t : ℝ,
      0 ≤ moment A k e * (t * t) + (2 * moment A k x) * t + moment A k y

private theorem vacuum_moment {K A : H →L[ℂ] H} {Z : Submodule ℂ H} {e : H}
    (he : e ∈ Z) (hz : ∀ v ∈ Z, doubleBlock K v ∈ Z ∧ doubleBlock A v = doubleBlock K v)
    (k : ℕ) : moment A k e = moment K k e := by
  suffices (doubleBlock K ^ k) e ∈ Z ∧ (doubleBlock A ^ k) e = (doubleBlock K ^ k) e by
    unfold moment
    rw [this.2]
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change doubleBlock K ((doubleBlock K ^ k) e) ∈ Z ∧
      doubleBlock A ((doubleBlock A ^ k) e) = doubleBlock K ((doubleBlock K ^ k) e)
    rw [ih.2]
    exact hz _ ih.1

private theorem moment_sandwich {K A : H →L[ℂ] H} {x y e : H} {k : ℕ}
    (hk : 0 < k) (he : ‖e‖ = 1) (h0 : moment A k e = moment K k e)
    (hp : ∀ t : ℝ, 0 ≤ moment A k e * (t * t) + (2 * moment A k x) * t + moment A k y) :
    moment A k x ^ 2 ≤ (‖K‖ ^ 2 * ‖A‖ ^ 2) ^ k * ‖y‖ ^ 2 := by
  have hcs := discrim_le_zero hp
  unfold discrim at hcs
  calc
    _ ≤ moment A k e * moment A k y := by linarith
    _ ≤ |moment K k e| * |moment A k y| := by rw [h0, ← abs_mul]; exact le_abs_self _
    _ ≤ ((‖K‖ ^ 2) ^ k * ‖e‖ ^ 2) * ((‖A‖ ^ 2) ^ k * ‖y‖ ^ 2) :=
      mul_le_mul (moment_upper K hk e) (moment_upper A hk y) (abs_nonneg _) (by positivity)
    _ = _ := by rw [he, mul_pow]; ring

/-- §22 repeated-interval argument. In particular, the shifted norm on the
right of the repeated-block inequality is eliminated here. -/
theorem Reflected.norm_le {K A : H →L[ℂ] H} (h : Reflected K A) : ‖A‖ ≤ ‖K‖ := by
  obtain ⟨Z, e, S, he, he1, hz, hd, hp⟩ := h
  have hb : ∀ x ∈ S, ‖A x‖ ≤ Real.sqrt (‖K‖ * ‖A‖) * ‖x‖ := by
    intro x hx
    obtain ⟨y, hy⟩ := hp x hx
    by_cases hzero : x = 0
    · simp [hzero]
    suffices h4 : (‖A x‖ ^ 2) ^ 2 ≤ (‖x‖ ^ 2) ^ 2 * (‖K‖ ^ 2 * ‖A‖ ^ 2) by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      convert h4 using 1
      ring
    refine dyadic_comparison (by positivity) (show 0 < (‖x‖ ^ 2) ^ 2 by positivity)
      (d := ‖y‖ ^ 2) fun m => ?_
    have hk : 0 < (2 : ℕ) ^ m := by positivity
    have hu := moment_sandwich hk he1 (vacuum_moment he hz _) (hy _ hk)
    calc
      _ = ((‖A x‖ ^ 2) ^ (2 ^ m) * ‖x‖ ^ 2) ^ 2 := by rw [mul_pow, pow_right_comm]
      _ ≤ ((‖x‖ ^ 2) ^ (2 ^ m) * moment A (2 ^ m) x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (moment_lower A x m) 2
      _ = ((‖x‖ ^ 2) ^ (2 ^ m)) ^ 2 * moment A (2 ^ m) x ^ 2 := mul_pow _ _ _
      _ ≤ ((‖x‖ ^ 2) ^ (2 ^ m)) ^ 2 * ((‖K‖ ^ 2 * ‖A‖ ^ 2) ^ (2 ^ m) * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by rw [pow_right_comm (‖x‖ ^ 2), ← mul_assoc, ← mul_pow]
  have hb' : ‖A‖ ≤ Real.sqrt (‖K‖ * ‖A‖) := by
    apply A.opNorm_le_bound (by positivity)
    intro x
    have hc : IsClosed {u : H | ‖A u‖ ≤ Real.sqrt (‖K‖ * ‖A‖) * ‖u‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact closure_minimal (fun u hu => hb u hu) hc (hd x)
  have hs := (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mpr hb'
  rw [Real.sq_sqrt (by positivity), sq] at hs
  rcases (norm_nonneg A).eq_or_lt with hzA | hA
  · exact hzA ▸ norm_nonneg _
  exact le_of_mul_le_mul_right hs hA

/-- The actual character subspace for a longitude action. -/
def sector (rotation : ℝ → H →L[ℂ] H) (n : ℤ) : Submodule ℂ H where
  carrier := {x | ∀ θ : ℝ, rotation θ x = Complex.exp (n * θ * Complex.I) • x}
  zero_mem' θ := by simp
  add_mem' := by
    intro x y hx hy θ
    rw [map_add, hx θ, hy θ, smul_add]
  smul_mem' := by
    intro c x hx θ
    rw [map_smul, hx θ, smul_comm]

/-- The action of one shifted factor on a given mode. Invariant multipliers
have zero length, so this formulation also covers them. -/
def ActsByShift (M : Submodule ℂ H) (a : ℝ) (K A : H →L[ℂ] H) : Prop :=
  (∀ x ∈ M, K x ∈ M) ∧ ∀ x ∈ M, A x = (Real.exp a : ℂ) • K x

omit [CompleteSpace H] in
theorem ActsByShift.mul {M : Submodule ℂ H} {a b : ℝ} {K K' A A' : H →L[ℂ] H}
    (h : ActsByShift M a K A) (h' : ActsByShift M b K' A') :
    ActsByShift M (a + b) (K * K') (A * A') := by
  refine ⟨fun x hx => h.1 _ (h'.1 x hx), fun x hx => ?_⟩
  change A (A' x) = _ • K (K' x)
  rw [h'.2 x hx, map_smul, h.2 _ (h'.1 x hx), smul_smul, Real.exp_add, Complex.ofReal_mul,
    mul_comm]

/-- The inputs at finite mesh are a shift identity strictly inside the
strip and reflected positivity. No operator at an endpoint is required. -/
def ImaginaryShifts (M : Submodule ℂ H) (n : ℤ) (d R : ℝ) (K : H →L[ℂ] H) : Prop :=
  ∀ κ : ℝ, |κ| < 1 → ∃ A : H →L[ℂ] H,
    ActsByShift M (κ * n * d / R) K A ∧ Reflected K A

def decay (n : ℤ) (d R : ℝ) : ℝ := Real.exp (-|(n : ℝ)| * d / R)

/-- Passing to the two edges of the strip gives (tw:decay) at finite mesh. -/
theorem ImaginaryShifts.angular {M : Submodule ℂ H} {n : ℤ} {d R : ℝ} {K : H →L[ℂ] H}
    (h : ImaginaryShifts M n d R K) (x : H) (hx : x ∈ M) :
    ‖K x‖ ≤ decay n d R * ‖K‖ * ‖x‖ := by
  let s := {κ : ℝ | Real.exp (κ * n * d / R) * ‖K x‖ ≤ ‖K‖ * ‖x‖}
  have hc : IsClosed s := isClosed_le (by fun_prop) (by fun_prop)
  have hi : Set.Ioo (-1 : ℝ) 1 ⊆ s := by
    intro κ hκ
    obtain ⟨A, hA, hr⟩ := h κ (abs_lt.mpr hκ)
    change Real.exp _ * _ ≤ _
    rw [← Real.norm_of_nonneg (Real.exp_pos (κ * n * d / R)).le,
      ← Complex.norm_real, ← norm_smul, ← hA.2 x hx]
    exact (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hr.norm_le (norm_nonneg _))
  have he : Set.Icc (-1 : ℝ) 1 ⊆ s := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact closure_minimal hi hc
  have hpos : Real.exp (|(n : ℝ)| * d / R) * ‖K x‖ ≤ ‖K‖ * ‖x‖ := by
    rcases le_total 0 (n : ℝ) with hn | hn
    · rw [abs_of_nonneg hn, ← one_mul (n : ℝ)]
      exact he (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    · rw [abs_of_nonpos hn, ← neg_one_mul (n : ℝ)]
      exact he (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
  calc
    _ = decay n d R * (Real.exp (|(n : ℝ)| * d / R) * ‖K x‖) := by
      unfold decay
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_div, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ decay n d R * (‖K‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left hpos (Real.exp_pos _).le
    _ = _ := (mul_assoc _ _ _).symm

/-- Norm convergence to the interval transfer suffices to remove the mesh.
The character space and the physical gap stay fixed. -/
theorem angular_limit {M : Submodule ℂ H} {n : ℤ} {d R : ℝ} {U : H →L[ℂ] H}
    {K : ℕ → H →L[ℂ] H} (hk : Tendsto K atTop (𝓝 U))
    (hshift : ∀ i, ImaginaryShifts M n d R (K i)) (x : H) (hx : x ∈ M) :
    ‖U x‖ ≤ decay n d R * ‖U‖ * ‖x‖ := by
  have hc : Continuous (fun A : H →L[ℂ] H => A x) := by fun_prop
  have hx' : Tendsto (fun i => K i x) atTop (𝓝 (U x)) := (hc.tendsto U).comp hk
  exact le_of_tendsto_of_tendsto' hx'.norm
    ((tendsto_const_nhds.mul hk.norm).mul tendsto_const_nhds)
    (fun i => (hshift i).angular x hx)

end Ordered.Pressure
