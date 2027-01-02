-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureShift
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Polynomial.Basic

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## §22. Meridional reflection

The spectral representation of the cross covariance is physical input.
Its positivity after the imaginary shift is proved below, including the
second image on the circle. A complex weight can contain both a ring
component and a time Fourier phase. -/

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type*}

/-- The complex angular location after a real cumulative shift. -/
def location (θ c : ℝ) : ℂ := θ + c * Complex.I

/-- The two images of one scalar eigencomponent of the circle Green
function. `a` is the eigenvalue of A_ξ. -/
def images (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-a * z) + Complex.exp (-a * (2 * (Real.pi : ℂ) - z))

def prefactor (a : ℝ) : ℝ := (2 * a * (1 - Real.exp (-2 * Real.pi * a)))⁻¹

theorem prefactor_pos {a : ℝ} (ha : 0 < a) : 0 < prefactor a := by
  have h : Real.exp (-2 * Real.pi * a) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith [mul_pos Real.pi_pos ha])
  exact inv_pos.mpr (mul_pos (by positivity) (sub_pos.mpr h))

def green (a : ℝ) (z w : ι → ℂ) : Matrix ι ι ℂ :=
  (prefactor a) • Matrix.of fun i j => w i * star (w j) * images a (z i + star (z j))

/-- Factorization holds for arbitrary complex shifts, without needing a
bound on their imaginary parts for this algebraic step. -/
theorem green_factor (a : ℝ) (z w : ι → ℂ) :
    let u := fun i => w i * Complex.exp (-a * z i)
    let v := fun i => w i * Complex.exp (-a * ((Real.pi : ℂ) - z i))
    green a z w = prefactor a • (vecMulVec u (star u) + vecMulVec v (star v)) := by
  dsimp only
  unfold green
  congr 1
  ext i j
  simp only [Matrix.of_apply, images, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    Complex.star_def, map_mul, map_neg, map_sub, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [show -(a : ℂ) * (z i + conj (z j)) =
        -(a : ℂ) * z i + -(a : ℂ) * conj (z j) by ring,
      show -(a : ℂ) * (2 * (Real.pi : ℂ) - (z i + conj (z j))) =
        -(a : ℂ) * ((Real.pi : ℂ) - z i) + -(a : ℂ) * ((Real.pi : ℂ) - conj (z j)) by ring,
      Complex.exp_add, Complex.exp_add]
  ring

theorem green_pos {a : ℝ} (ha : 0 < a) (z w : ι → ℂ) : (green a z w).PosSemidef := by
  rw [green_factor]
  exact ((posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)).smul
    (prefactor_pos ha).le

/-- The sum over all ring eigencomponents is positive at every frequency. -/
theorem frequency_pos {ν : Type*} [Fintype ν] {a : ν → ℝ} (ha : ∀ k, 0 < a k)
    (z : ι → ℂ) (w : ν → ι → ℂ) :
    (∑ k, green (a k) z (w k)).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun k _ => (green_pos (ha k) _ _).nonneg

/-- Inverting time frequency preserves cross positivity. The positive
measure may include the Fourier normalization. Identification with the
shifted line covariance on the common strip is separate. -/
theorem cross_pos [Fintype ι] [DecidableEq ι] {ν : Type*} [Fintype ν]
    (μ : Measure ℝ) {a : ℝ → ν → ℝ} (ha : ∀ ξ k, 0 < a ξ k)
    (z : ι → ℂ) (w : ℝ → ν → ι → ℂ) :
    (∫ ξ, ∑ k, green (a ξ k) z (w ξ k) ∂μ).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact integral_nonneg (fun ξ => (frequency_pos (ha ξ) z (w ξ)).nonneg)

/-- Ordered tensor power of a positive cross kernel. -/
def powerKernel (C : Matrix ι ι ℂ) (m : ℕ) : Matrix (Fin m → ι) (Fin m → ι) ℂ :=
  Matrix.of fun u v => ∏ i, C (u i) (v i)

theorem powerKernel_pos {C : Matrix ι ι ℂ} (hc : C.PosSemidef) (m : ℕ) :
    (powerKernel C m).PosSemidef := by
  classical
  suffices ∀ s : Finset (Fin m), (Matrix.of fun (u v : Fin m → ι) =>
      ∏ i ∈ s, C (u i) (v i)).PosSemidef from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h := posSemidef_vecMulVec_self_star (fun _ : Fin m → ι => (1 : ℂ))
    convert h using 1
    ext
    simp [vecMulVec_apply]
  | @insert i s hi ih =>
    have h := (hc.submatrix (fun u : Fin m → ι => u i)).hadamard ih
    convert h using 1
    ext
    simp [Finset.prod_insert hi]

section Wick

variable [Fintype ι] {J : Type*}

/-- The sum over cross pairings between degree-m Wick monomials. Each
column is the symmetric coefficient array of one polynomial. -/
def wickGram (C : Matrix ι ι ℂ) (m : ℕ) (A : Matrix (Fin m → ι) J ℂ) : Matrix J J ℂ :=
  ∑ σ : Equiv.Perm (Fin m),
    Aᴴ * ((powerKernel C m).submatrix id (fun v => v ∘ σ) * A)

/-- Every permutation gives the same Gram form by symmetry of the
coefficient arrays. -/
theorem wickGram_pos {C : Matrix ι ι ℂ} (hc : C.PosSemidef) (m : ℕ)
    (A : Matrix (Fin m → ι) J ℂ)
    (hs : ∀ (σ : Equiv.Perm (Fin m)) v j, A (v ∘ σ) j = A v j) :
    (wickGram C m A).PosSemidef := by
  rw [wickGram, ← Matrix.nonneg_iff_posSemidef]
  refine Finset.sum_nonneg fun σ _ => ?_
  have hperm : (powerKernel C m).submatrix id (fun v => v ∘ σ) * A =
      powerKernel C m * A := by
    ext u j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun v => ?_
    change powerKernel C m u (v ∘ σ) * A v j = powerKernel C m u (v ∘ σ) * A (v ∘ σ) j
    rw [hs]
  rw [hperm, ← Matrix.mul_assoc]
  exact ((powerKernel_pos hc m).conjTranspose_mul_mul_same A).nonneg

end Wick

/-- A finite polynomial approximation to the two meridional tests.
The labels may be repeated across times and rings. The weights contain
the spatial components and the factors exp(i ξ t). The Fourier integral
and its identification with the line covariance are physical inputs. -/
structure WickSample where
  labels : ℕ
  modes : ℕ
  μ : Measure ℝ
  θ : Fin labels → ℝ
  c : Fin labels → ℝ
  a : ℝ → Fin modes → ℝ
  positive : ∀ ξ k, 0 < a ξ k
  w : ℝ → Fin modes → Fin labels → ℂ
  integrable : Integrable (fun ξ =>
    ∑ k, green (a ξ k) (fun i => location (θ i) (c i)) (w ξ k)) μ
  degree : ℕ
  coeff : ∀ m : ℕ, Matrix (Fin m → Fin labels) (Fin 2) ℂ
  symmetric : ∀ m (σ : Equiv.Perm (Fin m)) v j, coeff m (v ∘ σ) j = coeff m v j

def WickSample.cross (P : WickSample) :=
  ∫ ξ, ∑ k, green (P.a ξ k) (fun i => location (P.θ i) (P.c i)) (P.w ξ k) ∂P.μ

def WickSample.gram (P : WickSample) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (P.degree + 1), wickGram P.cross m (P.coeff m)

theorem WickSample.gram_pos (P : WickSample) : P.gram.PosSemidef := by
  have hc : P.cross.PosSemidef := cross_pos P.μ P.positive _ _
  rw [gram, ← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun m _ => (wickGram_pos hc m _ (P.symmetric m)).nonneg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def endpointGram (A : H →L[ℂ] H) (k : ℕ) (e x y : H) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(moment A k e), ↑(moment A k x); ↑(moment A k x), ↑(moment A k y)]

theorem endpoint_positive {A : H →L[ℂ] H} {k : ℕ} {e x y : H}
    (P : ℕ → WickSample)
    (hp : Tendsto (fun i => (P i).gram) atTop (𝓝 (endpointGram A k e x y))) (t : ℝ) :
    0 ≤ moment A k e * (t * t) + (2 * moment A k x) * t + moment A k y := by
  have hg : (endpointGram A k e x y).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact ge_of_tendsto' hp fun i => (P i).gram_pos.nonneg
  have h := (Complex.nonneg_iff.mp (hg.dotProduct_mulVec_nonneg ![(t : ℂ), 1])).1
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, endpointGram, Complex.mul_re,
    Complex.mul_im] at h
  linarith

/-- Reduction of the reflection hypothesis to the Wick expansion. The
limit is an equality of the four matrix entries from the actual inserted
endpoint functional. Neither positivity nor a bound on those entries
is an input. The companion y is chosen before k. -/
theorem reflected_of_wick {K A : H →L[ℂ] H} {Z : Submodule ℂ H} {e : H}
    (he : e ∈ Z) (hn : ‖e‖ = 1) (h₀ : ActsByShift Z 0 K A)
    (h₁ : ActsByShift Z 0 K.adjoint A.adjoint)
    {S : Set H} (hd : Dense S)
    (h : ∀ x ∈ S, ∃ y : H, ∀ k : ℕ, 0 < k → ∃ P : ℕ → WickSample,
      Tendsto (fun i => (P i).gram) atTop (𝓝 (endpointGram A k e x y))) :
    Reflected K A := by
  refine ⟨Z, e, S, he, hn, ?_, hd, ?_⟩
  · intro v hv
    refine ⟨h₁.1 _ (h₀.1 _ hv), ?_⟩
    change A.adjoint (A v) = K.adjoint (K v)
    rw [h₀.2 v hv, Real.exp_zero, Complex.ofReal_one, one_smul, h₁.2 _ (h₀.1 _ hv),
      Real.exp_zero, Complex.ofReal_one, one_smul]
  · intro x hx
    obtain ⟨y, hy⟩ := h x hx
    refine ⟨y, fun k hk => ?_⟩
    obtain ⟨P, hp⟩ := hy k hk
    exact endpoint_positive P hp

/-- On a common reducing sector the action at zero shift is inherited
by the adjoints. The two adjoints need only preserve the sector. -/
theorem zero_adjoint {K A : H →L[ℂ] H} {Z : Submodule ℂ H}
    (hz : ActsByShift Z 0 K A) (hk : ∀ x ∈ Z, K.adjoint x ∈ Z)
    (ha : ∀ x ∈ Z, A.adjoint x ∈ Z) : ActsByShift Z 0 K.adjoint A.adjoint := by
  refine ⟨hk, fun x hx => ?_⟩
  rw [Real.exp_zero, Complex.ofReal_one, one_smul, ← sub_eq_zero,
    ← inner_self_eq_zero (𝕜 := ℂ)]
  have he := hz.2 _ (Z.sub_mem (ha x hx) (hk x hx))
  rw [Real.exp_zero, Complex.ofReal_one, one_smul] at he
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, he, sub_self]

/-- One bounded factor, for instance a multiplier with a half gap on
either side. This avoids treating the unbounded multipliers themselves
as operators on the slice Hilbert space. -/
structure ShiftBlock (M : ℤ → Submodule ℂ H) (R κ : ℝ) where
  d : ℝ
  base : H →L[ℂ] H
  twisted : H →L[ℂ] H
  mode : ∀ n : ℤ, ActsByShift (M n) (κ * n * d / R) base twisted
  base_adj : ∀ x ∈ M 0, base.adjoint x ∈ M 0
  twisted_adj : ∀ x ∈ M 0, twisted.adjoint x ∈ M 0

namespace ShiftBlock

variable {M : ℤ → Submodule ℂ H} {R κ : ℝ}

def duration (L : List (ShiftBlock M R κ)) := (L.map ShiftBlock.d).sum
def transfer (L : List (ShiftBlock M R κ)) := (L.map ShiftBlock.base).prod
def twist (L : List (ShiftBlock M R κ)) := (L.map ShiftBlock.twisted).prod

omit [CompleteSpace H] in
private theorem id_shift (Z : Submodule ℂ H) :
    ActsByShift Z 0 (1 : H →L[ℂ] H) 1 := by
  refine ⟨fun _ hx => hx, fun x _ => ?_⟩
  rw [Real.exp_zero, Complex.ofReal_one, one_smul]

theorem shift_prod (L : List (ShiftBlock M R κ)) (n : ℤ) :
    ActsByShift (M n) (κ * n * duration L / R) (transfer L) (twist L) := by
  induction L with
  | nil =>
    simpa [duration, transfer, twist] using id_shift (M n)
  | cons B L ih =>
    simpa only [duration, transfer, twist, List.map_cons, List.sum_cons, List.prod_cons,
      mul_add, add_div] using (B.mode n).mul ih

theorem adjoint_prod (L : List (ShiftBlock M R κ)) :
    ActsByShift (M 0) 0 (transfer L).adjoint (twist L).adjoint := by
  induction L with
  | nil =>
    simpa [duration, transfer, twist, ← ContinuousLinearMap.star_eq_adjoint] using id_shift (M 0)
  | cons B L ih =>
    have h₀ : ActsByShift (M 0) 0 B.base B.twisted := by simpa using B.mode 0
    have h := ih.mul (zero_adjoint h₀ B.base_adj B.twisted_adj)
    simpa only [transfer, twist, List.map_cons, List.prod_cons,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul, add_zero] using h

/-- Input still required after supplying the bounded factors. The tests
are dense propagated positive-half smears, and the four entries are the
limits of their polynomial approximations in the shifted Gaussian law. -/
def TestLimits (L : List (ShiftBlock M R κ)) : Prop :=
  ∃ (e : H) (S : Set H), e ∈ M 0 ∧ ‖e‖ = 1 ∧ Dense S ∧
    ∀ x ∈ S, ∃ y : H, ∀ k : ℕ, 0 < k → ∃ P : ℕ → WickSample,
      Tendsto (fun i => (P i).gram) atTop (𝓝 (endpointGram (twist L) k e x y))

theorem reflected {L : List (ShiftBlock M R κ)} (h : TestLimits L) :
    Reflected (transfer L) (twist L) := by
  obtain ⟨e, S, he, hn, hd, hp⟩ := h
  have hz : ActsByShift (M 0) 0 (transfer L) (twist L) := by simpa using shift_prod L 0
  exact reflected_of_wick he hn hz (adjoint_prod L) hd hp

end ShiftBlock

/-- A sufficient finite-mesh input to the norm-limit theorem. There
are no positivity inequalities in this interface. -/
def BlockModel (M : ℤ → Submodule ℂ H) (d R : ℝ) (K : H →L[ℂ] H) : Prop :=
  ∀ κ : ℝ, |κ| < 1 → ∃ L : List (ShiftBlock M R κ),
    ShiftBlock.duration L = d ∧ ShiftBlock.transfer L = K ∧ ShiftBlock.TestLimits L

theorem BlockModel.shifts {M : ℤ → Submodule ℂ H} {d R : ℝ} {K : H →L[ℂ] H}
    (h : BlockModel M d R K) (n : ℤ) : ImaginaryShifts (M n) n d R K := by
  intro κ hκ
  obtain ⟨L, rfl, rfl, hp⟩ := h κ hκ
  exact ⟨ShiftBlock.twist L, ShiftBlock.shift_prod L n, ShiftBlock.reflected hp⟩

end Ordered.Pressure
