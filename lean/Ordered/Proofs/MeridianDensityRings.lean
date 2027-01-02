-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityFourier

/-! Section 22. The finite ring pencil and the propagated covariance square root. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type} [Fintype ι]

/-- Functional calculus in a specified orthonormal basis. -/
def diagonal (e : OrthonormalBasis ι ℂ E) (d : ι → ℂ) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => e.repr.symm (WithLp.toLp 2 fun i => d i * e.repr x i)
      map_add' := by
        intro x y
        apply e.repr.injective
        simp only [map_add, LinearIsometryEquiv.apply_symm_apply]
        ext i
        simp [mul_add]
      map_smul' := by
        intro a x
        apply e.repr.injective
        simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        ext i
        simp [mul_left_comm] }

theorem diagonal_apply (e : OrthonormalBasis ι ℂ E) (d : ι → ℂ) (x : E) (i : ι) :
    e.repr (diagonal e d x) i = d i * e.repr x i := by
  change e.repr (e.repr.symm (WithLp.toLp 2 fun i => d i * e.repr x i)) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem diagonal_bound (e : OrthonormalBasis ι ℂ E) {d : ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) (x : E) : ‖diagonal e d x‖ ≤ C * ‖x‖ := by
  rw [← e.repr.norm_map (diagonal e d x), ← e.repr.norm_map x]
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [diagonal_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

theorem diagonal_onto (e : OrthonormalBasis ι ℂ E) {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (diagonal e d) := by
  intro y
  refine ⟨diagonal e (fun i => (d i)⁻¹) y, e.repr.injective ?_⟩
  ext i
  rw [diagonal_apply, diagonal_apply, mul_inv_cancel_left₀ (hd i)]

/-- The two real form bounds in the orthonormal ring coordinates.
No simultaneous diagonalization of B and D is assumed. -/
structure Rings (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  B : E →ₗ[ℂ] E
  D : E →ₗ[ℂ] E
  radius : ℝ
  positive : 0 < radius
  hB : B.IsSymmetric
  hD : D.IsSymmetric
  mass : ∀ x, ‖x‖ ^ 2 ≤ (⟪x,B x⟫_ℂ).re
  angular : ∀ x, ‖x‖ ^ 2 / radius ^ 2 ≤ (⟪x,D x⟫_ℂ).re

namespace Rings

variable (P : Rings E)

def pencil (k : ℤ) := P.B + (((k:ℝ)^2 : ℝ) : ℂ) • P.D

omit [FiniteDimensional ℂ E] in
theorem symmetric (k : ℤ) : (P.pencil k).IsSymmetric :=
  P.hB.add (P.hD.smul (Complex.conj_ofReal _))

abbrev Index (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fin (Module.finrank ℂ E)

def basis (k : ℤ) : OrthonormalBasis (Index E) ℂ E :=
  (P.symmetric k).eigenvectorBasis rfl

def eigen (k : ℤ) : Index E → ℝ := (P.symmetric k).eigenvalues rfl

def omega (k : ℤ) (i : Index E) := Real.sqrt (P.eigen k i)

theorem lower (k : ℤ) (i : Index E) : 1 + (k:ℝ)^2 / P.radius^2 ≤ P.eigen k i := by
  let x := P.basis k i
  have hn : ‖x‖ = 1 := (P.basis k).orthonormal.1 i
  have hv : P.pencil k x = (P.eigen k i : ℂ) • x := (P.symmetric k).apply_eigenvectorBasis rfl i
  have he : (⟪x,P.pencil k x⟫_ℂ).re = P.eigen k i := by
    rw [hv, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    simp
  rw [← he,pencil,LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
  have h₁ := P.mass x
  have h₂ := mul_le_mul_of_nonneg_left (P.angular x) (sq_nonneg (k:ℝ))
  rw [hn,one_pow] at h₁ h₂
  rw [← mul_div_assoc, mul_one] at h₂
  exact add_le_add h₁ h₂

theorem one_le (k : ℤ) (i : Index E) : 1 ≤ P.omega k i := by
  have h : 1 ≤ P.eigen k i := (le_add_of_nonneg_right (by positivity)).trans (P.lower k i)
  exact Real.one_le_sqrt.mpr h

theorem frequency (k : ℤ) (i : Index E) : |(k:ℝ)| / P.radius ≤ P.omega k i := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,sq_abs]
  exact (le_add_of_nonneg_left zero_le_one).trans (P.lower k i)

/-- In the kth ring eigenbasis this is the eigenvalue of
exp(-b Ωₖ) (2Ωₖ)⁻¹ᐟ². -/
def weight (b : ℝ) (k : ℤ) (i : Index E) : ℝ :=
  Real.exp (-b * P.omega k i) / Real.sqrt (2 * P.omega k i)

theorem weight_pos (b : ℝ) (k : ℤ) (i : Index E) : 0 < P.weight b k i := by
  have hp := zero_lt_one.trans_le (P.one_le k i)
  unfold weight
  positivity

theorem weight_bound {b : ℝ} (hb : 0 < b) (k : ℤ) (i : Index E) :
    P.weight b k i ≤ Real.exp (-(b/P.radius) * |(k:ℝ)|) := by
  have hd : 1 ≤ Real.sqrt (2 * P.omega k i) := Real.one_le_sqrt.mpr (by linarith [P.one_le k i])
  refine (div_le_self (Real.exp_pos _).le hd).trans (Real.exp_le_exp.mpr ?_)
  rw [← neg_div,div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonpos_left (P.frequency k i) (neg_nonpos.mpr hb.le)

def propagated {b : ℝ} (hb : 0 < b) : Propagator E where
  T k := diagonal (P.basis k) (fun i => (P.weight b k i : ℂ))
  a := b / P.radius
  pos := div_pos hb P.positive
  bound k := diagonal_bound (P.basis k) (Real.exp_pos _).le fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.weight_pos b k i)]
    exact P.weight_bound hb k i
  onto k := diagonal_onto (P.basis k) fun i => Complex.ofReal_ne_zero.mpr (P.weight_pos b k i).ne'

theorem dense {b : ℝ} (hb : 0 < b) : Dense ((P.propagated hb).space : Set (First E)) :=
  (P.propagated hb).dense

end Rings

end Ordered.MeridianDensity
end
