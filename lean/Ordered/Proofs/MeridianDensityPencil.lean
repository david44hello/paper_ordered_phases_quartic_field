-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityTime
public import Mathlib.Analysis.Real.Pi.Bounds
public import Ordered.Proofs.MeridianDensityRings

/-! Section 22. Changing between the angular and time-frequency ring pencils. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type} [Fintype ι]

/-- A single matrix element in the chosen eigenbasis. -/
def entry (e : OrthonormalBasis ι ℂ E) (x y : E) (i : ι) :=
  conj (e.repr x i) * e.repr y i

omit [FiniteDimensional ℂ E] in
theorem entry_bound (e : OrthonormalBasis ι ℂ E) (x y : E) (i : ι) :
    ‖entry e x y i‖ ≤ ‖x‖ * ‖y‖ := by
  have h (v : E) : ‖e.repr v i‖ ≤ ‖v‖ := by
    rw [e.repr_apply_apply]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [e.orthonormal.1 i, one_mul])
  rw [entry,norm_mul,Complex.norm_conj]
  exact mul_le_mul (h x) (h y) (norm_nonneg _) (norm_nonneg _)

theorem diagonal_form (e : OrthonormalBasis ι ℂ E) (d : ι → ℂ) (x y : E) :
    ⟪x,diagonal e d y⟫_ℂ = ∑ i, entry e x y i * d i := by
  rw [← e.sum_inner_mul_inner x (diagonal e d y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← OrthonormalBasis.repr_apply_apply,diagonal_apply,entry,e.repr_apply_apply x,
    inner_conj_symm]
  ring

theorem diagonal_symmetric (e : OrthonormalBasis ι ℂ E) (d : ι → ℝ) :
    (diagonal e (fun i => (d i:ℂ))).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪diagonal e _ x,y⟫_ℂ = ⟪x,diagonal e _ y⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (diagonal e _ x) y,diagonal_form,diagonal_form,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entry,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

namespace Rings

variable (P : Rings E)

/-- Inverse square root of the angular part of the finite ring pencil. -/
def Dbasis : OrthonormalBasis (Index E) ℂ E := P.hD.eigenvectorBasis rfl
def Deigen : Index E → ℝ := P.hD.eigenvalues rfl

theorem Deigen_pos (i : Index E) : 0 < P.Deigen i := by
  have he : P.D (P.Dbasis i) = (P.Deigen i : ℂ) • P.Dbasis i :=
    P.hD.apply_eigenvectorBasis rfl i
  have h := P.angular (P.Dbasis i)
  rw [he, P.Dbasis.orthonormal.1 i, inner_smul_right, P.Dbasis.inner_eq_one, mul_one,
    Complex.ofReal_re] at h
  have hp := P.positive
  exact lt_of_lt_of_le (by positivity) h

def T := diagonal P.Dbasis (fun i => ((Real.sqrt (P.Deigen i))⁻¹ : ℝ))

theorem T_symm : P.T.toLinearMap.IsSymmetric :=
  diagonal_symmetric P.Dbasis (fun i => (Real.sqrt (P.Deigen i))⁻¹)

theorem TDT (x : E) : P.T (P.D (P.T x)) = x := by
  apply P.Dbasis.repr.injective
  ext i
  have hA (v) : P.Dbasis.repr (P.D v) i = (P.Deigen i : ℂ) * P.Dbasis.repr v i :=
    P.hD.eigenvectorBasis_apply_self_apply rfl v i
  rw [T,diagonal_apply,hA,diagonal_apply,← mul_assoc,← mul_assoc]
  have hi := P.Deigen_pos i
  have he : (Real.sqrt (P.Deigen i))⁻¹ * P.Deigen i * (Real.sqrt (P.Deigen i))⁻¹ = 1 := by
    rw [mul_right_comm,← sq,inv_pow,Real.sq_sqrt hi.le,inv_mul_cancel₀ hi.ne']
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,he,Complex.ofReal_one,one_mul]

/-- The squared frequency-side operator A_ξ². -/
def timePencil (ξ : ℝ) : E →ₗ[ℂ] E :=
  P.T.toLinearMap.comp
    ((P.B + (((freq ξ)^2 : ℝ):ℂ) • LinearMap.id).comp P.T.toLinearMap)

theorem time_apply (ξ : ℝ) (x : E) :
    P.timePencil ξ x = P.T (P.B (P.T x) + (((freq ξ)^2 : ℝ):ℂ) • P.T x) := rfl

theorem time_symm (ξ : ℝ) : (P.timePencil ξ).IsSymmetric := by
  intro x y
  have ht (u v) : ⟪P.T u,v⟫_ℂ = ⟪u,P.T v⟫_ℂ := P.T_symm u v
  rw [time_apply,time_apply,ht,← ht x,inner_add_left,inner_add_right,P.hB _ _,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]

def scale : ℝ := (Real.sqrt (‖P.D.toContinuousLinearMap‖+1))⁻¹

theorem scale_pos : 0 < P.scale := by unfold scale; positivity

theorem T_lower {x : E} (hx : ‖x‖ = 1) : P.scale ^ 2 ≤ ‖P.T x‖ ^ 2 := by
  have hs := P.T_symm x (P.D (P.T x))
  change ⟪P.T x,P.D (P.T x)⟫_ℂ = ⟪x,P.T (P.D (P.T x))⟫_ℂ at hs
  have h := norm_inner_le_norm (𝕜 := ℂ) (P.T x) (P.D (P.T x))
  rw [hs,P.TDT, inner_self_eq_norm_sq_to_K, hx] at h
  simp only [one_pow, RCLike.ofReal_one,norm_one] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (P.D.toContinuousLinearMap.le_opNorm (P.T x)) (norm_nonneg _))
  unfold scale
  rw [inv_pow,Real.sq_sqrt (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [sq_nonneg ‖P.T x‖]

/-- No choice of eigenvectors is used in the operator identity. The basis
may be chosen separately at each frequency. -/
structure TimeSpectrum (P : Rings E) where
  e : ℝ → OrthonormalBasis (Index E) ℂ E
  l : ℝ → Index E → ℝ
  diag : ∀ ξ x j, (e ξ).repr (P.timePencil ξ x) j = (l ξ j : ℂ) * (e ξ).repr x j

def spectrum : TimeSpectrum P where
  e ξ := (P.time_symm ξ).eigenvectorBasis rfl
  l ξ := (P.time_symm ξ).eigenvalues rfl
  diag ξ := (P.time_symm ξ).eigenvectorBasis_apply_self_apply rfl

namespace TimeSpectrum

variable {P} (Q : TimeSpectrum P)

def root (ξ : ℝ) (i : Index E) := Real.sqrt (Q.l ξ i)

theorem eigenvector (ξ : ℝ) (j : Index E) : P.timePencil ξ (Q.e ξ j) =
    (Q.l ξ j : ℂ) • Q.e ξ j := by
  classical
  apply (Q.e ξ).repr.injective
  ext i
  rw [Q.diag,map_smul,PiLp.smul_apply,smul_eq_mul]
  by_cases hi : i = j
  · rw [hi]
  simp [hi]

theorem lower (ξ : ℝ) (j : Index E) :
    P.scale ^ 2 * (1 + freq ξ ^ 2) ≤ Q.l ξ j := by
  let x := Q.e ξ j
  have hx : ‖x‖ = 1 := (Q.e ξ).orthonormal.1 j
  have he : (⟪x,P.timePencil ξ x⟫_ℂ).re = Q.l ξ j := by
    have hq : P.timePencil ξ x = (Q.l ξ j : ℂ) • x := Q.eigenvector ξ j
    rw [hq,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
    simp
  have ht (u v) : ⟪P.T u,v⟫_ℂ = ⟪u,P.T v⟫_ℂ := P.T_symm u v
  rw [← he,P.time_apply,← ht,inner_add_right,Complex.add_re,inner_smul_right,
    Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K]
  change _ ≤ (⟪P.T x,P.B (P.T x)⟫_ℂ).re + freq ξ ^ 2 * ((‖P.T x‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  nlinarith [P.mass (P.T x), P.T_lower hx,
    mul_le_mul_of_nonneg_right (P.T_lower hx) (sq_nonneg (freq ξ))]

theorem root_lower (ξ : ℝ) (j : Index E) :
    P.scale * Real.sqrt (1 + ξ^2) ≤ Q.root ξ j := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans (Q.lower ξ j)
  rw [freq,mul_pow]
  have hp : 1 ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hp)

theorem root_pos (ξ : ℝ) (j : Index E) : 0 < Q.root ξ j :=
  lt_of_lt_of_le (mul_pos P.scale_pos (by positivity)) (Q.root_lower ξ j)

end TimeSpectrum

theorem omega_sq (k : ℤ) (j : Index E) : P.omega k j ^ 2 = P.eigen k j :=
  Real.sq_sqrt ((show 0 ≤ 1 + (k:ℝ)^2 / P.radius^2 by positivity).trans (P.lower k j))

/-- Inverse of B + k²D + ξ² on the original coordinates. -/
def solve (k : ℤ) (ξ : ℝ) :=
  diagonal (P.basis k) (fun j => inverse (P.omega k j) ξ)

theorem solves (k : ℤ) (ξ : ℝ) (y : E) :
    P.pencil k (P.solve k ξ y) + (((freq ξ)^2 : ℝ):ℂ) • P.solve k ξ y = y := by
  have h (x) (j : Index E) : (P.basis k).repr (P.pencil k x) j =
      (P.eigen k j : ℂ) * (P.basis k).repr x j :=
    (P.symmetric k).eigenvectorBasis_apply_self_apply rfl x j
  apply (P.basis k).repr.injective
  ext j
  rw [map_add, PiLp.add_apply, h, map_smul, PiLp.smul_apply, smul_eq_mul, ← add_mul,
    solve, diagonal_apply,inverse,← Complex.ofReal_pow, P.omega_sq,
    ← Complex.ofReal_pow, mul_inv_cancel_left₀]
  rw [← Complex.ofReal_add]
  apply Complex.ofReal_ne_zero.mpr
  have h1 := P.lower k j
  exact (show 0 < P.eigen k j + freq ξ ^ 2 from
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) h1) (sq_nonneg _)).ne'

theorem conjugate (k : ℤ) (ξ : ℝ) (v : E) :
    P.T (P.pencil k (P.T v) + (((freq ξ)^2 : ℝ):ℂ) • P.T v) =
      P.timePencil ξ v + (((k:ℝ)^2 : ℝ):ℂ) • v := by
  rw [pencil,LinearMap.add_apply,LinearMap.smul_apply,add_right_comm,time_apply,
    map_add,map_smul,P.TDT]

namespace TimeSpectrum
variable {P} (Q : TimeSpectrum P)

def kernel (k : ℤ) (ξ : ℝ) (j : Index E) : ℂ :=
  ((Q.root ξ j : ℂ)^2 + (k : ℂ)^2)⁻¹

theorem invert (k : ℤ) (ξ : ℝ) (v : E) :
    diagonal (Q.e ξ) (Q.kernel k ξ)
      (P.timePencil ξ v + (((k:ℝ)^2 : ℝ):ℂ) • v) = v := by
  apply (Q.e ξ).repr.injective
  ext j
  have h0 : 0 < Q.l ξ j := Real.sqrt_pos.mp (Q.root_pos ξ j)
  rw [diagonal_apply,map_add,PiLp.add_apply,Q.diag,map_smul,PiLp.smul_apply,smul_eq_mul,
    ← add_mul,kernel,root, ← Complex.ofReal_pow,Real.sq_sqrt h0.le, Complex.ofReal_pow,
    Complex.ofReal_intCast,inv_mul_cancel_left₀]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_pow,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem conjugated_inverse (k : ℤ) (ξ : ℝ) (y : E) :
    P.T (diagonal (Q.e ξ) (Q.kernel k ξ) (P.T y)) = P.solve k ξ y := by
  let v := P.D (P.T (P.solve k ξ y))
  have he : P.T v = P.solve k ξ y := P.TDT _
  have h : P.T y = P.timePencil ξ v + (((k:ℝ)^2 : ℝ):ℂ) • v := by
    rw [← P.conjugate,he,P.solves]
  exact (congrArg (fun u => P.T (diagonal (Q.e ξ) (Q.kernel k ξ) u)) h).trans
    ((congrArg P.T (Q.invert k ξ v)).trans he)

/-- Pointwise equality of the two matrix resolvents for arbitrary ring
coordinates. This is independent of the choice of eigenvectors. -/
theorem matrix_identity (k : ℤ) (ξ : ℝ) (x y : E) :
    (∑ j, entry (Q.e ξ) (P.T x) (P.T y) j * Q.kernel k ξ j) =
      ∑ i, entry (P.basis k) x y i * inverse (P.omega k i) ξ := by
  have ht (u v) : ⟪P.T u,v⟫_ℂ = ⟪u,P.T v⟫_ℂ := P.T_symm u v
  rw [← diagonal_form,ht,Q.conjugated_inverse,solve,diagonal_form]

end TimeSpectrum

end Rings

end Ordered.MeridianDensity
end
