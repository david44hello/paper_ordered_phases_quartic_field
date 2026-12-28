-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFree
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Ordered frequencies of the meridian pencil

We prove the comparison needed for continuity at crossings by imposing
`n-1` orthogonality constraints. No choice of continuous eigenvectors
is required. The meridian operator includes the free mass one.
-/

open scoped RealInnerProductSpace
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {T S : E →ₗ[ℝ] E}

private theorem eigen_expansion (h : T.IsSymmetric) (hn : finrank ℝ E = n) (x : E) :
    ⟪T x, x⟫ = ∑ j, h.eigenvalues hn j * ⟪h.eigenvectorBasis hn j, x⟫ ^ 2 := by
  rw [← (h.eigenvectorBasis hn).sum_inner_mul_inner (T x) x]
  refine sum_congr rfl fun j _ => ?_
  rw [h x, h.apply_eigenvectorBasis, real_inner_smul_right,
    real_inner_comm (h.eigenvectorBasis hn j) x, RCLike.ofReal_real_eq_id, id_eq]
  ring

omit [FiniteDimensional ℝ E] in
private theorem expansion_norm (u : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ j, ⟪u j, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← u.sum_inner_mul_inner x x]
  exact sum_congr rfl fun j _ => by rw [real_inner_comm x, sq]

/-- Comparison for the descending eigenvalues under a scalar quadratic form bound. -/
theorem eigenvalue_comparison (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℝ E = n) {c : ℝ} (h : ∀ x : E, ⟪T x, x⟫ ≤ ⟪S x, x⟫ + c * ‖x‖ ^ 2)
    (i : Fin n) : hT.eigenvalues hn i ≤ hS.eigenvalues hn i + c := by
  let u := hT.eigenvectorBasis hn
  let v := hS.eigenvectorBasis hn
  let L : E →ₗ[ℝ] ({j : Fin n // j ≠ i} → ℝ) :=
    LinearMap.pi fun j => innerₗ E (if i < j.1 then u j.1 else v j.1)
  have hdim : finrank ℝ ({j : Fin n // j ≠ i} → ℝ) < finrank ℝ E := by
    rw [Module.finrank_pi, hn]
    simpa using Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (not_not.mpr rfl)
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  have he (j : Fin n) (hj : j ≠ i) :
      ⟪if i < j then u j else v j, x⟫ = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
  have h₁ : hT.eigenvalues hn i * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
    rw [eigen_expansion hT hn, expansion_norm u, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt j i with hj | hj
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hj) (sq_nonneg _)
    · have hz : ⟪u j, x⟫ = 0 := by simpa [hj] using he j hj.ne'
      simp [← show u = hT.eigenvectorBasis hn from rfl, hz]
  have h₂ : ⟪S x, x⟫ ≤ hS.eigenvalues hn i * ‖x‖ ^ 2 := by
    rw [eigen_expansion hS hn, expansion_norm v, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt i j with hj | hj
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hn hj) (sq_nonneg _)
    · have hz : ⟪v j, x⟫ = 0 := by simpa [not_lt.mpr hj.le] using he j hj.ne
      simp [← show v = hS.eigenvectorBasis hn from rfl, hz]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx₀) 2)
  rw [add_mul]
  exact h₁.trans ((h x).trans (add_le_add_left h₂ _))

/-- A coordinate-free version of the orthonormal meridian matrices.
`d` may be taken equal to the inverse square of the maximal radius. -/
structure Meridian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  B : E →ₗ[ℝ] E
  D : E →ₗ[ℝ] E
  symmB : B.IsSymmetric
  symmD : D.IsSymmetric
  d : ℝ
  hd : 0 < d
  mass : ∀ x, ‖x‖ ^ 2 ≤ ⟪B x, x⟫
  radius : ∀ x, d * ‖x‖ ^ 2 ≤ ⟪D x, x⟫

namespace Meridian

variable (M : Meridian E)

def pencil (q : ℝ) : E →ₗ[ℝ] E := M.B + q ^ 2 • M.D

omit [FiniteDimensional ℝ E] in
theorem symm (q : ℝ) : (M.pencil q).IsSymmetric :=
  M.symmB.add (M.symmD.smul (by simp))

def eig (i : Fin (finrank ℝ E)) (q : ℝ) : ℝ := (M.symm q).eigenvalues rfl i

omit [FiniteDimensional ℝ E] in
theorem form (q : ℝ) (x : E) :
    ⟪M.pencil q x, x⟫ = ⟪M.B x, x⟫ + q ^ 2 * ⟪M.D x, x⟫ := by
  simp [pencil, inner_add_left, real_inner_smul_left]

private theorem form_abs (L : E →ₗ[ℝ] E) (x : E) :
    |⟪L x, x⟫| ≤ ‖L.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact (norm_inner_le_norm (L x) x).trans
    (mul_le_mul_of_nonneg_right (L.toContinuousLinearMap.le_opNorm x) (norm_nonneg _))

theorem eig_le (i : Fin (finrank ℝ E)) (q p : ℝ) :
    M.eig i q ≤ M.eig i p + |q ^ 2 - p ^ 2| * ‖M.D.toContinuousLinearMap‖ := by
  refine eigenvalue_comparison (M.symm q) (M.symm p) rfl (fun x => ?_) i
  rw [form, form]
  have ht := (le_abs_self ((q ^ 2 - p ^ 2) * ⟪M.D x, x⟫))
  rw [abs_mul] at ht
  linarith [mul_le_mul_of_nonneg_left (form_abs M.D x) (abs_nonneg (q ^ 2 - p ^ 2))]

theorem continuous_eig (i : Fin (finrank ℝ E)) : Continuous (M.eig i) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let r : ℝ → ℝ := fun q => |q ^ 2 - p ^ 2| * ‖M.D.toContinuousLinearMap‖
  have hr : Tendsto r (𝓝 p) (𝓝 0) := by
    have h : Continuous r := by unfold r; fun_prop
    simpa [r] using! h.tendsto p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun q => M.eig i p - r q) (h := fun q => M.eig i p + r q) ?_ ?_ ?_ (M.eig_le i · p)
  · simpa using! (tendsto_const_nhds (x := M.eig i p)).sub hr
  · simpa using! (tendsto_const_nhds (x := M.eig i p)).add hr
  · intro q
    rw [sub_le_iff_le_add]
    simpa [r, abs_sub_comm] using M.eig_le i p q

theorem eig_bounds (i : Fin (finrank ℝ E)) (q : ℝ) :
    1 + M.d * q ^ 2 ≤ M.eig i q ∧
    M.eig i q ≤ ‖M.B.toContinuousLinearMap‖ + q ^ 2 * ‖M.D.toContinuousLinearMap‖ := by
  let u := (M.symm q).eigenvectorBasis rfl i
  have hu : ‖u‖ = 1 := OrthonormalBasis.norm_eq_one _ i
  have huv : M.pencil q u = M.eig i q • u :=
    (M.symm q).apply_eigenvectorBasis rfl i
  have he : M.eig i q = ⟪M.pencil q u, u⟫ := by
    rw [huv, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  rw [he, form]
  constructor
  · have hB := M.mass u
    have hD := M.radius u
    rw [hu, one_pow] at hB hD
    linarith [mul_le_mul_of_nonneg_left hD (sq_nonneg q)]
  · have hB := (le_abs_self _).trans (form_abs M.B u)
    have hD := (le_abs_self _).trans (form_abs M.D u)
    rw [hu, one_pow, mul_one] at hB hD
    exact add_le_add hB (mul_le_mul_of_nonneg_left hD (sq_nonneg q))

/-- Ordered square roots of the eigenvalues of `B + q² D`. The comparison
constants are independent of the mesh, the mode and the eigenvalue index. -/
def band (i : Fin (finrank ℝ E)) : Band where
  freq q := √(M.eig i q)
  cont := (M.continuous_eig i).sqrt
  a := √(min 1 M.d / 2)
  A := √(1 + ‖M.B.toContinuousLinearMap‖ + ‖M.D.toContinuousLinearMap‖)
  ha := by have := M.hd; positivity
  hA := by positivity
  lower q hq := by
    have hd := M.hd
    have hm : 0 < min 1 M.d := lt_min one_pos hd
    rw [← sqrt_sq (show 0 ≤ 1 + q by positivity), ← sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    apply le_trans _ (M.eig_bounds i q).1
    linarith [mul_nonneg hm.le (sq_nonneg (1 - q)), min_le_left (1:ℝ) M.d,
      mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) M.d) (sq_nonneg q)]
  upper q hq := by
    rw [← sqrt_sq (show 0 ≤ 1 + q by positivity), ← sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    apply le_trans (M.eig_bounds i q).2
    have h₁ : 1 ≤ (1 + q) ^ 2 := by nlinarith
    have h₂ : q ^ 2 ≤ (1 + q) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg M.B.toContinuousLinearMap),
      mul_le_mul_of_nonneg_left h₂ (norm_nonneg M.D.toContinuousLinearMap)]

theorem band_sq (i : Fin (finrank ℝ E)) (q : ℝ) :
    (M.band i).freq q ^ 2 = (M.symm q).eigenvalues rfl i := by
  have := M.hd
  exact Real.sq_sqrt ((by positivity : 0 ≤ 1 + M.d * q ^ 2).trans (M.eig_bounds i q).1)

end Meridian

end Ordered.Longitude
