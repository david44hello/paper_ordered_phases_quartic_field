-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatNorm
public import Ordered.Proofs.LatitudeRingHeatFlow
public import Ordered.Proofs.ChartsHeat
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real

/-! The heat operator of a finite graph is a uniform limit of polynomials in its resolvent, with an error that does not depend on the graph. So norm convergence of resolvents gives norm convergence of the heat, for two different graph families. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Polynomial
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : V →L[ℝ] V) (x : V)
theorem clm_sub : (A - B) x = A x - B x := rfl
theorem clm_add : (A + B) x = A x + B x := rfl
theorem clm_mul : (A * B) x = A (B x) := rfl
end

theorem ortho_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {κ : Type*}
    [Fintype κ] {b : κ → V} (hb : Orthonormal ℝ b) (c g : κ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ j, |g j| ≤ ε) : ‖∑ j, (c j * g j) • b j‖ ≤ ε * ‖∑ j, c j • b j‖ := by
  have hs (a : κ → ℝ) : ‖∑ j, a j • b j‖^2 = ∑ j, a j^2 := by
    rw [← real_inner_self_eq_norm_sq, hb.inner_sum]
    simp [sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, hs, hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hg j)).1 (abs_le.mp (hg j)).2)
    (sq_nonneg _)

theorem poly_eigen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] V)
    {x : V} {a : ℝ} (h : A x = a • x) (q : ℝ[X]) : (aeval A q) x = q.eval a • x := by
  have hp (n : ℕ) : (A^n) x = a^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', clm_mul, ih, map_smul, h, smul_smul, pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, clm_add, hp, hq, eval_add, add_smul]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, mul_smul, ← hp]
    simp [Algebra.algebraMap_eq_smul_one]

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

/-- An eigenvector of the resolvent is an eigenvector of the heat flow. -/
theorem flow_eigen (h : G.Valid) {u : ι → ℝ} (hu : u ≠ 0) {a : ℝ} (ha : solve h u = a • u)
    (t : ℝ) : a ∈ Icc (0:ℝ) 1 ∧ G.flow t u = Heat.multiplier t a • u := by
  have h1 : u = a • G.op u := by rw [← map_smul, ← ha, op_solve]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hu (by simpa using h1)
  have hpos : 0 < G.L2sq u := by
    refine lt_of_le_of_ne (sq_nn h u) fun h0 => hu ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (h.pos i).le (sq_nonneg (u i)))).mp h0.symm
    funext i
    have := h2 i (Finset.mem_univ i)
    simpa [(h.pos i).ne'] using this
  have h3 := h.integration_by_parts (solve h u) (solve h u)
  rw [op_solve, pair_self] at h3
  have h4 : G.pair (solve h u) u = a * G.L2sq u := by
    rw [ha, ← pair_self]
    simp only [Mesh.pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : G.L2sq (solve h u) = a^2 * G.L2sq u := by
    rw [ha]
    simp only [Mesh.L2sq, Mesh.mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h6 : 0 ≤ G.form (solve h u) (solve h u) := h.energy_nn _
  rw [h4, h5] at h3
  have h7 : 0 ≤ a := by
    by_contra hn
    have h71 := mul_neg_of_neg_of_pos (not_le.mp hn) hpos
    have h72 : 0 ≤ a^2 * G.L2sq u := by positivity
    linarith
  have h8 : a ≤ 1 := by
    by_contra hn
    have : a * G.L2sq u < a^2 * G.L2sq u := by
      apply mul_lt_mul_of_pos_right _ hpos
      nlinarith [not_le.mp hn]
    linarith
  refine ⟨⟨h7,h8⟩,?_⟩
  have hop : G.op u = a⁻¹ • u := by
    conv_rhs => rw [h1]
    rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
  have hl : G.lap u = (a⁻¹ - 1) • u := by rw [lap_eq, hop, sub_smul, one_smul]
  have hf (s : ℝ) : G.lap (G.flow s u) = (a⁻¹ - 1) • G.flow s u := by
    have h9 := flow_solve h s u
    have h10 := congrArg G.op h9
    rw [op_solve, ha, map_smul, map_smul] at h10
    have h11 : G.op (G.flow s u) = a⁻¹ • G.flow s u := by
      conv_rhs => rw [← h10]
      rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [lap_eq, h11, sub_smul, one_smul]
  funext i
  let y (s : ℝ) := exp (s * (a⁻¹ - 1)) * G.flow s u i
  have hy (s : ℝ) : HasDerivAt y 0 s := by
    have e1 : HasDerivAt (fun s : ℝ => exp (s * (a⁻¹ - 1)))
        (exp (s * (a⁻¹ - 1)) * (a⁻¹ - 1)) s := by
      simpa using ((hasDerivAt_id' s).mul_const (a⁻¹ - 1)).exp
    refine (e1.mul (G.flow_deriv u s i)).congr_deriv ?_
    rw [hf]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hc : y t = y 0 := is_const_of_deriv_eq_zero (fun s => (hy s).differentiableAt)
    (fun s => (hy s).deriv) t 0
  have h0 : y 0 = u i := by simp [y, G.flow_zero]
  rw [h0] at hc
  rw [Pi.smul_apply, smul_eq_mul, Heat.multiplier, if_neg ha0, exp_neg, ← hc]
  simp only [y]
  field_simp

section Two
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {κ : Type*} [Fintype κ] {H : Mesh κ} (Q : Cells μ G) (R : Cells μ H)

/-- The error of a polynomial on the unit interval bounds the operator error. -/
theorem heat_poly (h : G.Valid) {t ε : ℝ} (q : ℝ[X]) (hε : 0 ≤ ε)
    (hq : ∀ x ∈ Icc (0:ℝ) 1, |q.eval x - Heat.multiplier t x| ≤ ε) :
    ‖heatOp Q t - aeval (solveOp Q h) q‖ ≤ 3*ε := by
  let A := solveOp Q h
  let V : Submodule ℝ (Space μ) := LinearMap.range (up Q).toLinearMap
  have : FiniteDimensional ℝ V := inferInstance
  have hA : ∀ v ∈ V, A.toLinearMap v ∈ V := fun v _ => ⟨_,rfl⟩
  let T : V →ₗ[ℝ] V := A.toLinearMap.restrict hA
  have hT : T.IsSymmetric := fun x y => conj_symm Q h _ (solve_symm h) x.1 y.1
  let b := hT.eigenvectorBasis rfl
  have hbA (j) : A (b j) = hT.eigenvalues rfl j • (b j : Space μ) :=
    congrArg Subtype.val (hT.apply_eigenvectorBasis rfl j)
  let g (j) := Heat.multiplier t (hT.eigenvalues rfl j) - q.eval (hT.eigenvalues rfl j)
  have hbB (j) : |g j| ≤ ε ∧ (heatOp Q t - aeval A q) (b j) = g j • (b j : Space μ) := by
    obtain ⟨u,hu⟩ := (b j).2
    change up Q u = _ at hu
    have hb0 : (b j : Space μ) ≠ 0 := by
      intro h0
      have := b.orthonormal.1 j
      change ‖(b j : Space μ)‖ = 1 at this
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hb0 (by rw [← hu, map_zero])
    have hs : solve h u = hT.eigenvalues rfl j • u := by
      have h1 := hbA j
      rw [← hu] at h1
      change up Q (solve h (down Q (up Q u))) = _ at h1
      have h2 := congrArg (down Q) h1
      rwa [down_up Q h, down_up Q h, map_smul, down_up Q h] at h2
    obtain ⟨hm,hf⟩ := flow_eigen h hu0 hs t
    refine ⟨by rw [abs_sub_comm]; exact hq _ hm, ?_⟩
    rw [clm_sub, poly_eigen A (hbA j), sub_smul]
    congr 1
    rw [← hu]
    change up Q (G.flow t (down Q (up Q u))) = _
    rw [down_up Q h, hf, map_smul]
  have ho : Orthonormal ℝ fun j => (b j : Space μ) :=
    b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := up Q (down Q x)
  let z := x - y
  have hd : down Q z = 0 := by rw [map_sub, down_up Q h, sub_self]
  have hz : (heatOp Q t - aeval A q) z = -(q.eval 0) • z := by
    have h1 : A z = (0:ℝ) • z := by
      change up Q (solve h (down Q z)) = _
      rw [hd, map_zero, map_zero, zero_smul]
    have h2 : heatOp Q t z = 0 := by
      change up Q (G.flow t (down Q z)) = _
      rw [hd, map_zero, map_zero]
    rw [clm_sub, poly_eigen A h1, h2, zero_sub, neg_smul]
  have h0 : |q.eval 0| ≤ ε := by
    have := hq 0 ⟨le_rfl,zero_le_one⟩
    rwa [Heat.multiplier_zero, sub_zero] at this
  let yv : V := ⟨y,⟨_,rfl⟩⟩
  have hy : y = ∑ j, (⟪b j, yv⟫ : ℝ) • (b j : Space μ) := by
    have h3 := congrArg Subtype.val (b.sum_repr yv)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] at h3
    exact h3.symm
  have hy1 : ‖(heatOp Q t - aeval A q) y‖ ≤ ε * ‖y‖ := by
    have h4 := ortho_bound ho (fun j => ⟪b j, yv⟫) g hε fun j => (hbB j).1
    rw [← hy] at h4
    refine le_of_eq_of_le ?_ h4
    congr 1
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, (hbB j).2, smul_smul]
  have hy2 : ‖y‖ ≤ ‖x‖ := down_norm Q h x
  have hz2 : ‖z‖ ≤ 2*‖x‖ := (norm_sub_le _ _).trans (by linarith)
  have hx : x = y + z := by simp [z]
  calc ‖(heatOp Q t - aeval A q) x‖ = ‖(heatOp Q t - aeval A q) y + (heatOp Q t - aeval A q) z‖ := by
        rw [← map_add, ← hx]
    _ ≤ ε * ‖x‖ + ε * (2*‖x‖) := by
        refine (norm_add_le _ _).trans (add_le_add
          (hy1.trans (mul_le_mul_of_nonneg_left hy2 hε)) ?_)
        rw [hz, norm_smul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul h0 hz2 (norm_nonneg _) hε
    _ = _ := by ring

end Two

section Families
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {I J : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {G : ∀ i, Mesh (I i)} {H : ∀ i, Mesh (J i)}

/-- Two graph families with the same limit resolvent have close heat operators. -/
theorem heat_close (Q : ∀ i, Cells μ (G i)) (R : ∀ i, Cells μ (H i))
    (hG : ∀ i, (G i).Valid) (hH : ∀ i, (H i).Valid) {L : Space μ →L[ℝ] Space μ}
    (h1 : Tendsto (fun i => solveOp (Q i) (hG i)) atTop (𝓝 L))
    (h2 : Tendsto (fun i => solveOp (R i) (hH i)) atTop (𝓝 L)) {t ε : ℝ} (ht : 0 < t)
    (hε : 0 < ε) : ∃ N, ∀ i ≥ N, ∀ j ≥ N, ‖heatOp (Q i) t - heatOp (R j) t‖ ≤ ε := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (Heat.continuous_multiplier ht) (ε/12) (by positivity)
  have hc : Continuous fun A : Space μ →L[ℝ] Space μ => aeval A q := Polynomial.continuous_aeval q
  have k1 := (Metric.tendsto_nhds.mp ((hc.tendsto L).comp h1)) (ε/8) (by positivity)
  have k2 := (Metric.tendsto_nhds.mp ((hc.tendsto L).comp h2)) (ε/8) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (k1.and k2)
  refine ⟨N, fun i hi j hj => ?_⟩
  have a1 := heat_poly (Q i) (hG i) (t := t) q (ε := ε/12) (by positivity) fun x hx => (hq x hx).le
  have a2 := heat_poly (R j) (hH j) (t := t) q (ε := ε/12) (by positivity) fun x hx => (hq x hx).le
  have a3 := (hN i hi).1
  have a4 := (hN j hj).2
  rw [dist_eq_norm] at a3 a4
  simp only [Function.comp_apply] at a3 a4
  have he : heatOp (Q i) t - heatOp (R j) t =
      (heatOp (Q i) t - aeval (solveOp (Q i) (hG i)) q) -
      (heatOp (R j) t - aeval (solveOp (R j) (hH j)) q) +
      ((aeval (solveOp (Q i) (hG i)) q - aeval L q) -
       (aeval (solveOp (R j) (hH j)) q - aeval L q)) := by abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have b1 := norm_sub_le (heatOp (Q i) t - aeval (solveOp (Q i) (hG i)) q)
      (heatOp (R j) t - aeval (solveOp (R j) (hH j)) q)
  have b2 := norm_sub_le (aeval (solveOp (Q i) (hG i)) q - aeval L q)
       (aeval (solveOp (R j) (hH j)) q - aeval L q)
  linarith

end Families

end Ordered.Charts.RingHeat
end
