-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureHolder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Ordered.Proofs.PressureMesh

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## §23. Volume bounds for products of transfers -/

open Module Finset
open scoped InnerProductSpace

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private theorem norm_sq_singular_span {m : ℕ} (T : E →ₗ[ℂ] F)
    (v : Fin m → E) (hv : Orthonormal ℂ v) (eig : Fin m → ℝ)
    (he : ∀ i, (T.adjoint ∘ₗ T) (v i) = (eig i : ℂ) • v i) (c : Fin m → ℂ) :
    ‖T (∑ i, c i • v i)‖ ^ 2 = ∑ i, eig i * ‖c i‖ ^ 2 := by
  let x := ∑ i, c i • v i
  have hinner :
      ⟪x, (T.adjoint ∘ₗ T) x⟫_ℂ = ∑ i, (eig i : ℂ) * (‖c i‖ : ℂ) ^ 2 := by
    conv_lhs =>
      arg 3
      rw [show x = ∑ i, c i • v i from rfl, map_sum]
    rw [inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, he, inner_smul_right, inner_smul_right, show x = ∑ i, c i • v i from rfl,
      hv.inner_left_fintype]
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  change ⟪x, T.adjoint (T x)⟫_ℂ = _ at hinner
  rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at hinner
  apply Complex.ofReal_injective
  simpa [x] using hinner

private theorem norm_sq_onb {m : ℕ} (v : Fin m → E) (hv : Orthonormal ℂ v)
    (c : Fin m → ℂ) : ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h := norm_sq_singular_span (LinearMap.id : E →ₗ[ℂ] E) v hv (fun _ => 1)
    (fun _ => by simp) c
  simpa using h

private theorem rank_dependence {i : ℕ} (A : H →L[ℂ] H)
    (hr : LinearMap.rank A.toLinearMap ≤ i) (v : Fin (i + 1) → H) :
    ∃ c : Fin (i + 1) → ℂ, A (∑ j, c j • v j) = 0 ∧ ∃ j, c j ≠ 0 := by
  let w := fun j => A.toLinearMap.rangeRestrict (v j)
  have hd : ¬LinearIndependent ℂ w := by
    intro hi
    have hcard : ((i + 1 : ℕ) : Cardinal) ≤ LinearMap.rank A.toLinearMap := by
      simpa [Cardinal.mk_fintype] using hi.cardinal_lift_le_rank
    have hbad := hcard.trans hr
    exact (Nat.not_succ_le_self i) (by exact_mod_cast hbad)
  obtain ⟨c, hc, hn⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨c, ?_, hn⟩
  have he := congrArg A.toLinearMap.range.subtype hc
  rw [map_sum, map_zero] at he
  simp only [map_smul] at he
  rw [map_sum]
  simp only [map_smul]
  exact he

/-- Finite-dimensional singular values cannot increase on an isometric
domain restriction. The codomain may be restricted to the actual range. -/
theorem singular_restriction (K : H →L[ℂ] H) (T : E →ₗ[ℂ] F) (e : E →ₗᵢ[ℂ] H)
    (he : ∀ x, ‖K (e x)‖ = ‖T x‖) (i : ℕ) : T.singularValues i ≤ singular K i := by
  by_cases hi : i < finrank ℂ E
  swap
  · rw [T.singularValues_of_finrank_le (le_of_not_gt hi)]
    exact singular_nonneg _ _
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let u : Fin (i + 1) → Fin (finrank ℂ E) := Fin.castLE hi
  let v := fun j => b (u j)
  have hv : Orthonormal ℂ v := b.orthonormal.comp u (Fin.castLE_injective hi)
  have heig : ∀ j, (T.adjoint ∘ₗ T) (v j) = ((T.singularValues j ^ 2 : ℝ) : ℂ) • v j := by
    intro j
    rw [show (j : ℕ) = (u j).val from rfl, T.sq_singularValues_fin rfl]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl (u j)
  unfold singular
  refine le_csInf ⟨‖K - 0‖, 0, by simp, rfl⟩ ?_
  rintro _ ⟨A, hr, rfl⟩
  obtain ⟨c, hc, j, hj⟩ := rank_dependence A hr (fun j => e (v j))
  let x := ∑ j, c j • v j
  have hx : x ≠ 0 := fun h => hj (Fintype.linearIndependent_iff.mp hv.linearIndependent c h j)
  have hz : A (e x) = 0 := by simpa [x, map_sum] using hc
  have hl : T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
    apply (sq_le_sq₀ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, show x = ∑ j, c j • v j from rfl, norm_sq_onb v hv c,
      norm_sq_singular_span T v hv (fun j => T.singularValues j ^ 2) heig c, Finset.mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone (Nat.le_of_lt_succ j.isLt)) 2)
      (sq_nonneg _)
  have hu := (K - A).le_opNorm (e x)
  change ‖K (e x) - A (e x)‖ ≤ _ at hu
  rw [hz, sub_zero, he, e.norm_map] at hu
  exact le_of_mul_le_mul_right (hl.trans hu) (norm_pos_iff.mpr hx)

/-- Maximum possible volume growth on n-dimensional subspaces. -/
def leading (K : H →L[ℂ] H) (n : ℕ) := ∏ i ∈ range n, singular K i

theorem leading_nonneg (K : H →L[ℂ] H) (n : ℕ) : 0 ≤ leading K n :=
  prod_nonneg fun _ _ => singular_nonneg _ _

theorem volume_le (K : H →L[ℂ] H) (e : E →ₗᵢ[ℂ] H) :
    (K.toLinearMap ∘ₗ e.toLinearMap).normDet ≤ leading K (finrank ℂ E) := by
  let T := K.toLinearMap ∘ₗ e.toLinearMap
  change T.normDet ≤ _
  have hT : T.rangeRestrict.normDet = T.normDet := LinearMap.normDet_codRestrict _
  rw [← hT, LinearMap.normDet_eq_prod_singularValues]
  exact Finset.prod_le_prod₀ (fun _ _ => T.rangeRestrict.singularValues_nonneg _)
    fun i _ => singular_restriction K T.rangeRestrict e (fun _ => rfl) i

theorem volume_comp_le (K : H →L[ℂ] H) (f : E →ₗ[ℂ] H) :
    (K.toLinearMap ∘ₗ f).normDet ≤ leading K (finrank ℂ E) * f.normDet := by
  rw [LinearMap.normDet_comp]
  by_cases he : finrank ℂ f.range = finrank ℂ E
  · rw [← he]
    exact mul_le_mul_of_nonneg_right (volume_le K f.range.subtypeₗᵢ) f.normDet_nonneg
  · rw [LinearMap.normDet_eq_zero_iff_rank_range_ne.mpr he]
    simp

private def frame {n : ℕ} (v : Fin n → E) (hv : Orthonormal ℂ v) :
    EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] E where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖∑ i, x i • v i‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sq_onb _ hv, EuclideanSpace.norm_sq_eq]

private theorem frame_apply {n : ℕ} (v : Fin n → E) (hv : Orthonormal ℂ v) (i : Fin n) :
    frame v hv (EuclideanSpace.basisFun (Fin n) ℂ i) = v i := by
  simp [frame, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- The leading n finite-dimensional singular numbers are attained on
an orthonormal n-frame. -/
theorem finite_volume_frame (T : E →ₗ[ℂ] F) {n : ℕ} (hn : n ≤ finrank ℂ E) :
    ∃ e : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] E,
      (T ∘ₗ e.toLinearMap).normDet = ∏ i ∈ range n, T.singularValues i := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let v := fun j : Fin n => b (Fin.castLE hn j)
  have hv : Orthonormal ℂ v := b.orthonormal.comp _ (Fin.castLE_injective hn)
  let e := frame v hv
  refine ⟨e, ?_⟩
  have heig (j : Fin n) :
      (T.adjoint ∘ₗ T) (v j) = ((T.singularValues j ^ 2 : ℝ) : ℂ) • v j := by
    rw [show (j : ℕ) = (Fin.castLE hn j).val from rfl, T.sq_singularValues_fin rfl]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl _
  have he (i : Fin n) : (T ∘ₗ e.toLinearMap) (EuclideanSpace.basisFun (Fin n) ℂ i) =
      T (v i) := by change T (frame v hv _) = _; rw [frame_apply]
  have hg : Matrix.gram ℂ (fun i =>
      (T ∘ₗ e.toLinearMap) (EuclideanSpace.basisFun (Fin n) ℂ i)) =
      Matrix.diagonal (fun i : Fin n => ((T.singularValues i ^ 2 : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.gram_apply, he, he, ← LinearMap.adjoint_inner_right]
    change ⟪v i, (T.adjoint ∘ₗ T) (v j)⟫_ℂ = _
    rw [heig, inner_smul_right, orthonormal_iff_ite.mp hv, Matrix.diagonal_apply]
    split <;> simp_all only [mul_one, mul_zero]
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
    (prod_nonneg fun i _ => T.singularValues_nonneg i)).mp
  rw [← RCLike.ofReal_inj (K := ℂ),
    LinearMap.normDet_sq_eq_det_gram (T ∘ₗ e.toLinearMap) (EuclideanSpace.basisFun (Fin n) ℂ), hg,
    Matrix.det_diagonal, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_pow]
  simp

private theorem finite_tail (T : E →ₗ[ℂ] F) (i : ℕ) :
    ∃ V : Submodule ℂ E, finrank ℂ V ≤ i ∧
      ∀ x : E, ‖T (x - V.starProjection x)‖ ≤ T.singularValues i * ‖x‖ := by
  classical
  rcases le_total i (finrank ℂ E) with hi | hi
  swap
  · refine ⟨⊤, by simpa, fun x => ?_⟩
    rw [Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top, sub_self,
      map_zero, norm_zero]
    exact mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let v : Fin i → E := fun j => b (Fin.castLE hi j)
  let V := Submodule.span ℂ (Set.range v)
  have hv : Orthonormal ℂ v := b.orthonormal.comp _ (Fin.castLE_injective hi)
  refine ⟨V, (finrank_span_eq_card hv.linearIndependent).le.trans (by simp), fun x => ?_⟩
  let y := x - V.starProjection x
  have hy : ‖y‖ ≤ ‖x‖ := by
    rw [show y = Vᗮ.starProjection x from (V.starProjection_orthogonal_val x).symm]
    exact Vᗮ.norm_starProjection_apply_le _
  have he (j : Fin (finrank ℂ E)) :
      (T.adjoint ∘ₗ T) (b j) = ((T.singularValues j ^ 2 : ℝ) : ℂ) • b j := by
    rw [T.sq_singularValues_fin rfl]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl j
  have hz (j : Fin (finrank ℂ E)) (hj : j.val < i) : b.repr y j = 0 := by
    have hm : b j ∈ V := Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
    rw [b.repr_apply_apply]
    exact V.sub_starProjection_mem_orthogonal x _ hm
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (T.singularValues_nonneg _))
  change ‖T y‖ ≤ T.singularValues i * ‖y‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))).mp
  rw [← b.sum_repr y, norm_sq_singular_span T b b.orthonormal (fun j => T.singularValues j ^ 2) he,
    mul_pow, norm_sq_onb _ b.orthonormal, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases lt_or_ge j.val i with hj | hj
  · simp [hz j hj]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
    (T.singularValues_antitone hj) 2) (sq_nonneg _)

private theorem singular_compression (K : H →L[ℂ] H) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] (i : ℕ) :
    singular (K ∘L S.starProjection) i ≤
      (K.toLinearMap.domRestrict S).rangeRestrict.singularValues i := by
  let T := (K.toLinearMap.domRestrict S).rangeRestrict
  obtain ⟨V, hv, htail⟩ := finite_tail T i
  let F := (K ∘L S.subtypeL ∘L V.subtypeL) ∘L (V.orthogonalProjectionOnto ∘L S.orthogonalProjectionOnto)
  have hr : LinearMap.rank F.toLinearMap ≤ i := by
    have hV : Module.rank ℂ V ≤ i := by rw [← finrank_eq_rank]; exact_mod_cast hv
    exact (LinearMap.rank_comp_le_left (V.orthogonalProjectionOnto ∘L S.orthogonalProjectionOnto).toLinearMap
      (K ∘L S.subtypeL ∘L V.subtypeL).toLinearMap).trans ((LinearMap.rank_le_domain _).trans hV)
  apply (singular_le_dist _ F i hr).trans
  apply ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg _)
  intro x
  let u := S.orthogonalProjectionOnto x
  change ‖T u - T (V.starProjection u)‖ ≤ _
  rw [← map_sub]
  exact (htail u).trans (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le _)
    (T.singularValues_nonneg _))

/-- A common volume bound for all n-frames controls the leading product
on every finite-dimensional domain compression. -/
theorem compression_le (K : H →L[ℂ] H) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ e : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H,
      (K.toLinearMap ∘ₗ e.toLinearMap).normDet ≤ C)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    leading (K ∘L S.starProjection) n ≤ C := by
  let T := K.toLinearMap.domRestrict S
  have hu : leading (K ∘L S.starProjection) n ≤
      ∏ i ∈ range n, T.rangeRestrict.singularValues i :=
    Finset.prod_le_prod₀ (fun _ _ => singular_nonneg _ _) (fun i _ => singular_compression K S i)
  apply hu.trans
  by_cases hn : n ≤ finrank ℂ S
  · obtain ⟨e, he⟩ := finite_volume_frame T.rangeRestrict hn
    have heq : (T.rangeRestrict ∘ₗ e.toLinearMap).normDet =
        (T ∘ₗ e.toLinearMap).normDet :=
      LinearMap.normDet_codRestrict (p := T.range)
        (f := T ∘ₗ e.toLinearMap) (fun x => ⟨e x, rfl⟩)
    rw [← he, heq]
    exact h (S.subtypeₗᵢ.comp e)
  · rw [prod_eq_zero (mem_range.mpr (lt_of_not_ge hn))
      (T.rangeRestrict.singularValues_of_finrank_le le_rfl)]
    exact hc

/-- Operator-norm approximation by finite-rank maps. -/
def Approximable (K : H →L[ℂ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : H →L[ℂ] H, FiniteDimensional ℂ F.toLinearMap.range ∧ ‖K - F‖ < ε

theorem approximable_of_sum {K : H →L[ℂ] H} {p z : ℝ} (hp : 0 < p)
    (hs : HasSum (fun i => singular K i ^ p) z) : Approximable K := by
  intro ε hε
  obtain ⟨i, hi⟩ := (hs.summable.tendsto_atTop_zero.eventually
    (gt_mem_nhds (Real.rpow_pos_of_pos hε p))).exists
  have hlt : singular K i < ε := by
    by_contra! h
    exact hi.not_ge (Real.rpow_le_rpow hε.le h hp.le)
  unfold singular at hlt
  obtain ⟨_, ⟨F, hr, rfl⟩, hF⟩ :=
    exists_lt_of_csInf_lt (s := {r : ℝ | ∃ F : H →L[ℂ] H,
      LinearMap.rank F.toLinearMap ≤ i ∧ r = ‖K - F‖}) ⟨‖K - 0‖, 0, by simp, rfl⟩ hlt
  exact ⟨F, Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0), hF⟩

variable [CompleteSpace H]

theorem Approximable.projection {K : H →L[ℂ] H} (h : Approximable K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Submodule ℂ H) (_ : FiniteDimensional ℂ S), ‖K - K ∘L S.starProjection‖ < ε := by
  obtain ⟨F, hF, hε'⟩ := h ε hε
  let N := F.ker
  let S := Nᗮ
  have hN : CompleteSpace N := F.isClosed_ker.completeSpace_coe
  have hinj : Function.Injective (F.toLinearMap.rangeRestrict ∘ₗ S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : x.val ∈ N := congrArg Subtype.val hx
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp (x.property _ hx'))
  have hS : FiniteDimensional ℂ S := FiniteDimensional.of_injective _ hinj
  refine ⟨S, hS, lt_of_le_of_lt ?_ hε'⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y := x - S.starProjection x
  have hzero : F y = 0 := by
    have hy : y ∈ Nᗮᗮ := S.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at hy
    exact hy
  have hnorm : ‖y‖ ≤ ‖x‖ := by
    rw [show y = Sᗮ.starProjection x from (S.starProjection_orthogonal_val x).symm]
    exact Sᗮ.norm_starProjection_apply_le _
  change ‖K x - K (S.starProjection x)‖ ≤ _
  rw [← map_sub]
  have hl := (K - F).le_opNorm y
  change ‖K y - F y‖ ≤ _ at hl
  rw [hzero, sub_zero] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

omit [CompleteSpace H] in
theorem continuous_leading (n : ℕ) : Continuous (fun K : H →L[ℂ] H => leading K n) := by
  induction n with
  | zero => simp [leading, continuous_const]
  | succ n ih =>
    simp only [leading, Finset.prod_range_succ]
    exact ih.mul (singular_lipschitz n).continuous

/-- The volume inequality on finite frames passes to the full Hilbert
space via the finite-dimensional projections above. -/
theorem leading_mul_le (K A : H →L[ℂ] H) (ha : Approximable A) (n : ℕ) :
    leading (K * A) n ≤ leading K n * leading A n := by
  have hc : Continuous (fun B : H →L[ℂ] H => leading (K * B) n) :=
    (continuous_leading n).comp (continuous_const.mul continuous_id)
  have hframe (e : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H) :
      ((K * A).toLinearMap ∘ₗ e.toLinearMap).normDet ≤ leading K n * leading A n := by
    have h₁ := volume_comp_le K (A.toLinearMap ∘ₗ e.toLinearMap)
    have h₂ := volume_le A e
    rw [finrank_euclideanSpace, Fintype.card_fin] at h₁ h₂
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (leading_nonneg _ _))
  by_contra! hlt
  have he := (hc.tendsto A).eventually (lt_mem_nhds hlt)
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨S, hS, hsmall⟩ := ha.projection δ hδ
  have hne : dist (A ∘L S.starProjection) A < δ := by
    rw [dist_comm, dist_eq_norm]; exact hsmall
  exact (hu hne).not_ge (compression_le (K * A) n
    (mul_nonneg (leading_nonneg _ _) (leading_nonneg _ _)) hframe S)

end Ordered.Pressure
