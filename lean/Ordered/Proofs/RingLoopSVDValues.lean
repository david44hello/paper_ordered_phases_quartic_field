-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureMesh
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! Approximation numbers from an ordered quadratic expansion, and their
invariance under the adjoint. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace Ordered.RingLoop.SVD
open Pressure

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} {v : ℕ → H} {s : ℕ → ℝ}

omit [CompleteSpace H] in
theorem singular_upper (hv : Orthonormal ℂ v) (hs : Antitone s) (h0 : ∀ i, 0 ≤ s i)
    (h : ∀ u, HasSum (fun i => s i ^ 2 * ‖⟪v i,u⟫_ℂ‖ ^ 2) (‖A u‖ ^ 2)) (i : ℕ) :
    singular A i ≤ s i := by
  classical
  let t := (Finset.range i).image v
  let S := Submodule.span ℂ (t : Set H)
  have hS : FiniteDimensional ℂ S := FiniteDimensional.span_finset ℂ t
  have hr : Module.rank ℂ S ≤ i := (rank_span_finset_le t).trans
    (by exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range i))
  have hP : LinearMap.rank (A.comp S.starProjection).toLinearMap ≤ i :=
    (LinearMap.rank_comp_le_right S.orthogonalProjectionOnto.toLinearMap
      (A.comp S.subtypeL).toLinearMap).trans
        ((LinearMap.rank_le_range S.orthogonalProjectionOnto.toLinearMap).trans hr)
  refine (singular_le_dist A _ i hP).trans (ContinuousLinearMap.opNorm_le_bound _ (h0 i) ?_)
  intro x
  let y := x - S.starProjection x
  have hy : y ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
  have hn : ‖y‖ ≤ ‖x‖ := by
    rw [show y = Sᗮ.starProjection x from (S.starProjection_orthogonal_val x).symm]
    exact Sᗮ.norm_starProjection_apply_le _
  change ‖A x - A (S.starProjection x)‖ ≤ _
  rw [← map_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (h0 i))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (h0 i) (norm_nonneg _))).mp
  rw [mul_pow]
  have hb : HasSum (fun j => s i ^ 2 * ‖⟪v j,y⟫_ℂ‖ ^ 2) (s i ^ 2 * ∑' j, ‖⟪v j,y⟫_ℂ‖ ^ 2) :=
    (hv.inner_products_summable y).hasSum.mul_left _
  refine (hasSum_le (fun j => ?_) (h y) hb).trans
    (mul_le_mul_of_nonneg_left (hv.tsum_inner_products_le y) (sq_nonneg _))
  by_cases hj : j < i
  · have hz : ⟪v j,y⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy _
      (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem v (Finset.mem_range.mpr hj))))
    simp [hz]
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h0 j) (hs (not_lt.mp hj)) 2) (sq_nonneg _)

omit [CompleteSpace H] in
theorem singular_lower (hv : Orthonormal ℂ v) (hs : Antitone s) (h0 : ∀ i, 0 ≤ s i)
    (h : ∀ u, HasSum (fun i => s i ^ 2 * ‖⟪v i,u⟫_ℂ‖ ^ 2) (‖A u‖ ^ 2)) (i : ℕ) :
    s i ≤ singular A i := by
  refine le_csInf ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨G,hr,rfl⟩
  have hG : FiniteDimensional ℂ G.toLinearMap.range :=
    Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
  let w : Fin (i+1) → H := fun j => v j
  have hw : Orthonormal ℂ w := hv.comp _ Fin.val_injective
  let L := Fintype.linearCombination ℂ w
  have hk : (G.toLinearMap.rangeRestrict ∘ₗ L).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fin_fun]
    exact (Module.finrank_le_of_rank_le hr).trans_lt i.lt_succ_self
  obtain ⟨c,hc,hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let x := L c
  have hG0 : G x = 0 := congrArg Subtype.val hc
  have hx : x ≠ 0 := fun hz => hc0
    (hw.linearIndependent.fintypeLinearCombination_injective (hz.trans (map_zero L).symm))
  have hxs : x = ∑ j, c j • w j := Fintype.linearCombination_apply ℂ w c
  have hin (j : Fin (i+1)) : ⟪v j,x⟫_ℂ = c j := by
    rw [hxs]
    exact hw.inner_right_fintype c j
  have hnx : ‖x‖ ^ 2 = ∑ j ∈ Finset.range (i+1), ‖⟪v j,x⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_range]
    simp only [hin]
    rw [hxs]
    have hq := hw.inner_sum c c Finset.univ
    simp only [inner_self_eq_norm_sq_to_K,Complex.conj_mul'] at hq
    exact Complex.ofReal_injective (by push_cast; exact hq)
  have hl : s i ^ 2 * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
    rw [hnx,Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (sum_le_hasSum (Finset.range (i+1)) (fun j _ => by positivity) (h x))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i)
      (hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) 2) (sq_nonneg _)
  rw [← mul_pow] at hl
  have hp := norm_pos_iff.mpr hx
  have hle := (A-G).le_opNorm x
  change ‖A x - G x‖ ≤ _ at hle
  rw [hG0,sub_zero] at hle
  exact le_of_mul_le_mul_right (((sq_le_sq₀ (mul_nonneg (h0 i) hp.le)
    (norm_nonneg _)).mp hl).trans hle) hp

omit [CompleteSpace H] in
theorem singular_eq (hv : Orthonormal ℂ v) (hs : Antitone s) (h0 : ∀ i, 0 ≤ s i)
    (h : ∀ u, HasSum (fun i => s i ^ 2 * ‖⟪v i,u⟫_ℂ‖ ^ 2) (‖A u‖ ^ 2)) (i : ℕ) :
    singular A i = s i :=
  le_antisymm (singular_upper hv hs h0 h i) (singular_lower hv hs h0 h i)

theorem rank_adjoint {G : H →L[ℂ] H} {i : ℕ} (h : LinearMap.rank G.toLinearMap ≤ i) :
    LinearMap.rank G.adjoint.toLinearMap ≤ i := by
  let S := G.toLinearMap.range
  have hS : FiniteDimensional ℂ S :=
    Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  have he : G.adjoint = G.adjoint.comp S.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change _ = ⟪G.adjoint (S.starProjection x),y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (show G y ∈ S from ⟨y,rfl⟩)]
  rw [he]
  exact (LinearMap.rank_comp_le_right S.orthogonalProjectionOnto.toLinearMap
      (G.adjoint.comp S.subtypeL).toLinearMap).trans
        ((LinearMap.rank_le_range S.orthogonalProjectionOnto.toLinearMap).trans h)

theorem singular_adjoint_le (A : H →L[ℂ] H) (i : ℕ) : singular A.adjoint i ≤ singular A i := by
  refine le_csInf ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨G,hr,rfl⟩
  refine (singular_le_dist A.adjoint G.adjoint i (rank_adjoint hr)).trans_eq ?_
  rw [← map_sub]
  exact LinearIsometryEquiv.norm_map _ _

theorem singular_adjoint (A : H →L[ℂ] H) (i : ℕ) : singular A.adjoint i = singular A i := by
  refine le_antisymm (singular_adjoint_le A i) ?_
  simpa only [ContinuousLinearMap.adjoint_adjoint] using singular_adjoint_le A.adjoint i

end Ordered.RingLoop.SVD
end
