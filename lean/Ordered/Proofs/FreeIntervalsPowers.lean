-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsSegments

/-! Singular values of powers on a Hilbert space, in the approximation
number convention of Pressure. The lower bound comes from the kernel of
a finite-rank competitor. Multiplicative volume bounds give the reverse
inequality for approximable operators. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open Pressure

section
variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [CompleteSpace B]

omit [CompleteSpace B] in
theorem singular_mul (A B' : B →L[ℂ] B) (i : ℕ) :
    singular (A * B') i ≤ singular A i * ‖B'‖ := by
  by_cases h : ‖B'‖ = 0
  · have he := norm_eq_zero.mp h
    subst B'
    simpa using singular_le_dist (0 : B →L[ℂ] B) 0 i (by simp)
  have hp : 0 < ‖B'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  rw [← div_le_iff₀ hp]
  unfold singular
  refine le_csInf ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨Y,hr,rfl⟩
  rw [div_le_iff₀ hp]
  have hk : LinearMap.rank (Y * B').toLinearMap ≤ i :=
    (LinearMap.rank_comp_le_left B'.toLinearMap Y.toLinearMap).trans hr
  refine (singular_le_dist (A * B') (Y * B') i hk).trans ?_
  rw [← sub_mul]
  exact norm_mul_le _ _

end

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H}

theorem norm_growth (ha : A.adjoint = A) {r : ℝ} (hr : 0 ≤ r)
    (x : H) (hx : r * ‖x‖ ≤ ‖A x‖) (n : ℕ) :
    r^n * ‖x‖ ≤ ‖(A^n) x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : r * ‖A x‖ ≤ ‖A (A x)‖ := by
      by_cases h0 : x = 0
      · simp [h0]
      have he : ‖A x‖^2 ≤ ‖x‖ * ‖A (A x)‖ := by
        have hi := norm_inner_le_norm (𝕜 := ℂ) x (A (A x))
        rw [← ContinuousLinearMap.adjoint_inner_left,ha] at hi
        simpa [inner_self_eq_norm_sq_to_K] using hi
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
      calc
        _ = (r * ‖x‖) * ‖A x‖ := by ring
        _ ≤ ‖A x‖ ^ 2 := by rw [sq]; gcongr
        _ ≤ _ := he
    rw [pow_succ,mul_assoc,pow_succ]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (ih (A x) h)

theorem lower_power (ha : A.adjoint = A) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    singular A i ^ n ≤ singular (A^n) i := by
  refine le_csInf ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨B,hr,rfl⟩
  let N := B.ker
  let S := Nᗮ
  have hN : CompleteSpace N := B.isClosed_ker.completeSpace_coe
  have hinj : Function.Injective (B.toLinearMap.rangeRestrict ∘ₗ S.subtype) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hx' : x.val ∈ N := congrArg Subtype.val hx
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp (x.property _ hx'))
  have hs : Module.rank ℂ S ≤ i := (LinearMap.rank_le_of_injective _ hinj).trans hr
  have hP : LinearMap.rank (A.comp S.starProjection).toLinearMap ≤ i :=
    (LinearMap.rank_comp_le_right S.orthogonalProjectionOnto.toLinearMap
      (A.comp S.subtypeL).toLinearMap).trans
        ((LinearMap.rank_le_range S.orthogonalProjectionOnto.toLinearMap).trans hs)
  let c := ‖A^n-B‖ ^ ((1:ℝ)/n)
  have cn : 0 ≤ c := by unfold c; positivity
  have he : c^n = ‖A^n-B‖ := by
    unfold c
    rw [← Real.rpow_mul_natCast (norm_nonneg _),div_mul_cancel₀ _ (by positivity),
      Real.rpow_one]
  refine (pow_le_pow_left₀ (singular_nonneg _ _)
    ((singular_le_dist A (A.comp S.starProjection) i hP).trans ?_) n).trans_eq he
  apply ContinuousLinearMap.opNorm_le_bound _ cn
  intro x
  let y := x - S.starProjection x
  have hy : B y = 0 := by
    have h : y ∈ Nᗮᗮ := S.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at h
    exact h
  have hnorm : ‖y‖ ≤ ‖x‖ := by
    rw [show y = Sᗮ.starProjection x from (S.starProjection_orthogonal_val x).symm]
    exact Sᗮ.norm_starProjection_apply_le _
  change ‖A x - A (S.starProjection x)‖ ≤ _
  rw [← map_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left hnorm cn)
  change ‖A y‖ ≤ c * ‖y‖
  by_cases h0 : y = 0
  · simp [h0]
  have hpos := norm_pos_iff.mpr h0
  rw [← div_le_iff₀ hpos]
  apply le_of_pow_le_pow_left₀ hn.ne' cn
  rw [he]
  apply le_of_mul_le_mul_right _ hpos
  have hb := (A^n-B).le_opNorm y
  change ‖(A^n) y - B y‖ ≤ _ at hb
  rw [hy,sub_zero] at hb
  exact (norm_growth ha (div_nonneg (norm_nonneg _) hpos.le) y
    (div_mul_cancel₀ _ hpos.ne').le n).trans hb

theorem volume_power (h : Approximable A) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    leading (A^n) i ≤ leading A i ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [pow_succ,pow_succ]
    exact (leading_mul_le _ _ h i).trans
      (mul_le_mul_of_nonneg_right ih (leading_nonneg _ _))

omit [CompleteSpace H] in
theorem monotone_index (A : H →L[ℂ] H) : Antitone (singular A) := by
  intro i j hij
  refine le_csInf ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨B,hr,rfl⟩
  exact singular_le_dist A B j (hr.trans (by exact_mod_cast hij))

theorem singular_power (ha : A.adjoint = A) (h : Approximable A) {n : ℕ} (hn : 0 < n)
    (i : ℕ) : singular (A^n) i = singular A i ^ n := by
  refine le_antisymm ?_ (lower_power ha hn i)
  rcases (singular_nonneg A i).eq_or_lt with hz|hp
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ',← hz,zero_pow (by omega : m+1 ≠ 0)]
    exact (singular_mul A (A^m) i).trans (by rw [← hz,zero_mul])
  have hl : 0 < leading A i := Finset.prod_pos fun j hj =>
    hp.trans_le (monotone_index A (Finset.mem_range.mp hj).le)
  have he : leading A i ^ n ≤ leading (A^n) i := by
    rw [leading,leading,← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (singular_nonneg _ _) _)
      (fun j _ => lower_power ha hn j)
  have hu := volume_power h hn (i+1)
  simp only [leading,Finset.prod_range_succ,mul_pow] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hl n)
  exact (mul_le_mul_of_nonneg_right he (singular_nonneg _ _)).trans hu

end Ordered.MeridianApprox.FreeIntervals
end
