-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsPowers

/-! Finite-rank approximation from a uniform Bessel bound.
Choose a finite orthonormal family within ε² of the supremal square
sum. Adding a unit vector from its perpendicular space costs at most ε². -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open Pressure SlabTransfer LineOperator

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem extend_frame {I : Type} {v : I → H} (hv : Orthonormal ℂ v)
    {u : H} (hu : ‖u‖ = 1) (hp : u ∈ (Submodule.span ℂ (range v))ᗮ) :
    Orthonormal ℂ (fun i : Option I => i.elim u v) := by
  classical
  have h₁ (i : I) := (Submodule.mem_orthogonal _ _).mp hp (v i)
    (Submodule.subset_span ⟨i,rfl⟩)
  have h₂ (i : I) := (Submodule.mem_orthogonal' _ _).mp hp (v i)
    (Submodule.subset_span ⟨i,rfl⟩)
  rw [orthonormal_iff_ite]
  rintro (_|i) (_|j) <;>
    simp [inner_self_eq_norm_sq_to_K,hu,h₁,h₂,orthonormal_iff_ite.mp hv]

omit [CompleteSpace H] in
theorem approximable_of_bessel (A : H →L[ℂ] H) {M : ℝ}
    (hB : ∀ (I : Type) [Fintype I] (v : I → H), Orthonormal ℂ v →
      (∑ i, ‖A (v i)‖^2) ≤ M) : Approximable A := by
  classical
  intro ε hε
  let C := {r : ℝ | ∃ (I : Type) (_ : Fintype I) (v : I → H),
    Orthonormal ℂ v ∧ (∑ i, ‖A (v i)‖^2) = r}
  have hc : BddAbove C := by
    refine ⟨M,?_⟩
    rintro _ ⟨I,fi,v,hv,rfl⟩
    exact hB I v hv
  have hn : C.Nonempty :=
    ⟨_,Empty,inferInstance,fun _ => 0,by simp,rfl⟩
  obtain ⟨_,⟨I,fi,v,hv,rfl⟩,hl⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup C) (by positivity : 0 < (ε/2)^2))
  let S := Submodule.span ℂ (range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range _)
  have hsmall (u : H) (hu : ‖u‖ = 1) (hp : u ∈ Sᗮ) : ‖A u‖ ≤ ε/2 := by
    have he : (∑ i : Option I, ‖A (i.elim u v)‖^2) ≤ sSup C :=
      le_csSup hc ⟨_,inferInstance,_,extend_frame hv hu hp,rfl⟩
    rw [Fintype.sum_option] at he
    simp only [Option.elim_none,Option.elim_some] at he
    nlinarith
  have hnorm (y : H) (hy : y ∈ Sᗮ) : ‖A y‖ ≤ ε/2 * ‖y‖ := by
    by_cases h : y = 0
    · simp [h]
    have hp := norm_pos_iff.mpr h
    let c := ((‖y‖ : ℂ)⁻¹)
    have hn : ‖c‖ = ‖y‖⁻¹ := by simp [c]
    have he := hsmall (c • y)
      (by rw [norm_smul,hn,inv_mul_cancel₀ hp.ne']) (Sᗮ.smul_mem c hy)
    rw [map_smul,norm_smul,hn,inv_mul_le_iff₀ hp] at he
    exact he.trans_eq (mul_comm _ _)
  refine ⟨A.comp S.starProjection,?_,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  · have hr : LinearMap.rank (A.comp S.starProjection).toLinearMap ≤ Module.rank ℂ S :=
      (LinearMap.rank_comp_le_right S.orthogonalProjectionOnto.toLinearMap
        (A.comp S.subtypeL).toLinearMap).trans (LinearMap.rank_le_range _)
    exact Module.rank_lt_aleph0_iff.mp (hr.trans_lt (Module.rank_lt_aleph0 ℂ S))
  · apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
    intro y
    change ‖A y - A (S.starProjection y)‖ ≤ _
    rw [← map_sub]
    refine (hnorm _ (S.sub_starProjection_mem_orthogonal y)).trans ?_
    rw [← S.starProjection_orthogonal_val]
    exact mul_le_mul_of_nonneg_left (Sᗮ.norm_starProjection_apply_le _) (half_pos hε).le

end

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem approximable {A : Op μ} {k : Ω × Ω → ℝ} (h : Represents k A)
    (hm : MemLp k 2 (μ.prod μ)) : Approximable A :=
  approximable_of_bessel A (M := HS.size μ k ^ 2)
    fun _ _ _ hv => (HS.integralKernel h hm).bessel hv _

end Ordered.MeridianApprox.FreeIntervals
end
