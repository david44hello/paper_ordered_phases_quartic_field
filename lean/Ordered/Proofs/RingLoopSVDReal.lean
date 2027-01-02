-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsAssembly
public import Ordered.Proofs.FreeIntervalsCompact
public import Ordered.Proofs.SlabTransfer
public import Ordered.Proofs.RingLoopSVDGreedy

/-! Real vectors in the complex slice space. Orthonormal vectors found in
the real space stay orthonormal and give the complex quadratic identity. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.SVD
open MeridianApprox.FreeIntervals SlabTransfer LineOperator Pressure
open MeridianApprox (Op)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem include_real (v : V μ) : RealVector (includeReal μ v) := by
  filter_upwards [includeReal_ae v] with x hx
  rw [hx,Complex.conj_ofReal]

theorem include_inner (u v : V μ) :
    ⟪includeReal μ u,includeReal μ v⟫_ℂ = (⟪u,v⟫_ℝ : ℂ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [includeReal_ae u,includeReal_ae v] with x hu hv
  rw [hu,hv,RCLike.inner_apply',RCLike.inner_apply',Complex.conj_ofReal]
  simp

theorem include_norm (v : V μ) : ‖includeReal μ v‖ = ‖v‖ := by
  have h := include_inner v v
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (Complex.ofReal_injective (by push_cast at h ⊢; exact h))

theorem include_orthonormal {ι : Type} {v : ι → V μ} (hv : Orthonormal ℝ v) :
    Orthonormal ℂ fun i => includeReal μ (v i) := by
  refine ⟨fun i => (include_norm _).trans (hv.1 i),fun i j hij => ?_⟩
  change ⟪includeReal μ (v i),includeReal μ (v j)⟫_ℂ = 0
  rw [include_inner,hv.2 hij,Complex.ofReal_zero]

def takeImag (μ : Measure Ω) : H μ →L[ℝ] V μ := Complex.imCLM.compLpL 2 μ

theorem parts (u : H μ) :
    includeReal μ (takeReal μ u) + Complex.I • includeReal μ (takeImag μ u) = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (includeReal μ (takeReal μ u))
    (Complex.I • includeReal μ (takeImag μ u)),
    Lp.coeFn_smul Complex.I (includeReal μ (takeImag μ u)),
    includeReal_ae (takeReal μ u),includeReal_ae (takeImag μ u),takeReal_ae u,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := μ) u] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,h₄,h₅]
  change _ + Complex.I • ((takeImag μ u x : ℝ) : ℂ) = _
  rw [show takeImag μ u x = (u x).im from h₆,smul_eq_mul,mul_comm]
  exact Complex.re_add_im _

theorem parts_norm (a b : V μ) :
    ‖includeReal μ a + Complex.I • includeReal μ b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,include_inner,norm_smul,Complex.norm_I,one_mul,
    include_norm,include_norm]
  simp

theorem parts_inner (v a b : V μ) :
    ‖⟪includeReal μ v,includeReal μ a + Complex.I • includeReal μ b⟫_ℂ‖ ^ 2 =
      ⟪v,a⟫_ℝ ^ 2 + ⟪v,b⟫_ℝ ^ 2 := by
  rw [inner_add_right,inner_smul_right,include_inner,include_inner,mul_comm Complex.I,
    Complex.sq_norm,Complex.normSq_add_mul_I]

theorem real_infinite (h : ¬ FiniteDimensional ℂ (H μ)) : ¬ FiniteDimensional ℝ (V μ) := by
  intro hV
  let J : H μ →ₗ[ℝ] H μ := (LinearMap.lsmul ℂ (H μ) Complex.I).restrictScalars ℝ
  let L : V μ × V μ →ₗ[ℝ] H μ :=
    (includeReal μ).toLinearMap.coprod (J ∘ₗ (includeReal μ).toLinearMap)
  have hL : Function.Surjective L := fun u => ⟨(takeReal μ u,takeImag μ u),parts u⟩
  have : Module.Finite ℝ (H μ) := Module.Finite.of_surjective L hL
  exact h (Module.Finite.of_restrictScalars_finite ℝ ℂ (H μ))

theorem compact {A : H μ →L[ℂ] H μ} (h : Approximable A) : IsCompactOperator A := by
  have hc : IsClosed {F : H μ →L[ℂ] H μ | IsCompactOperator F} :=
    isClosed_setOfPred_isCompactOperator
  refine hc.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨F,hF,hn⟩ := h ε hε
  refine ⟨F,?_,by rwa [dist_eq_norm]⟩
  let S := F.toLinearMap.range
  have : FiniteDimensional ℂ S := hF
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  let G : H μ →L[ℂ] S := F.codRestrict S fun x => ⟨x,rfl⟩
  exact (isCompactOperator_of_locallyCompactSpace_dom G).clm_comp S.subtypeL

theorem real_compact {A : H μ →L[ℂ] H μ} (h : Approximable A) :
    IsCompactOperator (realOp A) :=
  ((compact h).comp_clm (includeReal μ)).clm_comp (takeReal μ)

variable [IsProbabilityMeasure μ]

/-- An ordered real orthonormal sequence with the quadratic expansion of A. -/
theorem expansion (hinf : ¬ FiniteDimensional ℂ (H μ)) {A : Op μ} {k : Ω × Ω → ℝ}
    (h : Represents k A) (hm : MemLp k 2 (μ.prod μ)) :
    ∃ v : ℕ → H μ, Orthonormal ℂ v ∧ (∀ i, RealVector (v i)) ∧
      (Antitone fun i => ‖A (v i)‖) ∧
      ∀ u, HasSum (fun i => ‖A (v i)‖ ^ 2 * ‖⟪v i,u⟫_ℂ‖ ^ 2) (‖A u‖ ^ 2) := by
  obtain ⟨D⟩ := greedy (real_infinite hinf) (real_compact (approximable h hm))
  have hv := include_orthonormal D.orth
  have hn (v : V μ) : ‖A (includeReal μ v)‖ = ‖realOp A v‖ := by
    rw [← h.rows.includeReal_realOp,include_norm]
  have hs : Summable fun i => ‖realOp A (D.v i)‖ ^ 2 := by
    refine summable_of_sum_le (c := HS.size μ k ^ 2) (fun i => sq_nonneg _) fun s => ?_
    simpa only [hn] using (HS.integralKernel h hm).bessel hv s
  have ht : Tendsto (fun i => ‖realOp A (D.v i)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.sqrt_sq] using
      (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
  refine ⟨_,hv,fun i => include_real _,by simpa only [hn] using D.antitone,fun u => ?_⟩
  rw [← parts u]
  have hA : A (includeReal μ (takeReal μ u) + Complex.I • includeReal μ (takeImag μ u)) =
      includeReal μ (realOp A (takeReal μ u)) +
        Complex.I • includeReal μ (realOp A (takeImag μ u)) := by
    rw [map_add,map_smul,h.rows.includeReal_realOp,h.rows.includeReal_realOp]
  rw [hA,parts_norm]
  simp only [hn,parts_inner,mul_add]
  exact (D.expansion ht _).add (D.expansion ht _)

end Ordered.RingLoop.SVD
end
