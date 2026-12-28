-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopPathsEnergy
public import Ordered.Proofs.SlabTimes

/-! Section 23. The two exterior vectors of the retained paths. They are
the nonnegative functions of two slices obtained by integrating out the
far end slice of the exterior interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate TensorProduct
namespace Ordered.RingLoop.Paths
open Pressure SlabTransfer LineOperator UniformSpace SewnPath
open MeridianApprox MeridianApprox.FreeIntervals RingModes

section System
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K A : SewnPath.Op μ} {k : Ω × Ω → ℝ}

/-- The product of two slice vectors in the pair space. -/
def both (u v : H μ) : Pair (H μ) (H μ) := ((u ⊗ₜ[ℂ] v : H μ ⊗[ℂ] H μ) : Pair (H μ) (H μ))

omit [IsProbabilityMeasure μ] in
theorem both_inner (u v w z : H μ) : ⟪both u v,both w z⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,z⟫_ℂ := by
  rw [both,both,Completion.inner_coe,TensorProduct.inner_tmul]

omit [IsProbabilityMeasure μ] in
theorem real_add {u v : H μ} (hu : RealVector u) (hv : RealVector v) : RealVector (u+v) := by
  filter_upwards [hu,hv,Lp.coeFn_add u v] with x h₁ h₂ h₃
  rw [h₃,Pi.add_apply,map_add,h₁,h₂]


/-- Polarization of the quadratic form of a collar vector. -/
theorem system_pair (X : System K A) (hA : Represents k A) (hm : MemLp k 2 (μ.prod μ))
    {u v : H μ} (hu : RealVector u) (hv : RealVector v) :
    ⟪both u v,X.vector⟫_ℂ = ⟪A u,A v⟫_ℂ := by
  have hs := X.summable hA hm
  have hc : ⟪both v u,X.vector⟫_ℂ = ⟪both u v,X.vector⟫_ℂ := by
    have h₁ := (X.series hs).mapL (innerSL ℂ (both v u))
    have h₂ := (X.series hs).mapL (innerSL ℂ (both u v))
    refine h₁.unique (h₂.congr_fun fun i => ?_)
    simp only [innerSL_apply_apply,System.term,inner_smul_right]
    change _ * ⟪both v u,both (X.v i) (X.v i)⟫_ℂ = _ * ⟪both u v,both (X.v i) (X.v i)⟫_ℂ
    rw [both_inner,both_inner,mul_comm ⟪v,X.v i⟫_ℂ]
  have h₁ := X.test hs hu
  have h₂ := X.test hs hv
  have h₃ := X.test hs (real_add hu hv)
  have hq : System.square (u+v) = both u u + both u v + both v u + both v v := by
    unfold System.square both
    rw [TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.tmul_add,Completion.coe_add,
      Completion.coe_add,Completion.coe_add]
    abel
  rw [hq,inner_add_left,inner_add_left,inner_add_left,hc] at h₃
  change ⟪both u u,X.vector⟫_ℂ = _ at h₁
  change ⟪both v v,X.vector⟫_ℂ = _ at h₂
  rw [h₁,h₂] at h₃
  have hr := real_inner (real_image hA hu) (real_image hA hv)
  have hw (w : H μ) : ((‖A w‖^2 : ℝ) : ℂ) = ⟪A w,A w⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hw,hw,hw,map_add,inner_add_left,inner_add_right,inner_add_right,
    ← inner_conj_symm (A v) (A u),hr] at h₃
  linear_combination h₃ / 2

end System

section Vectors
variable {n : ℕ} {R b : ℝ} {P : Model n R b} [NeZero (Module.finrank ℂ (Ring n))]
  {T : OU.Transform (pencil P) (ringBasis n)} {V : ℝ → Energy T.S}
  (D : Profile Ordered.RingModes.Noise.law (T.F.density V)) (tr : Traces) (r : ℝ)

theorem normal_adjoint {s e : ℝ} (h : s < e) :
    Represents (normal D tr r s e ∘ Prod.swap) ((tr.weight r s e : ℂ) • T.F.U D s e).adjoint :=
  (normal_represents D tr r h).adjoint

/-- The left vector: propagate the first collar to the first entrance. -/
theorem left_function {l s : ℝ} (hl : 0 < l) (hs : l < s)
    (X : System (T.F.U D 0 l) (T.F.U D 0 l)) :
    let W := (tr.weight r l s : ℂ) • T.F.U D l s
    let w := (Pressure.tensor W W).adjoint (scalar tr r 0 l • X.vector)
    Positive ((twist (μ := OU.μ)).symm w) ∧
      amp ((twist (μ := OU.μ)).symm w) =ᵐ[OU.μ.prod OU.μ] fold OU.μ (normal D tr r 0 s) := by
  intro W w
  have hW : Represents (normal D tr r l s) W := normal_represents D tr r hs
  have h := collar_function (normal_represents D tr r (hl.trans hs)) zero_le_one (w := w) ?_
  · refine ⟨h.1,h.2.trans (ae_of_all _ fun p => ?_)⟩
    simp only [ENNReal.ofReal_one,one_mul]
  intro u v hu hv
  have hsys := system_pair X (T.F.represents D hl) (T.F.kernel_mem D hl)
    (real_image hW hu) (real_image hW hv)
  rw [ContinuousLinearMap.adjoint_inner_right,tensor_tmul,inner_smul_right]
  change scalar tr r 0 l * ⟪both (W u) (W v),X.vector⟫_ℂ = _
  rw [hsys]
  have he (u : H OU.μ) : ((tr.weight r 0 s : ℂ) • T.F.U D 0 s) u =
      (tr.weight r 0 l : ℂ) • T.F.U D 0 l (W u) := by
    rw [← T.F.split_pos D hl hs,← tr.weight_mul r 0 l s]
    simp only [W,clm_smul_apply,map_smul,smul_smul,Complex.ofReal_mul]
    rfl
  rw [he,he,inner_smul_left,inner_smul_right,Complex.conj_ofReal,scalar]
  push_cast
  ring

/-- The right vector: propagate the second collar back to the last exit. -/
theorem right_function {e l d : ℝ} (he : e < l) (hd : l < d)
    (X : System (T.F.U D l d) (T.F.U D l d).adjoint) :
    let W := (tr.weight r e l : ℂ) • T.F.U D e l
    let w := Pressure.tensor W W (scalar tr r l d • X.vector)
    Positive ((twist (μ := OU.μ)).symm w) ∧
      amp ((twist (μ := OU.μ)).symm w) =ᵐ[OU.μ.prod OU.μ]
        fold OU.μ (normal D tr r e d ∘ Prod.swap) := by
  intro W w
  have hW := normal_adjoint D tr r he
  have h := collar_function (normal_adjoint D tr r (he.trans hd)) zero_le_one (w := w) ?_
  · refine ⟨h.1,h.2.trans (ae_of_all _ fun p => ?_)⟩
    simp only [ENNReal.ofReal_one,one_mul]
  intro u v hu hv
  have hsys := system_pair X (T.F.represents D hd).adjoint (HS.swap_mem (T.F.kernel_mem D hd))
    (real_image hW hu) (real_image hW hv)
  rw [tensor_adjoint,inner_smul_right]
  change scalar tr r l d * ⟪both (W.adjoint u) (W.adjoint v),X.vector⟫_ℂ = _
  rw [hsys]
  have hu' (u : H OU.μ) : ((tr.weight r e d : ℂ) • T.F.U D e d).adjoint u =
      (tr.weight r l d : ℂ) • (T.F.U D l d).adjoint (W.adjoint u) := by
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left,inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
      Complex.conj_ofReal,← T.F.split_pos D he hd,← tr.weight_mul r e l d]
    simp only [W,clm_smul_apply,inner_smul_right,Complex.ofReal_mul]
    change _ * _ * ⟪u,T.F.U D e l (T.F.U D l d z)⟫_ℂ = _
    ring
  rw [hu',hu',inner_smul_left,inner_smul_right,Complex.conj_ofReal,scalar]
  push_cast
  ring

end Vectors

section Collars
variable {Ω Λ F ι : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {Q : MeridianDensity.Rings F} {S : MeridianApprox.Slice Q μ ι} {Φ : Flow S ν}
  {V : ℝ → Energy S} (G : Φ.Regular V) {R : ℝ} {D : Traces} {I : Type} [Countable I]

theorem collars_systems (hR : 0 < R) (b : HilbertBasis I ℂ (H μ))
    (X : System (Φ.U G.profile 0 (leftCut R)) (Φ.U G.profile 0 (leftCut R)))
    (Y : System (Φ.U G.profile (rightCut R) (halfTime R))
      (Φ.U G.profile (rightCut R) (halfTime R)).adjoint)
    (h : (∫ p, Φ.kernel G.profile (halfTime_pos hR) p ^ 2 ∂μ.prod μ) = D.loop) :
    (G.collars hR b X Y h).left = X.vector ∧ (G.collars hR b X Y h).right = Y.vector := by
  unfold Flow.Regular.collars
  generalize collar_lengths hR = q
  obtain ⟨_,_,_⟩ := q
  exact ⟨rfl,rfl⟩

theorem sewn_systems (svd : RealSVD μ) {hR : 0 < R} (h : G.Scalars D hR)
    (b : HilbertBasis I ℂ (H μ)) :
    ∃ (X : System (Φ.U G.profile 0 (leftCut R)) (Φ.U G.profile 0 (leftCut R)))
      (Y : System (Φ.U G.profile (rightCut R) (halfTime R))
        (Φ.U G.profile (rightCut R) (halfTime R)).adjoint),
      (G.sewn svd h b).left = X.vector ∧ (G.sewn svd h b).right = Y.vector := by
  unfold Flow.Regular.sewn
  generalize collar_lengths hR = q
  obtain ⟨_,_,_⟩ := q
  exact ⟨_,_,collars_systems G hR b _ _ h.rising⟩

end Collars

end Ordered.RingLoop.Paths
end
