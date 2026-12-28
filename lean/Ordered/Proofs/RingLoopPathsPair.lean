-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsSew

/-! Section 23. The completed pair of one slice space is the space of
square-integrable functions of two slices. Every element is determined by
its integrals over rectangles. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate TensorProduct
namespace Ordered.RingLoop.Paths
open Pressure SlabTransfer LineOperator UniformSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rect_unique {a b : Ω × Ω → ℂ} (ha : Integrable a (μ.prod μ))
    (hb : Integrable b (μ.prod μ))
    (h : ∀ s t, MeasurableSet s → MeasurableSet t →
      (∫ p in s ×ˢ t, a p ∂μ.prod μ) = ∫ p in s ×ˢ t, b p ∂μ.prod μ) :
    a =ᵐ[μ.prod μ] b := by
  have hu : (∫ p, a p ∂μ.prod μ) = ∫ p, b p ∂μ.prod μ := by
    simpa only [univ_prod_univ,setIntegral_univ] using h univ univ .univ .univ
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ha hb fun s hs _ => ?_
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    exact h s t hs ht
  | compl s hs ih =>
    have ih := ih (measure_lt_top _ _)
    have h₁ := integral_add_compl hs ha
    have h₂ := integral_add_compl hs hb
    rw [ih] at h₁
    exact add_left_cancel (h₁.trans (hu.trans h₂.symm))
  | iUnion f hd hm ih =>
    rw [integral_iUnion hm hd ha.integrableOn,integral_iUnion hm hd hb.integrableOn]
    exact tsum_congr fun i => ih i (measure_lt_top _ _)

omit [IsProbabilityMeasure μ] in
theorem simple_mem [SFinite μ] (u v : H μ) :
    MemLp (fun p : Ω × Ω => u p.1 * v p.2) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : Ω × Ω => u p.1 * v p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd
  have hi (x : H μ) := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [norm_mul,mul_pow] using (hi u).mul_prod (hi v)

/-- The function u(x)v(y) of two slices. -/
def simple (u v : H μ) : H (μ.prod μ) := (simple_mem u v).toLp _

theorem simple_ae (u v : H μ) :
    ⇑(simple u v) =ᵐ[μ.prod μ] fun p => u p.1 * v p.2 := MemLp.coeFn_toLp _

theorem simple_inner (u v w z : H μ) :
    ⟪simple u v,simple w z⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,z⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [simple_ae u v,simple_ae w z] with p h₁ h₂
  simp only [h₁,h₂,RCLike.inner_apply',map_mul]
  ring

theorem simple_ind {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    simple (ind μ hs) (ind μ ht) = ind (μ.prod μ) (hs.prod ht) := by
  have h₁ : ⇑(ind μ hs) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have h₂ : ⇑(ind μ ht) =ᵐ[μ] t.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have h₃ : ⇑(ind (μ.prod μ) (hs.prod ht)) =ᵐ[μ.prod μ]
      (s ×ˢ t).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [simple_ae (ind μ hs) (ind μ ht),h₃,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp h₁,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h₂] with p hp hq hx hy
  simp only [Function.comp_apply] at hx hy
  rw [hp,hq,hx,hy]
  by_cases a : p.1 ∈ s <;> by_cases b : p.2 ∈ t <;> simp [a,b,mem_prod]

/-- Inner products with simple functions determine a vector. -/
theorem eq_of_simple {x y : H (μ.prod μ)}
    (h : ∀ a b : H μ, ⟪simple a b,x⟫_ℂ = ⟪simple a b,y⟫_ℂ) : x = y := by
  apply Lp.ext
  apply rect_unique ((Lp.memLp x).integrable (by norm_num)) ((Lp.memLp y).integrable (by norm_num))
  intro s t hs ht
  rw [← ind_inner (hs.prod ht),← ind_inner (hs.prod ht),← simple_ind hs ht]
  exact h _ _

def bilinear : H μ →ₗ[ℂ] H μ →ₗ[ℂ] H (μ.prod μ) :=
  LinearMap.mk₂ ℂ simple
    (fun u w v => eq_of_simple fun a b => by
      simp only [inner_add_right,simple_inner,add_mul])
    (fun c u v => eq_of_simple fun a b => by
      simp only [inner_smul_right,simple_inner,mul_assoc])
    (fun u v w => eq_of_simple fun a b => by
      simp only [inner_add_right,simple_inner,mul_add])
    (fun c u v => eq_of_simple fun a b => by
      simp only [inner_smul_right,simple_inner,mul_left_comm])

theorem lift_inner (x y : H μ ⊗[ℂ] H μ) :
    ⟪TensorProduct.lift (bilinear (μ := μ)) x,TensorProduct.lift (bilinear (μ := μ)) y⟫_ℂ =
      ⟪x,y⟫_ℂ := by
  induction x with
  | add x z hx hz => rw [map_add,inner_add_left,inner_add_left,hx,hz]
  | tmul a b =>
    induction y with
    | add x z hx hz => rw [map_add,inner_add_right,inner_add_right,hx,hz]
    | tmul c d =>
      rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul,TensorProduct.inner_tmul]
      exact simple_inner a b c d

def algebraic : H μ ⊗[ℂ] H μ →ₗᵢ[ℂ] H (μ.prod μ) :=
  (TensorProduct.lift (bilinear (μ := μ))).isometryOfInner lift_inner

def extended : Pair (H μ) (H μ) →L[ℂ] H (μ.prod μ) :=
  (algebraic (μ := μ)).toContinuousLinearMap.extend
    (Completion.toComplL : (H μ ⊗[ℂ] H μ) →L[ℂ] Pair (H μ) (H μ))

theorem extended_coe (x : H μ ⊗[ℂ] H μ) :
    extended (μ := μ) (x : Pair (H μ) (H μ)) = algebraic x :=
  ContinuousLinearMap.extend_eq (algebraic (μ := μ)).toContinuousLinearMap
    (e := (Completion.toComplL : (H μ ⊗[ℂ] H μ) →L[ℂ] Pair (H μ) (H μ)))
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) x

theorem extended_norm (x : Pair (H μ) (H μ)) : ‖extended (μ := μ) x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => rw [extended_coe,Completion.norm_coe,LinearIsometry.norm_map]

def canonical : Pair (H μ) (H μ) →ₗᵢ[ℂ] H (μ.prod μ) :=
  ⟨(extended (μ := μ)).toLinearMap,extended_norm⟩

theorem canonical_tmul (u v : H μ) :
    canonical (μ := μ) (((u ⊗ₜ[ℂ] v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)) = simple u v :=
  (extended_coe _).trans (TensorProduct.lift.tmul _ _)

theorem canonical_surjective : Function.Surjective (canonical (μ := μ)) := by
  let K := LinearMap.range (canonical (μ := μ)).toLinearMap
  have hc : IsClosed (K : Set (H (μ.prod μ))) :=
    (canonical (μ := μ)).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hc.completeSpace_coe
  have hK : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff,Submodule.eq_bot_iff]
    intro x hx
    apply eq_of_simple
    intro a b
    rw [inner_zero_right]
    exact (Submodule.mem_orthogonal K x).mp hx _ ⟨_,canonical_tmul a b⟩
  intro x
  have hx : x ∈ K := hK ▸ Submodule.mem_top
  exact hx

/-- The unitary from functions of two slices to the pair space. -/
def twist : H (μ.prod μ) ≃ₗᵢ[ℂ] Pair (H μ) (H μ) :=
  (LinearIsometryEquiv.ofSurjective canonical canonical_surjective).symm

theorem twist_symm (x : Pair (H μ) (H μ)) : (twist (μ := μ)).symm x = canonical x := rfl

theorem twist_simple (u v : H μ) :
    twist (simple u v) = (((u ⊗ₜ[ℂ] v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)) := by
  apply (twist (μ := μ)).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply,twist_symm,canonical_tmul]

/-- Two bounded maps that agree on simple functions are equal. -/
theorem ext_simple {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A B : H (μ.prod μ) →L[ℂ] G} (h : ∀ u v : H μ, A (simple u v) = B (simple u v)) : A = B := by
  have hp : ∀ x : Pair (H μ) (H μ), A ((twist (μ := μ)).symm x) = B ((twist (μ := μ)).symm x) := by
    intro x
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (A.continuous.comp (twist (μ := μ)).symm.continuous)
        (B.continuous.comp (twist (μ := μ)).symm.continuous)
    | ih x =>
      induction x with
      | add x y hx hy => rw [Completion.coe_add,map_add,map_add,map_add,hx,hy]
      | tmul u v => rw [twist_symm,canonical_tmul]; exact h u v
  apply ContinuousLinearMap.ext
  intro x
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hp (twist x)

end Ordered.RingLoop.Paths
end
