-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Ordered.Proofs.MeanLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical

variable {P : State}

/-- Integration commutes with a linear map controlled by a second norm on
a subspace, provided the integral in that second norm is represented there.
This avoids a Banach-valued Hahn–Banach extension. -/
theorem integral_of_graph {V E F Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Y] {μ : Measure Y}
    (D : Submodule ℝ V) (B : V →ₗ[ℝ] E) (S : V →ₗ[ℝ] F)
    {C : ℝ} (hC : ∀ v ∈ D, ‖S v‖ ≤ C * ‖B v‖)
    (g : Y → V) (hg : ∀ y, g y ∈ D)
    (hB : Integrable (fun y => B (g y)) μ)
    (hS : Integrable (fun y => S (g y)) μ)
    (f : V) (hf : f ∈ D) (h : (∫ y, B (g y) ∂μ) = B f) :
    (∫ y, S (g y) ∂μ) = S f := by
  let A := D.map (B.prod S)
  let M := A.topologicalClosure
  have hm : IsClosed (M : Set (E × F)) := A.isClosed_topologicalClosure
  have bound : (M : Set (E × F)) ⊆ {p | ‖p.2‖ ≤ C * ‖p.1‖} := by
    apply closure_minimal _ (isClosed_le continuous_snd.norm
      (continuous_const.mul continuous_fst.norm))
    rintro _ ⟨v,hv,rfl⟩
    exact hC v hv
  have hin (v : V) (hv : v ∈ D) : (B v, S v) ∈ M :=
    A.le_topologicalClosure (show (B v, S v) ∈ A from ⟨v,hv,rfl⟩)
  have hmem : (∫ y, (B (g y), S (g y)) ∂μ) ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change M.mkQL _ = 0
    rw [← M.mkQL.integral_comp_comm (hB.prodMk hS)]
    have hz (y : Y) : M.mkQL (B (g y), S (g y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (hin _ (hg y))
    simp_rw [hz, integral_zero]
  rw [integral_pair hB hS, h] at hmem
  have e := bound (M.sub_mem hmem (hin f hf))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  simpa only [mem_ofPred_eq, Prod.snd_sub, Prod.fst_sub, sub_self, norm_zero, mul_zero] using e

/-- The product of a test with a translated test. Translation conventions
are those of QuarticField. -/
def patch (f g : Test) (z : Space) : Test :=
  ⟨fun x => f x * g (x - z), f.contDiff.mul (g.contDiff.comp (contDiff_id.sub contDiff_const)),
    f.hasCompactSupport.mul_right (f' := fun x => g (x-z)), fun _ _ => trivial⟩

@[simp] theorem patch_apply (f g : Test) (z x : Space) :
    patch f g z x = f x * g (x - z) := rfl

def supported (K : Set Space) : Submodule ℝ Test where
  carrier := {f | Function.support f ⊆ K}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    by_contra hk
    have hf' : f x = 0 := by by_contra h; exact hk (hf h)
    have hg' : g x = 0 := by by_contra h; exact hk (hg h)
    exact hx (by simp [hf',hg'])
  smul_mem' := by
    intro c f hf x hx
    by_contra hk
    have hf' : f x = 0 := by by_contra h; exact hk (hf h)
    exact hx (by simp [hf'])

def restrictTest (K : Set Space) : Test →ₗ[ℝ] C(K,ℝ) where
  toFun f := ⟨fun x => f x, f.contDiff.continuous.comp continuous_subtypeVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smear_bound (hP : FieldLaw P) (h : CompactMoments P) (K : Set Space)
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ supported K, ∀ a : ℝ, 0 ≤ a →
      (∀ x, |f x| ≤ a) → ‖smear hP h f‖ ≤ C * a := by
  obtain ⟨C,hC,hb⟩ := h _ hK
  refine ⟨C,hC,fun f hf a ha hf' => ?_⟩
  exact (hb f hf a ha hf').choose_spec

theorem smear_bound_restrict (hP : FieldLaw P) (h : CompactMoments P)
    (K : Set Space) [CompactSpace K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ supported K,
      ‖smear hP h f‖ ≤ C * ‖restrictTest K f‖ := by
  obtain ⟨C,hC,hb⟩ := smear_bound hP h K (isCompact_iff_compactSpace.mpr ‹_›)
  refine ⟨C,hC,fun f hf => hb f hf _ (norm_nonneg _) fun x => ?_⟩
  by_cases hx : f x = 0
  · simp [hx]
  rw [← Real.norm_eq_abs]
  exact (restrictTest K f).norm_coe_le_norm ⟨x,hf hx⟩

theorem patch_supported (f g : Test) (z : Space) :
    patch f g z ∈ supported (tsupport f) := by
  intro x hx
  exact subset_tsupport f (show f x ≠ 0 from fun e => hx (by simp [e]))

theorem patch_compact (f g : Test) {E : Type*} [TopologicalSpace E] [Zero E]
    (S : Test → E) (hS : S 0 = 0) :
    HasCompactSupport (fun z => S (patch f g z)) := by
  have hK := (f.hasCompactSupport.prod g.hasCompactSupport).image
    (continuous_fst.sub continuous_snd)
  apply HasCompactSupport.intro hK
  intro z hz
  suffices patch f g z = 0 by rw [this,hS]
  apply TestFunction.ext
  intro x
  by_cases hf : f x = 0
  · simp [hf]
  have hg : g (x-z) = 0 := by
    by_contra hg
    exact hz ⟨(x,x-z),⟨subset_tsupport f hf,subset_tsupport g hg⟩,by simp⟩
  simp [hg]

theorem continuous_patch_restrict (f g : Test) (K : Set Space) :
    Continuous (fun z => restrictTest K (patch f g z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Space × K => f p.2 * g (p.2.val - p.1))
  exact (f.contDiff.continuous.comp continuous_snd.subtypeVal).mul
    (g.contDiff.continuous.comp (continuous_snd.subtypeVal.sub continuous_fst))

theorem continuous_patch (hP : FieldLaw P) (h : CompactMoments P) (f g : Test) :
    Continuous (fun z => smear hP h (patch f g z)) := by
  let K := tsupport f
  have : CompactSpace K := isCompact_iff_compactSpace.mp f.hasCompactSupport
  obtain ⟨C,_,hb⟩ := smear_bound_restrict hP h K
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_patch_restrict f g K).tendsto z)
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using ht.const_mul C)
  intro y
  rw [← map_sub, ← map_sub]
  exact hb _ ((supported K).sub_mem (patch_supported f g y) (patch_supported f g z))

theorem integrable_patch (hP : FieldLaw P) (h : CompactMoments P) (f g : Test) :
    Integrable (fun z => smear hP h (patch f g z)) volume :=
  (continuous_patch hP h f g).integrable_of_hasCompactSupport
    (patch_compact f g _ (map_zero _))

/-- Continuous partition of unity. We integrate first on the space of
continuous functions on the compact support, where evaluation is continuous,
then use the graph estimate to transfer the identity to the actual L² smears. -/
theorem partition (hP : FieldLaw P) (h : CompactMoments P) (f g : Test) :
    (∫ z, smear hP h (patch f g z)) = (∫ x, g x) • smear hP h f := by
  let K := tsupport f
  have : CompactSpace K := isCompact_iff_compactSpace.mp f.hasCompactSupport
  obtain ⟨C,_,hb⟩ := smear_bound_restrict hP h K
  have hi := (continuous_patch_restrict f g K).integrable_of_hasCompactSupport
    (μ := volume) (patch_compact f g _ (map_zero _))
  rw [← map_smul]
  refine integral_of_graph (supported K) (restrictTest K) _ hb (patch f g)
    (patch_supported _ _) hi (integrable_patch hP h f g) _
    ((supported K).smul_mem _ (subset_tsupport f)) ?_
  ext x
  rw [ContinuousMap.integral_apply hi]
  change (∫ z, f x * g (x.val - z)) = (∫ y, g y) * f x
  rw [integral_const_mul, integral_sub_left_eq_self, mul_comm]

/-- Translation invariance by itself identifies the first moment on all
tests. Interchanging the two tests only shifts each piece of the partition. -/
theorem hasMean (hP : FieldLaw P) (h : CompactMoments P) (hi : Invariant P)
    (g : Test) (hg : (∫ x, g x) = 1) :
    HasMean P (∫ X, X g ∂P.toMeasure) := by
  let e : H P := Lp.const 2 P.toMeasure (1 : ℝ)
  have he (f : Test) : ⟪e,smear hP h f⟫_ℝ = ∫ X, X f ∂P.toMeasure := by
    simpa only [one_mul] using inner_smear hP h f (Lp.coeFn_const 2 P.toMeasure (1 : ℝ))
  intro f
  refine ⟨(memLp h f).integrable one_le_two, ?_⟩
  have swap (z : Space) : ⟪e,smear hP h (patch f g z)⟫_ℝ =
      ⟪e,smear hP h (patch g f (-z))⟫_ℝ := by
    have eq : translateTest z (patch g f (-z)) = patch f g z := by
      apply TestFunction.ext
      intro x
      change g (x-z) * f (x-z - -z) = f x * g (x-z)
      rw [sub_neg_eq_add, sub_add_cancel, mul_comm]
    rw [← eq, ← smear_shift hP h hi]
    have hfix : shift hi z e = e := shift_const hi z _
    nth_rw 1 [← hfix]
    rw [LinearIsometry.inner_map_map]
  have identity : (∫ z, ⟪e,smear hP h (patch f g z)⟫_ℝ) =
      ∫ z, ⟪e,smear hP h (patch g f z)⟫_ℝ := by
    simp_rw [swap]
    exact integral_neg_eq_self (fun z => ⟪e,smear hP h (patch g f z)⟫_ℝ) _
  rw [integral_inner (integrable_patch hP h f g), integral_inner (integrable_patch hP h g f),
    partition, partition, hg, one_smul, real_inner_smul_right, he, he, mul_comm] at identity
  exact identity

end Ordered.Mean
end
