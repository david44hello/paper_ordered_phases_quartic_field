-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model

/-! The test coordinate convention is contravariant. We index all formulae
by the target domain and take its inverse image for the source. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

namespace Ordered.Transport

variable (g : O) (h : E)

def linear : Space ≃L[ℝ] Space :=
  coord.symm.trans (g.toContinuousLinearEquiv.trans coord)

theorem move_apply (x : Space) :
    move g h x = coord (g (coord.symm x) + h) := rfl

theorem move_affine (x : Space) : move g h x = linear g x + coord h :=
  map_add coord _ _

theorem move_symm : (move g h).symm = move g.symm (-(g.symm h)) := by
  ext x : 1
  apply (move g h).injective
  rw [Homeomorph.apply_symm_apply, move_apply, move_apply]
  simp

theorem contDiff_move {n : WithTop ℕ∞} : ContDiff ℝ n (move g h) :=
  coord.contDiff.comp ((g.contDiff.comp coord.symm.contDiff).add contDiff_const)

theorem move_volume : MeasurePreserving (move g h) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp
    ((measurePreserving_add_right volume h).comp
      (g.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3))))

theorem compact_preimage {W : Set Space} (hw : IsCompact W) :
    IsCompact (move g h ⁻¹' W) := by
  rw [← Homeomorph.image_symm]
  exact hw.image (move g h).symm.continuous

theorem bounded_preimage {W : Set Space} (hw : Bornology.IsBounded W) :
    Bornology.IsBounded (move g h ⁻¹' W) :=
  (compact_preimage g h hw.isCompact_closure).isBounded.subset
    (preimage_mono subset_closure)

theorem regular_preimage {W : Set Space} (hw : Regular W) :
    Regular (move g h ⁻¹' W) := by
  refine ⟨hw.1.preimage (move g h).continuous, ?_⟩
  intro x hx
  rw [← (move g h).preimage_frontier] at hx
  obtain ⟨f, U, hu, hf, hz, hn, hneg⟩ := hw.2 _ hx
  refine ⟨f ∘ move g h, move g h ⁻¹' U, (move g h).continuous.continuousAt hu,
    hf.comp (contDiff_move g h).contDiffOn (mapsTo_preimage _ _), hz, ?_,
    fun y hy => hneg _ hy⟩
  have hd := (hf.contDiffAt hu).differentiableAt (by norm_num)
  have he : HasFDerivAt (move g h) (linear g).toContinuousLinearMap x := by
    simp_rw [show (move g h : Space → Space) = fun y => linear g y + coord h from
      funext (move_affine g h)]
    exact ((linear g).hasFDerivAt).add_const _
  rw [(hd.hasFDerivAt.comp x he).fderiv]
  intro ez
  apply hn
  ext y
  obtain ⟨z,rfl⟩ := (linear g).surjective y
  exact DFunLike.congr_fun ez z

/-- The source whose image is the specified target domain. -/
def source (D : Domain) : Domain :=
  ⟨move g h ⁻¹' D.val, regular_preimage g h D.property.1,
    bounded_preimage g h D.property.2⟩

theorem image_source (D : Domain) : move g h '' (source g h D).val = D.val :=
  image_preimage_eq D.val (move g h).surjective

theorem exterior_preimage (W : Set Space) :
    exterior (move g h ⁻¹' W) = move g h ⁻¹' exterior W := by
  rw [exterior, exterior, ← (move g h).preimage_closure, preimage_compl]

theorem tsupport_pull (f : Test) : tsupport (pull g h f) = move g h ⁻¹' tsupport f :=
  ((move g h).preimage_closure (Function.support f)).symm

theorem pull_mem {W : Set Space} {f : Test} (hf : f ∈ regionTests W) :
    pull g h f ∈ regionTests (move g h ⁻¹' W) := by
  change tsupport (pull g h f) ⊆ _
  rw [tsupport_pull]
  exact preimage_mono hf

/-- Relabel the observed coordinates of a restriction. -/
def reindex (W : Set Space) : Inside (move g h ⁻¹' W) → Inside W :=
  fun Y f => Y ⟨pull g h f.val, pull_mem g h f.property⟩

theorem measurable_reindex (W : Set Space) : Measurable (reindex g h W) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem observe_act (W : Set Space) :
    observe W ∘ act g h = reindex g h W ∘ observe (move g h ⁻¹' W) := rfl

theorem measurable_act_region (W : Set Space) :
    @Measurable Field Field (regionSigma (move g h ⁻¹' W)) (regionSigma W) (act g h) := by
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, measurable_reindex g h W hA, rfl⟩

theorem marginal_act (P : State) (W : Set Space) :
    marginal (P.map (act g h)) W =
      (marginal P (move g h ⁻¹' W)).map (reindex g h W) := by
  unfold marginal
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_observe _) (measurable_act g h),
    Measure.map_map (measurable_reindex g h W) (measurable_observe _), observe_act]

theorem act_inverse (X : Field) :
    act g h (act g.symm (-(g.symm h)) X) = X := by
  funext f
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (move g h (move g.symm (-(g.symm h)) x)) = f x
  rw [← move_symm, Homeomorph.apply_symm_apply]

theorem inverse_act (X : Field) :
    act g.symm (-(g.symm h)) (act g h X) = X := by
  funext f
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (move g.symm (-(g.symm h)) (move g h x)) = f x
  rw [← move_symm, Homeomorph.symm_apply_apply]

theorem map_inverse (P : State) :
    (P.map (act g.symm (-(g.symm h)))).map (act g h) = P := by
  apply Subtype.ext
  change ((P.toMeasure.map _).map _) = P.toMeasure
  rw [Measure.map_map (measurable_act g h) (measurable_act _ _),
    show act g h ∘ act g.symm (-(g.symm h)) = id from funext (act_inverse g h),
    Measure.map_id]

end Ordered.Transport
end
