-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRandomConvolution

/-! Reassociate the two spatial variables and integrate out the second vertex to obtain random resolvent convergence. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b)

open Along
variable [IsProbabilityMeasure γ]
    {P : ℝ → X × X → ℝ}
    {Y X' : ∀ n, Ω → (G n).I → ℝ}

omit [IsProbabilityMeasure γ] in
theorem reassociate {f : ℕ → Ω × X × X → ℝ} (hf : Mean (γ.prod (ν.prod ν)) f) :
    Mean ((γ.prod ν).prod ν) (fun n z => f n (z.1.1,z.1.2,z.2)) := by
  obtain ⟨v,hv,h⟩ := hf
  have hj := measurePreserving_prodAssoc γ ν ν
  refine ⟨v ∘ MeasurableEquiv.prodAssoc,hv.comp hj.measurable,
    fun n => (h.meas n).comp hj.measurable,fun n => (h.mem n).comp_measurePreserving hj,
    h.limit.comp_measurePreserving hj,?_⟩
  exact h.norm.congr' (Eventually.of_forall fun n =>
    (eLpNorm_comp_measurePreserving ((h.mem n).sub h.limit).aestronglyMeasurable hj).symm)

theorem action_limit (hp : HeatLimit G P) (hs : 1 ≤ s) (hr : Random γ ν (extension G Y)) :
    Random γ ν (extension G (fun n z => action G s n (Y n z))) := by
  have hk := (kernels G hp hs).1
  have hd : Along.Bounded ν (density G) :=
    ⟨_,measurable_const,hp.density_conv,_,hp.density_le⟩
  have hK := hk.weight (hd.pull Prod.snd measurable_snd Measure.quasiMeasurePreserving_snd)
  have hm := (reassociate (hr.right.product hK)).rows
  have he : Mean (γ.prod ν) (extension G (fun n z => action G s n (Y n z))) := by
    refine hm.congr fun n p => ?_
    let i := (G n).cells.site p.2
    let f := fun j => (G n).system.kernel s i j * Y n p.1 j
    refine Eq.trans ?_ (((G n).cells.sum_eq f).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [rawKernel,density,extension,f,i,mul_assoc]
    · exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  obtain ⟨v,hv,h⟩ := he
  exact ⟨⟨v,hv,h.conv one_ne_zero⟩, action_moments G hs hr⟩

end Grid

end Ordered.ScaleEvolution
end
