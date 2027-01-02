-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFieldLimit

/-! Every finite list of convergent tests has a common limit of its Gaussian readings on the grid coupling. -/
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

variable (F : Realization G)

def smearList (q : ℝ) (u : ∀ n, Fin l → (G n).I → ℝ) (n : ℕ)
    (z : Sample G) (i : Fin l) :=
  TruePair.smear (G n).mesh.G.w (u n i) (noise G n 0 q z)

theorem smear_meas (q : ℝ) (u : ∀ n, Fin l → (G n).I → ℝ) (n : ℕ) :
    Measurable (smearList G q u n) :=
  Measurable.of_eval fun i => (TruePair.measurable_smear _ _).comp (noise_meas G n 0 q)

theorem smear_limit (hq : 0 ≤ q) {P : ℝ → X × X → ℝ} (hp : HeatLimit G P)
    (u : ∀ n, Fin l → (G n).I → ℝ) (v : Fin l → Lp ℝ 2 ν)
    (hu : ∀ i, Tendsto (fun n => CellModes.lift (G n).cells (u n i)) atTop (𝓝 (v i))) :
    ∃ y : Sample G → Fin l → ℝ, Measurable y ∧
      TendstoInMeasure F.prob.toMeasure (smearList G q u) atTop y := by
  obtain ⟨f,hf⟩ := low_limit G F hp hq
  let y := fun z : Sample G => fun i : Fin l => ⟪v i,f z⟫
  have hy : Measurable y := Measurable.of_eval fun i =>
    (stronglyMeasurable_const.inner (𝕜 := ℝ) (Lp.stronglyMeasurable f)).measurable
  have hn : TendstoInMeasure F.prob.toMeasure (fun n => field G n 0 q) atTop f :=
    (tendstoInMeasure_of_tendsto_Lp hf).congr (fun n => random_ae G F n 0 q) EventuallyEq.rfl
  refine ⟨y,hy,(exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (smear_meas G q u n).aestronglyMeasurable)).mpr ?_⟩
  intro ns hns
  obtain ⟨t,ht,ht'⟩ := (hn.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨t,ht,?_⟩
  filter_upwards [ht'] with z hz
  refine tendsto_pi_nhds.mpr fun i => ?_
  have he := ((hu i).comp (hns.comp ht).tendsto_atTop).inner (𝕜 := ℝ) hz
  refine he.congr' (Eventually.of_forall fun n => ?_)
  exact CellModes.inner (G (ns (t n))).cells (G (ns (t n))).mesh.valid _ _

end Grid

end Ordered.ScaleEvolution
end
