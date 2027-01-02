-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSampleSequence

/-! Lift strong convergence of the test functions to the second spatial coordinate of the heat kernel. -/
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

theorem strong_read {u : ∀ n, (G n).I → ℝ} {v : Lp ℝ 2 ν}
    (hu : Tendsto (fun n => CellModes.lift (G n).cells (u n)) atTop (𝓝 v)) :
    Strong ν 2 (fun n => CellModes.read (G n).cells (u n)) v := by
  have h n := CellModes.mem (G n).cells (u n)
  refine ⟨fun n => (G n).cells.step (fun i => √((G n).cells.density i)*u n i),h,Lp.memLp v,?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h _ (Lp.memLp v)).mp
  simpa only [Lp.toLp_coeFn] using! hu

theorem strong_snd {f : ℕ → X → ℝ} {g : X → ℝ} (h : Strong ν 2 f g) :
    Strong (ν.prod ν) 2 (fun n p => f n p.2) (fun p => g p.2) := by
  refine ⟨fun n => (h.meas n).comp measurable_snd,fun n => (h.mem n).comp_snd ν,
    h.limit.comp_snd ν,?_⟩
  let c := ν univ ^ ((1/(2:ℝ≥0∞)).toReal)
  have hc : c ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    (measure_ne_top ν univ)).ne
  have ht := ENNReal.Tendsto.const_mul (a := c) h.norm (.inr hc)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hp : MeasurePreserving Prod.snd (ν.prod ν) (ν univ • ν) :=
    ⟨measurable_snd,by simp⟩
  have he := eLpNorm_comp_measurePreserving
    (((h.mem n).sub h.limit).aestronglyMeasurable.smul_measure (ν univ)) hp (p := 2)
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)] at he
  exact he.symm

end Grid

end Ordered.ScaleEvolution
end
