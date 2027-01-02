-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFieldProduct

/-! Strong convergence of the weighted fields on the product gives convergence in measure of the unweighted fields. -/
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
variable (G : ℕ → Grid ν d a b) (F : Realization G)

variable {P : ℝ → X × X → ℝ}
theorem weighted_converges (hp : HeatLimit G P) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ∃ Z : Sample G × X → ℝ, Measurable Z ∧
      Strong (F.prob.toMeasure.prod ν) 2 (fun n => weightedField G n s (s+h)) Z := by
  obtain ⟨Y,hY⟩ := mean_square G F hp hs hh
  have hc : CauchySeq (fun n => onProduct G F n s (s+h)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [dist_eq]
    exact cauchySeq_iff_tendsto_dist_atTop_0.mp hY.cauchySeq
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Z,(Lp.stronglyMeasurable Z).measurable,fun n => weighted_meas G n _ _,
    fun n => product_mem G F n _ _, Lp.memLp Z,?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => product_mem G F n s (s+h))
    _ (Lp.memLp Z)).mp
  simpa only [Lp.toLp_coeFn] using! hZ

theorem in_measure (hp : HeatLimit G P) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ∃ Z : Sample G × X → ℝ, Measurable Z ∧
      Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n s (s+h)) Z := by
  obtain ⟨Z,hZ,hv⟩ := weighted_converges G F hp hs hh
  let w (n : ℕ) (z : Sample G × X) := √((G n).cells.density ((G n).cells.site z.2))
  have hw : Converges (F.prob.toMeasure.prod ν) w (fun _ => 1) := by
    refine Converges.ae (fun n => ((G n).cells.step
      (fun i => √((G n).cells.density i))).comp measurable_snd) ?_
    exact ae_of_all _ fun z => by simpa using! (hp.densities z.2).sqrt
  refine ⟨Z,hZ,((hv.conv (by norm_num)).div hw (ae_of_all _ fun _ => one_ne_zero)).congr
    (fun n z => ?_) (by simp)⟩
  have hz := sqrt_pos.mpr ((G n).cells.density_pos (G n).mesh.valid ((G n).cells.site z.2))
  exact mul_div_cancel_left₀ _ hz.ne'

end Grid

end Ordered.ScaleEvolution
end
