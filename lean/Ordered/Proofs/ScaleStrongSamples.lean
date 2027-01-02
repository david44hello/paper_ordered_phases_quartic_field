-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSampleSequence

/-! Bounded site tests converging pointwise almost everywhere converge in the common L² embedding. The density corrections disappear. -/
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

variable {P : ℝ → X × X → ℝ}

variable {p : ℕ → X → ℝ} {u : ∀ n, (G n).I → ℝ} {v : Lp ℝ 2 ν}

theorem strong_samples (hp : HeatLimit G P) (hC : ∃ C, ∀ n x, |u n ((G n).cells.site x)| ≤ C)
    (hu : ∀ᵐ x ∂ν, Tendsto (fun n => u n ((G n).cells.site x)) atTop (𝓝 (v x))) :
    Tendsto (fun n => CellModes.lift (G n).cells (u n)) atTop (𝓝 v) := by
  obtain ⟨C,hC⟩ := hC
  let f n := CellModes.read (G n).cells (u n)
  have h : Converges ν f v := by
    refine Converges.ae (fun n => (G n).cells.step (fun i =>
      √((G n).cells.density i)*u n i)) ?_
    filter_upwards [hu] with x hx
    simpa only [sqrt_one,one_mul] using! (hp.densities x).sqrt.mul hx
  have hs : Strong ν 2 f v := by
    refine h.bounded_strong (M := hp.D*C) fun n x => ?_
    unfold f
    rw [CellModes.read,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (hp.upper n _) (hC n x) (abs_nonneg _) hp.pos
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hs.mem _ (Lp.memLp v)).mpr hs.norm
  simpa only [Lp.toLp_coeFn] using! hl

end Grid

end Ordered.ScaleEvolution
end
