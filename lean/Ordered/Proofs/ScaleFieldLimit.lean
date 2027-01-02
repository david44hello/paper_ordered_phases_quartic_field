-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFieldL2
public import Ordered.Proofs.ScaleMassLimit

/-! Mean-square convergence of the coupled Gaussian increments from the isometric heat convergence hypothesis. -/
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

theorem mean_square (F : Realization G) {P : ℝ → X × X → ℝ}
    (hp : HeatLimit G P) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    ∃ X, Tendsto (fun n => random G F n s (s+h)) atTop (𝓝 X) := by
  obtain ⟨C,hC⟩ := hp.limit
  have he := cauchySeq_iff_tendsto_dist_atTop_0.mp hC.cauchySeq
  have hv := he.const_mul (√h)
  rw [mul_zero] at hv
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  exact squeeze_zero (fun _ => dist_nonneg) (fun z => distance_bound G F z.1 z.2 hs hh) hv

theorem low_limit (F : Realization G) {P : ℝ → X × X → ℝ}
    (hp : HeatLimit G P) (hq : 0 ≤ q) :
    ∃ X, Tendsto (fun n => random G F n 0 q) atTop (𝓝 X) := by
  simpa only [zero_add] using mean_square G F hp (le_refl (0:ℝ)) hq

end Grid

end Ordered.ScaleEvolution
end
