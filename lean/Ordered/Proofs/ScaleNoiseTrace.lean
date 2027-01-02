-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleNoiseCompare

/-! Transfer the small-time heat trace from the full field to increments over any subinterval. -/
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

variable {r t : ℝ}

theorem noise_admissible {P : ℝ → X × X → ℝ} (hp : HeatLimit G P)
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ s) (hs : 1 ≤ s) :
    Admissible G F.prob.toMeasure s (fun n => noise G n r t) := by
  refine ⟨fun n => noise_meas G n _ _,inc_random G F hp hr hrt ht hs,
    jumpCap a d s,fun n u hu => ?_⟩
  refine le_trans ?_ (trace_bound G F hs n hu)
  have h (i j : (G n).I) := inc_compare G F hr hrt ht n 64 i j
  have hl (i j : (G n).I) := (h i j).1.const_mul (heatWeight G n u i j)
  have hh (i j : (G n).I) :=
    (moment_diff G F hs n 64 i j).1.const_mul (heatWeight G n u i j)
  simp only [weightedJump,TruePair.Block.avg,increment,heatWeight,show 2*64=(128:ℕ) from rfl] at hl hh ⊢
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hl i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hl i j),integral_finsetSum _ (fun j _ => hh i j)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h i j).2
    (mul_nonneg (mul_nonneg ((G n).mesh.valid.pos i).le ((G n).mesh.valid.pos j).le)
      ((G n).mesh.heat.nonneg u hu.1.le i j))

end Grid

end Ordered.ScaleEvolution
end
