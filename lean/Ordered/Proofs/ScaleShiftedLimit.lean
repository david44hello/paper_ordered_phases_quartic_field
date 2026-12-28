-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCostLimit

/-! Obtain strong convergence at every nonnegative shift from the contraction at mass one. Undo the embedding by the two reciprocal square roots of the density. -/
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

def rawKernel (s : ℝ) (n : ℕ) (p : X × X) :=
  (G n).system.kernel s ((G n).cells.site p.1) ((G n).cells.site p.2)

def inverseDensity (n : ℕ) (p : X × X) :=
  (√(density G n p.1))⁻¹ * (√(density G n p.2))⁻¹

namespace HeatLimit
variable {G} {P : ℝ → X × X → ℝ} (B : Grid.HeatLimit G P)
include B

theorem matrix_shift (hs : 0 ≤ s) :
    ∃ C : X × X → ℝ, Measurable C ∧ Strong (ν.prod ν) 2
      (fun n => CellModes.kernel (G n).cells ((G n).system.kernel s)) C := by
  obtain ⟨C,hC⟩ := B.limit
  have hc : CauchySeq (fun n => (G n).resolvent s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hC.cauchySeq)
    intro n
    rw [dist_eq_norm,dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (shift_le _ _ hs)
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Y,(Lp.stronglyMeasurable Y).measurable,?_,fun n => CellModes.kernel_mem _ _,
    Lp.memLp Y,?_⟩
  · intro n
    exact (G n).cells.measurable_pair (fun i j =>
      √((G n).cells.density i) * (G n).system.kernel s i j * √((G n).cells.density j))
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n =>
      CellModes.kernel_mem (G n).cells ((G n).system.kernel s)) _ (Lp.memLp Y)).mp
    simpa only [Lp.toLp_coeFn] using! hy

lemma inv_le (n : ℕ) (x : X) : (√(density G n x))⁻¹ ≤ √B.D := by
  have ht := (G n).cells.density_pos (G n).mesh.valid ((G n).cells.site x)
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt ((inv_le_iff_one_le_mul₀ ht).mpr (B.lower _ _))

theorem shifted_limit (hs : 0 ≤ s) : ∃ K, Measurable K ∧
    Strong (ν.prod ν) 2 (rawKernel G s) K := by
  obtain ⟨Y,hy,hv⟩ := B.matrix_shift hs
  have hw : Converges (ν.prod ν) (inverseDensity G) (fun _ => 1) := by
    refine Converges.ae (fun n => (G n).cells.measurable_pair
      (fun i j => (√((G n).cells.density i))⁻¹ * (√((G n).cells.density j))⁻¹)) ?_
    filter_upwards with p
    have ht (x) := (B.densities x).sqrt.inv₀ (by simp)
    simpa using! (ht p.1).mul (ht p.2)
  have hb (n : ℕ) (p : X × X) : |inverseDensity G n p| ≤ √B.D * √B.D := by
    rw [inverseDensity,abs_of_nonneg (by positivity)]
    exact mul_le_mul (B.inv_le n _) (B.inv_le n _) (by positivity) (by positivity)
  have he : rawKernel G s = fun n z => inverseDensity G n z *
      CellModes.kernel (G n).cells ((G n).system.kernel s) z := by
    funext n z
    have hi := sqrt_pos.mpr ((G n).cells.density_pos (G n).mesh.valid ((G n).cells.site z.1))
    have hj := sqrt_pos.mpr ((G n).cells.density_pos (G n).mesh.valid ((G n).cells.site z.2))
    unfold rawKernel inverseDensity density CellModes.kernel
    field_simp
  refine ⟨Y,hy,?_⟩
  rw [he]
  refine weighted hv hw hb ?_
  intro n
  have hm : MemLp (rawKernel G s n) 2 (ν.prod ν) :=
    (G n).cells.pair_mem ((G n).system.kernel s) _
  rw [he] at hm
  exact hm

end HeatLimit
end Grid

end Ordered.ScaleEvolution
end
