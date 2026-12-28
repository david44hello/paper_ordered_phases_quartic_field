-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScalePairField
public import Ordered.Proofs.ScaleJumpMoment

/-! The cell-density factors convert ordinary spatial integrals into graph sums at each time. This holds for the diagonal of the graph and for ordered pairs. -/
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

def density (n : ℕ) (x : X) := (G n).cells.density ((G n).cells.site x)
def volumeHeat (n : ℕ) (t : ℝ) (p : X × X) :=
  density G n p.1 * density G n p.2 *
    (G n).mesh.G.kernel t ((G n).cells.site p.1) ((G n).cells.site p.2)

lemma heat_sum (n : ℕ) (t : ℝ) (y : (G n).I → ℝ) :
    (∫ p, volumeHeat G n t p *
      (y ((G n).cells.site p.1)-y ((G n).cells.site p.2))^128 ∂ν.prod ν) =
    TruePair.Block.avg (G n).mesh.G.w ((G n).mesh.G.kernel t)
      (fun i j => (y i-y j)^128) := by
  let Q := (G n).cells
  let H := (G n).mesh.G.kernel t
  let f := fun i j => Q.density i * Q.density j * H i j * (y i-y j)^128
  have hi := memLp_one_iff_integrable.mp (Q.pair_mem f 1)
  refine (integral_prod _ hi).trans ?_
  let r := fun i => ∑ j, (G n).mesh.G.w j * (H i j * (y i-y j)^128)
  have hh (x : X) : (∫ z, volumeHeat G n t (x,z) *
        (y (Q.site x)-y (Q.site z))^128 ∂ν) = Q.density (Q.site x)*r (Q.site x) := by
    unfold r
    rw [← Q.sum_eq (fun j => H (Q.site x) j * (y (Q.site x)-y j)^128),← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change f (Q.site x) (Q.site z) = _
    unfold f
    ring
  refine Eq.trans ?_ ((Q.sum_eq r).trans ?_)
  · exact integral_congr_ae (ae_of_all _ hh)
  · simp only [r,H,TruePair.Block.avg,Finset.mul_sum,mul_assoc]

variable {G} {P : ℝ → X × X → ℝ}
namespace HeatLimit
variable (B : HeatLimit G P)
include B

lemma density_le (n : ℕ) (x : X) : |density G n x| ≤ B.D^2 := by
  have hp := ((G n).cells.density_pos (G n).mesh.valid ((G n).cells.site x)).le
  unfold density
  rw [abs_of_nonneg hp,← sq_sqrt hp]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (B.upper n _) _

lemma density_conv : Converges ν (density G) (fun _ => 1) :=
  Converges.ae (fun n => (G n).cells.step _) (ae_of_all _ B.densities)

lemma volume_conv {t : ℝ} (ht : 0 < t) :
    Converges (ν.prod ν) (fun n => volumeHeat G n t) (P t) := by
  have hv := Cells.raw_heat (fun n => (G n).cells) (fun n => (G n).mesh.valid)
    (fun n => (G n).mesh.heat) B.densities ht (B.heat t ht)
  have hf := Moments.pull B.density_conv Prod.fst measurable_fst
    (Measure.quasiMeasurePreserving_fst (ν := ν))
  have hs := Moments.pull B.density_conv Prod.snd measurable_snd
    (Measure.quasiMeasurePreserving_snd (μ := ν))
  exact ((hf.mul hs).mul (hv.conv (by norm_num))).congr (fun _ _ => rfl) (by simp)

lemma volume_bound {t : ℝ} (ht : 0 < t) (n : ℕ) (p : X × X) :
    |volumeHeat G n t p| ≤ B.D^2 * B.D^2 * (a * (1 + t^(-(3:ℝ)/2))) := by
  rw [volumeHeat,abs_mul,abs_mul,abs_of_nonneg ((G n).mesh.heat.nonneg _ ht.le _ _)]
  exact mul_le_mul (mul_le_mul (B.density_le n _) (B.density_le n _) (abs_nonneg _) (sq_nonneg _))
    ((G n).mesh.heat.heat_bound t ht _ _) ((G n).mesh.heat.nonneg _ ht.le _ _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end HeatLimit
end Grid

end Ordered.ScaleEvolution
end
