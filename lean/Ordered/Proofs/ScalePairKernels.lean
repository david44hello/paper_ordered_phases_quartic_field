-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleLocalLimit

/-! The first two powers of the shifted kernel and the difference of the cubes converge in mean on pairs of cells. -/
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

theorem kernel_change (hq : 1 ≤ q) (n : ℕ) (z : X × X) :
    |rawKernel G 0 n z - rawKernel G q n z| ≤ varianceCap d a q := by
  let B := (G n).mesh.concrete (le_refl (1:ℝ))
  let i := (G n).cells.site z.1
  let j := (G n).cells.site z.2
  rw [rawKernel,rawKernel,(G n).mass_one]
  change |B.a.model.C i j-B.path.C q i j| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (B.path.c_le hq i j))]
  exact (regular B.path B.a.heat rfl rfl).change q hq i j

theorem kernels (hp : HeatLimit G P) (hq : 1 ≤ q) :
    Along.Mean (ν.prod ν) (rawKernel G q) ∧
    Along.Mean (ν.prod ν) (fun n p => rawKernel G q n p ^ 2) ∧
    Along.Mean (ν.prod ν) (fun n p => rawKernel G 0 n p ^ 3 - rawKernel G q n p ^ 3) := by
  obtain ⟨u,hu,hc⟩ := hp.shifted_limit (le_refl (0:ℝ))
  obtain ⟨v,hv,hk⟩ := hp.shifted_limit (zero_le_one.trans hq)
  refine ⟨⟨v,hv,hk.two_one⟩,?_,?_⟩
  · simp only [sq]
    exact ⟨_,hv.mul hv,hk.prod hk⟩
  · exact ⟨_,(hu.pow_const 3).sub (hv.pow_const 3),hc.cube_difference hk
      (M := varianceCap d a q) (fun n => ae_of_all _ (kernel_change G hq n))⟩

def densityPair (n : ℕ) (p : X × X) := density G n p.1 * density G n p.2

theorem density_pair_bound (hp : HeatLimit G P) : Along.Bounded (ν.prod ν) (densityPair G) := by
  have hd : Along.Bounded ν (density G) :=
    ⟨_,measurable_const,hp.density_conv,_,hp.density_le⟩
  exact (hd.pull Prod.fst measurable_fst Measure.quasiMeasurePreserving_fst).mul
    (hd.pull Prod.snd measurable_snd Measure.quasiMeasurePreserving_snd)

theorem integrate_pair (n : ℕ) (f : (G n).I → (G n).I → ℝ) :
    (∫ p, densityPair G n p * f ((G n).cells.site p.1) ((G n).cells.site p.2) ∂ν.prod ν) =
      Scale.pair (G n).mesh.G.w f := by
  let Q := (G n).cells
  let g := fun i j => Q.density i * Q.density j * f i j
  have hi := memLp_one_iff_integrable.mp (Q.pair_mem g 1)
  refine (integral_prod _ hi).trans ?_
  let r := fun i => ∑ j, (G n).mesh.G.w j * f i j
  refine Eq.trans ?_ ((Q.sum_eq r).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (∫ y, g (Q.site x) (Q.site y) ∂ν) = Q.density (Q.site x) * r (Q.site x)
    unfold r
    rw [← Q.sum_eq (f (Q.site x)),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by change g _ _ = _; unfold g; ring)
  · simp only [r,Scale.pair,Finset.mul_sum,mul_assoc]

end Grid

end Ordered.ScaleEvolution
end
