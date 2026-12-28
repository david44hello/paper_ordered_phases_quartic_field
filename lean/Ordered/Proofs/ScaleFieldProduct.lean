-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleFieldLimit

/-! Pass from a random vector in cell coordinates to the measurable field on the product of the sample and volume spaces. -/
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

def weightedField (n : ℕ) (s t : ℝ) (z : Sample G × X) :=
  CellModes.read (G n).cells (noise G n s t z.1) z.2

def rawField (n : ℕ) (s t : ℝ) (z : Sample G × X) :=
  noise G n s t z.1 ((G n).cells.site z.2)

lemma raw_meas (n : ℕ) (s t : ℝ) : Measurable (rawField G n s t) := by
  let Q := (G n).cells
  have he : rawField G n s t = fun z : Sample G × X =>
      ∑ i, ({p : Sample G × X | Q.site p.2 = i} : Set (Sample G × X)).indicator
        (fun p => noise G n s t p.1 i) z := by
    funext z
    exact congrFun (Q.expansion (noise G n s t z.1)) z.2
  rw [he]
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact ((measurable_pi_apply i).comp ((noise_meas G n s t).comp measurable_fst)).indicator
    ((Q.measurable i).preimage measurable_snd)

lemma weighted_meas (n : ℕ) (s t : ℝ) : Measurable (weightedField G n s t) := by
  let Q := (G n).cells
  exact ((Q.step (fun i => √(Q.density i))).comp measurable_snd).mul (raw_meas G n s t)

theorem field_sq (n : ℕ) (s t : ℝ) (z : Sample G) :
    (∫ x, weightedField G n s t (z,x)^2 ∂ν) = ‖field G n s t z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,field,CellModes.scalar]
  simp only [weightedField,sq]

theorem product_mem (n : ℕ) (s t : ℝ) :
    MemLp (weightedField G n s t) 2 (F.prob.toMeasure.prod ν) := by
  have hm := weighted_meas G n s t
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun z => (memLp_two_iff_integrable_sq
      (CellModes.mem (G n).cells (noise G n s t z)).aestronglyMeasurable).mp
        (CellModes.mem (G n).cells (noise G n s t z))
  · simp_rw [Real.norm_of_nonneg (sq_nonneg _),field_sq]
    exact (memLp_two_iff_integrable_sq_norm (field_mem G F n s t).aestronglyMeasurable).mp
      (field_mem G F n s t)

def onProduct (n : ℕ) (s t : ℝ) := (product_mem G F n s t).toLp _

theorem dist_eq (n m : ℕ) (s t : ℝ) :
    dist (onProduct G F n s t) (onProduct G F m s t) =
      dist (random G F n s t) (random G F m s t) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hn := product_mem G F n s t
  have hm := product_mem G F m s t
  have hi := (memLp_two_iff_integrable_sq (hn.sub hm).aestronglyMeasurable).mp (hn.sub hm)
  rw [norm_sq,← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  refine Eq.trans ?_ ((integral_prod _ hi).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (onProduct G F n s t) (onProduct G F m s t),
      hn.coeFn_toLp,hm.coeFn_toLp] with y hy h1 h2
    rw [hy,Pi.sub_apply]
    simp only [onProduct,h1,h2,Pi.sub_apply,Real.inner_apply,sq]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (field G n s t z) (field G m s t z),
      CellModes.lift_ae (G n).cells (noise G n s t z),
      CellModes.lift_ae (G m).cells (noise G m s t z)] with x hx h1 h2
    rw [hx,Pi.sub_apply]
    simp only [field,h1,h2,Pi.sub_apply,Real.inner_apply,sq,weightedField]

end Grid

end Ordered.ScaleEvolution
end
