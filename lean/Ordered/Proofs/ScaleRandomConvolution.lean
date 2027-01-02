-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAdmissible

/-! A shifted graph resolvent acts convergently on random inputs. Jensen applies before expectation, at the original cell volumes. -/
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

open Along
variable [IsProbabilityMeasure γ]
    {P : ℝ → X × X → ℝ}
    {Y X' : ∀ n, Ω → (G n).I → ℝ}

def action (s : ℝ) (n : ℕ) (z : (G n).I → ℝ) (i : (G n).I) :=
  ∑ j, (G n).mesh.G.w j * (G n).system.kernel s i j * z j

omit [IsFiniteMeasure ν] in
theorem kernel_mass (hs : 1 ≤ s) (n : ℕ) (i : (G n).I) :
    (∑ j, (G n).mesh.G.w j * (G n).system.kernel s i j) ≤ 1 := by
  let B := (G n).mesh.concrete hs
  exact le_trans (le_mul_of_one_le_left (Finset.sum_nonneg fun j _ =>
    mul_nonneg ((G n).mesh.valid.pos j).le (B.path.cpos hs i j)) hs) (B.path.c_small hs i)

omit [IsProbabilityMeasure γ] [IsFiniteMeasure ν] in
theorem measurable_of_extension (hr : Random γ ν (extension G Y)) (n : ℕ) (i : (G n).I) :
    Measurable (fun z => Y n z i) := by
  obtain ⟨x,rfl⟩ := site_exists G n i
  obtain ⟨_,_,h⟩ := hr.lim
  exact (h.meas n).comp (measurable_id.prodMk (measurable_const (a := x)))

omit [IsFiniteMeasure ν] in
theorem action_moments (hs : 1 ≤ s) (hr : Random γ ν (extension G Y)) :
    EvenMoments γ (extension G (fun n z => action G s n (Y n z))) := by
  intro r
  by_cases h0 : r = 0
  · subst r
    simp
    exact ⟨1,zero_le_one,fun _ => le_rfl⟩
  obtain ⟨C,hC,h⟩ := moments G hr r
  refine ⟨C,hC,fun n x => ?_⟩
  let i := (G n).cells.site x
  let w := fun j => (G n).mesh.G.w j * (G n).system.kernel s i j
  have hw (j) : 0 ≤ w j :=
    mul_nonneg ((G n).mesh.valid.pos j).le (((G n).mesh.concrete hs).path.cpos hs i j)
  have hw' : (∑ j, w j) ≤ 1 := kernel_mass G hs n i
  let f := fun z => ∑ j, w j * Y n z j
  have hf : Measurable f := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (measurable_of_extension G hr n j)
  have hc (z) : f z ^ (2*r) ≤ ∑ j, w j * Y n z j ^ (2*r) := by
    have hp : (1:ℝ) ≤ ((2*r:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*r)
    simpa only [rpow_natCast,one_rpow,one_mul,(even_two_mul r).pow_abs] using!
      Volume.jensen hp hw zero_le_one hw' (Y n z)
  have hi (j) := (h n j).1.const_mul (w j)
  have hu := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have ht : Integrable (fun z => f z^(2*r)) γ := by
    refine hu.mono' (hf.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (even_pos _ _)]
    exact hc z
  refine ⟨ht,(integral_mono ht hu hc).trans ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine le_trans ?_ (mul_le_of_le_one_left hC hw')
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h n j).2 (hw j)

end Grid

end Ordered.ScaleEvolution
end
