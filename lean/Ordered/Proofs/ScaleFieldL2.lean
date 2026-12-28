-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleNoiseShift

/-! Put the coupled fields in the space of square-integrable random vectors and identify the distance there with the integrated square. -/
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
variable (G : A → Grid ν d a b) (F : Realization G)

lemma mem_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : I → E) (x : I → ℝ) (W : I → Ω → ℝ) (hw : ∀ i, MemLp (W i) 2 γ) :
    MemLp (fun z => ∑ i, (x i*W i z) • u i) 2 γ := by
  refine memLp_finsetSum Finset.univ (f := fun i z => (x i*W i z) • u i) fun i _ => ?_
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (u i)
  exact L.lipschitzWith.comp_memLp (map_zero L) ((hw i).const_mul (x i))

lemma field_mem (n : A) (s t : ℝ) :
    MemLp (field G n s t) 2 F.prob.toMeasure := by
  have he : field G n s t = fun z : Sample G =>
      ∑ i, ((G n).system.inc s t i * z ⟨n,i⟩) • (G n).frame i :=
    funext fun z => CellModes.noise (G n).cells (G n).system _ (CommonWhite.draw n z)
  rw [he]
  exact mem_sum (G n).frame ((G n).system.inc s t) _ (F.mem n)

def random (n : A) (s t : ℝ) :=
  (field_mem G F n s t).toLp (field G n s t)

lemma random_ae (n : A) (s t : ℝ) :
    ⇑(random G F n s t) =ᵐ[F.prob.toMeasure] field G n s t :=
  (field_mem G F n s t).coeFn_toLp

lemma norm_sq (n m : A) (s t : ℝ) :
    ‖random G F n s t - random G F m s t‖^2 =
      ∫ z, ‖field G n s t z - field G m s t z‖^2 ∂F.prob.toMeasure := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [random_ae G F n s t,random_ae G F m s t,
    Lp.coeFn_sub (random G F n s t) (random G F m s t)] with z hn hm hx
  rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,hn,hm]

theorem distance_bound (n m : A) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    dist (random G F n s (s+h)) (random G F m s (s+h)) ≤
      √h * dist ((G n).resolvent 0) ((G m).resolvent 0) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hh,norm_sq]
  exact compare G F n m hs hh

end Grid

end Ordered.ScaleEvolution
end
