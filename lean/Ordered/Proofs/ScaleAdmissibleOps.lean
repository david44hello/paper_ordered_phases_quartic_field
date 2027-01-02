-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAdmissible

/-! The trace estimate is stable under sums and under a measure-preserving change of sample space. -/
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

def tracePower (Y : ∀ n, Ω → (G n).I → ℝ) (n : ℕ) (t : ℝ) (z : Ω) :=
  ∑ i, ∑ j, heatWeight G n t i j * increment G Y n i j z ^ 128

lemma trace_int (hY : Random γ ν (extension G Y)) (n : ℕ) (t : ℝ) :
    Integrable (tracePower G Y n t) γ := by
  have hv : Random γ (ν.prod ν) (pairField G (increment G Y)) :=
    hY.left.sub hY.right
  obtain ⟨_,_,h⟩ := pair_moments G hv 64
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (h n i j).1.const_mul _

omit [IsProbabilityMeasure γ] in
lemma pull_expectation [MeasurableSpace A] {δ : Measure A} {p : A → Ω}
    (hp : MeasurePreserving p δ γ) {f : Ω → ℝ} (hf : Integrable f γ) :
    Integrable (fun z => f (p z)) δ ∧ (∫ z, f (p z) ∂δ) = ∫ z, f z ∂γ := by
  rw [← hp.map_eq] at hf ⊢
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable hp.measurable.aemeasurable).mp hf,
    (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm⟩

theorem pull_noise [MeasurableSpace A] {δ : Measure A} [IsProbabilityMeasure δ]
    {p : A → Ω} (hp : MeasurePreserving p δ γ) (hY : Admissible G γ s Y) :
    Admissible G δ s (fun n z => Y n (p z)) := by
  refine ⟨fun n => (hY.meas n).comp hp.measurable,⟨?_,?_⟩,?_⟩
  · obtain ⟨f,hf,h⟩ := hY.random.lim
    have hm := hp.prod (MeasurePreserving.id ν)
    exact ⟨_,hf.comp hm.measurable,Moments.pull h _ hm.measurable hm.quasiMeasurePreserving⟩
  · intro r
    obtain ⟨C,hC,h⟩ := hY.random.bounds r
    refine ⟨C,hC,fun n x => ?_⟩
    have he := pull_expectation hp (h n x).1
    exact ⟨he.1,he.2.le.trans (h n x).2⟩
  · obtain ⟨D,hD⟩ := hY.trace
    exact ⟨D,fun n t ht => (pull_expectation hp (trace_int G hY.random n t)).2.le.trans
      (hD n t ht)⟩

omit [MeasurableSpace Ω] [IsFiniteMeasure ν] in
lemma trace_add (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : Ω) :
    tracePower G (fun k x => Y k x + X' k x) n t z ≤
      2^128 * (tracePower G Y n t z + tracePower G X' n t z) := by
  unfold tracePower
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hw : 0 ≤ heatWeight G n t i j :=
    mul_nonneg (mul_nonneg ((G n).mesh.valid.pos i).le ((G n).mesh.valid.pos j).le)
      ((G n).mesh.heat.nonneg _ ht i j)
  have he : increment G (fun k x => Y k x + X' k x) n i j z =
      increment G Y n i j z + increment G X' n i j z := by
    simp only [increment,Pi.add_apply]
    ring
  rw [he,← mul_add,mul_left_comm ((2:ℝ)^128)]
  exact mul_le_mul_of_nonneg_left (plus_bound _ _ 64) hw

theorem add_noise (hY : Admissible G γ s Y) (hX : Admissible G γ s X') :
    Admissible G γ s (fun n z => Y n z + X' n z) := by
  have hr : Random γ ν (extension G (fun n z => Y n z + X' n z)) := hY.random.add hX.random
  refine ⟨fun n => (hY.meas n).add (hX.meas n),hr,?_⟩
  obtain ⟨D,hD⟩ := hY.trace
  obtain ⟨C,hC⟩ := hX.trace
  refine ⟨2^128*(D+C),fun n t ht => ?_⟩
  have hi := trace_int G hY.random n t
  have hj := trace_int G hX.random n t
  refine (integral_mono (trace_int G hr n t) ((hi.add hj).const_mul (2^128))
    (trace_add G n ht.1.le)).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hj,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hD n t ht) (hC n t ht)) (by positivity)

end Grid

end Ordered.ScaleEvolution
end
