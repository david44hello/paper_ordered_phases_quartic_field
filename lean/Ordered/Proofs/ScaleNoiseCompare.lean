-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAdmissible
public import Ordered.Proofs.ScaleJumpMoment

/-! Gaussian increments on subintervals have no larger even moments on any reading than the full low field. -/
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

omit [IsFiniteMeasure ν] in
lemma inc_dom (H : Grid ν d a b) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ s)
    (i : H.I) : H.system.inc r t i ^ 2 ≤ H.system.inc 0 s i ^ 2 := by
  rw [Modes.inc,Modes.inc,sq_sqrt (sub_nonneg.mpr (IncGaussian.r_anti H.system hr hrt i)),
    sq_sqrt (sub_nonneg.mpr (IncGaussian.r_anti H.system le_rfl (hr.trans (hrt.trans ht)) i))]
  exact sub_le_sub (IncGaussian.r_anti H.system le_rfl hr i) (IncGaussian.r_anti H.system (hr.trans hrt) ht i)

lemma read_compare (n l : ℕ) (u v : (G n).I → ℝ)
    (h : ∀ k, u k ^ 2 ≤ v k ^ 2) :
    Integrable (fun z => Site.read 0 u (CommonWhite.draw n z) ^ (2*l)) F.prob.toMeasure ∧
      (∫ z, Site.read 0 u (CommonWhite.draw n z) ^ (2*l) ∂F.prob.toMeasure) ≤
      (∫ z, Site.read 0 v (CommonWhite.draw n z) ^ (2*l) ∂F.prob.toMeasure) := by
  obtain ⟨hi,he⟩ := moment_coord G F n l u
  refine ⟨hi,?_⟩
  rw [he,(moment_coord G F n l v).2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_le_sum fun k _ => h k) _) (moment_nonneg l)

omit [IsFiniteMeasure ν] in
lemma inc_site (H : Grid ν d a b) (r t : ℝ) (i : H.I) (z : H.I → ℝ) :
    noiseMap H.system.b (H.system.inc r t) z i =
      Site.read 0 (fun k => H.system.inc r t k * H.system.b k i) z := by
  change (∑ k, (H.system.inc r t k*z k) • H.system.b k) i = _
  simp only [Site.read,zero_add,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [IsFiniteMeasure ν] in
lemma inc_diff (n : ℕ) (r t : ℝ) (i j : (G n).I) (z : Sample G) :
    noise G n r t z i - noise G n r t z j =
      Site.read 0 (fun k => (G n).system.inc r t k *
        ((G n).system.b k i - (G n).system.b k j)) (CommonWhite.draw n z) := by
  simp only [noise,inc_site,Site.read,zero_add,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem inc_compare (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ s)
    (n l : ℕ) (i j : (G n).I) :
    Integrable (fun z => (noise G n r t z i - noise G n r t z j) ^ (2*l)) F.prob.toMeasure ∧
      (∫ z, (noise G n r t z i - noise G n r t z j) ^ (2*l) ∂F.prob.toMeasure) ≤
      (∫ z, (noise G n 0 s z i - noise G n 0 s z j) ^ (2*l) ∂F.prob.toMeasure) := by
  simp_rw [inc_diff]
  apply read_compare
  intro k
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (inc_dom (G n) hr hrt ht k) (sq_nonneg _)

theorem inc_random {P : ℝ → X × X → ℝ} (hp : HeatLimit G P)
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ s) (hs : 1 ≤ s) :
    Along.Random F.prob.toMeasure ν (extension G (fun n => noise G n r t)) := by
  have he := in_measure G F hp hr (sub_nonneg.mpr hrt)
  rw [add_sub_cancel] at he
  refine ⟨he,fun l => ?_⟩
  obtain ⟨C,hC,h⟩ := (low_random G F hp hs).bounds l
  refine ⟨C,hC,fun n x => ?_⟩
  have hc := (h n x).2
  simp only [extension,noise,inc_site] at hc ⊢
  have hu := read_compare G F n l
    (fun k => (G n).system.inc r t k * (G n).system.b k ((G n).cells.site x))
    (fun k => (G n).system.inc 0 s k * (G n).system.b k ((G n).cells.site x))
    (fun k => by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_right (inc_dom (G n) hr hrt ht k) (sq_nonneg _))
  exact ⟨hu.1,hu.2.trans hc⟩

end Grid

end Ordered.ScaleEvolution
end
