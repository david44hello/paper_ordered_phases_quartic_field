-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleLowVariance

/-! Higher coordinate moments of the common Gaussian sample, including differences at a pair of cells. -/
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
open ProbabilityTheory

def moment (r : ℕ) := ∫ x, x^(2*r) ∂gaussianReal 0 1

lemma moment_nonneg (r : ℕ) : 0 ≤ moment r := by
  exact integral_nonneg fun x => by rw [pow_mul]; positivity

lemma moment_read (r : ℕ) (u : I → ℝ) :
    (∫ z, Site.read 0 u z ^ (2*r) ∂white I) =
      moment r * (∑ i, u i ^ 2)^r := by
  have hu : Measurable (fun x : ℝ => x^(2*r)) := by fun_prop
  have he := integral_map (μ := white I)
    (Site.polynomial 0 u).smooth.continuous.measurable.aemeasurable
    hu.aestronglyMeasurable
  rw [IncGaussian.read_law,integral_map (by fun_prop) hu.aestronglyMeasurable] at he
  refine he.symm.trans ?_
  have hp : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : (√(∑ i, u i ^ 2))^(2*r) = (∑ i, u i ^ 2)^r := by
    rw [pow_mul,sq_sqrt hp]
  simp_rw [mul_pow,hv,integral_const_mul]
  exact mul_comm _ _

variable (G : ℕ → Grid ν d a b) (F : Realization G)

theorem moment_coord (n r : ℕ) (u : (G n).I → ℝ) :
    Integrable (fun z => Site.read 0 u (CommonWhite.draw n z) ^ (2*r)) F.prob.toMeasure ∧
    (∫ z, Site.read 0 u (CommonWhite.draw n z) ^ (2*r) ∂F.prob.toMeasure) =
      moment r * (∑ i, u i ^ 2)^r := by
  have ht := (Site.polynomial 0 u).pow (2*r)
  have hm := ht.smooth.continuous.measurable
  have hi := (white_standard _).moment _ ht
  have he := moment_read r u
  rw [← F.law n (G n).orthonormal,integrable_map_measure hm.aestronglyMeasurable
    (CommonWhite.draw_meas n).aemeasurable] at hi
  rw [← F.law n (G n).orthonormal,integral_map (CommonWhite.draw_meas n).aemeasurable
    hm.aestronglyMeasurable] at he
  exact ⟨hi,he⟩

theorem moment_site (hq : 1 ≤ q) (n r : ℕ) (i : (G n).I) :
    Integrable (fun z => noise G n 0 q z i ^ (2*r)) F.prob.toMeasure ∧
    (∫ z, noise G n 0 q z i ^ (2*r) ∂F.prob.toMeasure) ≤
      moment r * varianceCap d a q ^ r := by
  unfold noise
  simp_rw [read_site]
  have h := moment_coord G F n r ((G n).coeff q i)
  exact ⟨h.1,h.2.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((G n).coeff_bound hq i) _)
      (moment_nonneg r))⟩

theorem moment_diff (hq : 1 ≤ q) (n r : ℕ) (i j : (G n).I) :
    Integrable (fun z => (noise G n 0 q z i-noise G n 0 q z j) ^ (2*r)) F.prob.toMeasure ∧
    (∫ z, (noise G n 0 q z i-noise G n 0 q z j) ^ (2*r) ∂F.prob.toMeasure) ≤
      moment r * (4*varianceCap d a q)^r := by
  let u := fun k => (G n).coeff q i k - (G n).coeff q j k
  have he (z : Sample G) :
      noise G n 0 q z i - noise G n 0 q z j = Site.read 0 u (CommonWhite.draw n z) := by
    simp only [noise,read_site,Site.read,u,zero_add,sub_mul,Finset.sum_sub_distrib]
  simp_rw [he]
  have h := moment_coord G F n r u
  exact ⟨h.1,h.2.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((G n).diff_bound hq i j) _)
      (moment_nonneg r))⟩

end Grid

end Ordered.ScaleEvolution
end
