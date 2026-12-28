-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlong
public import Mathlib.Algebra.Order.Star.Real

/-! Convergence in measure together with even moments bounded uniformly over the cells. This class is closed under the polynomial operations used in the centered action. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Along
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
 {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
 {f g : ℕ → Ω × X → ℝ} [IsProbabilityMeasure γ]

def EvenMoments (γ : Measure Ω) (f : ℕ → Ω × X → ℝ) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, Integrable (fun z => f n (z,x)^(2*r)) γ ∧
    (∫ z, f n (z,x)^(2*r) ∂γ) ≤ C

structure Random (γ : Measure Ω) (μ : Measure X) (f : ℕ → Ω × X → ℝ) : Prop where
  lim : ∃ a, Measurable a ∧ Converges (γ.prod μ) f a
  bounds : EvenMoments γ f

lemma even_pos (x : ℝ) (r : ℕ) : 0 ≤ x^(2*r) := by rw [pow_mul]; positivity

theorem EvenMoments.op (hf : EvenMoments γ f) (hg : EvenMoments γ g)
    (F : ℝ → ℝ → ℝ) (hm : ∀ n, Measurable (fun p => F (f n p) (g n p)))
    (h : ∀ r : ℕ, ∃ (k : ℕ) (a : ℝ), 0 ≤ a ∧
      ∀ x y, F x y ^ (2*r) ≤ a * (x ^ (2*k) + y ^ (2*k))) :
    EvenMoments γ (fun n p => F (f n p) (g n p)) := by
  intro r
  obtain ⟨k,a,ha,hk⟩ := h r
  obtain ⟨C,hC,hf⟩ := hf k
  obtain ⟨D,hD,hg⟩ := hg k
  refine ⟨a*(C+D),by positivity,fun n x => ?_⟩
  obtain ⟨hi,hu⟩ := hf n x
  obtain ⟨hj,hv⟩ := hg n x
  have hI := (hi.add hj).const_mul a
  have hM : Measurable (fun z => F (f n (z,x)) (g n (z,x)) ^ (2*r)) :=
    ((hm n).comp measurable_prodMk_right).pow_const _
  have hJ : Integrable (fun z => F (f n (z,x)) (g n (z,x)) ^ (2*r)) γ := by
    refine hI.mono' hM.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (even_pos _ _)]
    exact hk _ _
  refine ⟨hJ,(integral_mono hJ hI (fun z => hk _ _)).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hu hv) ha

lemma plus_bound (x y : ℝ) (r : ℕ) :
    (x+y)^(2*r) ≤ 2^(2*r) * (x^(2*r) + y^(2*r)) := by
  have ht : |x+y| ≤ 2 * max |x| |y| :=
    (abs_add_le _ _).trans ((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq (two_mul _).symm)
  have he : Even (2*r) := even_two_mul r
  rw [← he.pow_abs (x+y)]
  refine (pow_le_pow_left₀ (abs_nonneg _) ht _).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,he.pow_abs]
    exact le_add_of_nonneg_left (even_pos x r)
  · rw [max_eq_left h,he.pow_abs]
    exact le_add_of_nonneg_right (even_pos y r)

lemma times_bound (x y : ℝ) (r : ℕ) :
    (x*y)^(2*r) ≤ 1 * (x^(2*(2*r)) + y^(2*(2*r))) := by
  rw [one_mul,mul_pow,mul_comm 2 (2*r),pow_mul x (2*r),pow_mul y (2*r)]
  nlinarith only [sq_nonneg (x^(2*r)-y^(2*r)),sq_nonneg (x^(2*r)),sq_nonneg (y^(2*r))]

end Along

end Ordered.ScaleEvolution
end
