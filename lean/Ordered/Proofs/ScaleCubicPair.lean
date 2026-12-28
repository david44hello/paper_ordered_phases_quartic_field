-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicLimit
public import Ordered.Proofs.ScaleCubicMoment

/-! Convergence of the centered second polynomial from physical heat and coefficient convergence, with no independent cubic hypothesis. -/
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

variable {P : ℝ → X × X → ℝ}

open Along

def amplitude (q : ℝ) (n : ℕ) (i j : (G n).I) (z : Sample G) :=
  48 * (G n).mesh.k i * (G n).mesh.k j * noise G n 0 q z i

def difference (q : ℝ) (n : ℕ) (i j : (G n).I) (z : Sample G) :=
  noise G n 0 q z i-noise G n 0 q z j

def ampCap (d a q : ℝ) := (48*d*d)^2 * (moment 1 * varianceCap d a q ^ 1)

include G in
lemma amp_nonneg (hq : 1 ≤ q) : 0 ≤ ampCap d a q := by
  have ht := moment_nonneg 1
  have hv : 0 ≤ varianceCap d a q := by
    have hd := (G 0).mesh.bounds.nonneg
    unfold varianceCap freeConst Scale.Graph.sliceBound
    positivity
  exact mul_nonneg (sq_nonneg _) (mul_nonneg ht (pow_nonneg hv _))

lemma amp_moment (hq : 1 ≤ q) (n : ℕ) (i j : (G n).I) :
    Integrable (fun z => amplitude G q n i j z ^ 2) F.prob.toMeasure ∧
    (∫ z, amplitude G q n i j z ^ 2 ∂F.prob.toMeasure) ≤ ampCap d a q := by
  let c := 48 * (G n).mesh.k i * (G n).mesh.k j
  have hn := (G n).mesh.positive
  have hd := (G n).mesh.base_nonneg
  have hc : c ≤ 48*d*d := mul_le_mul
    (mul_le_mul_of_nonneg_left ((G n).mesh.upper i) (by norm_num)) ((G n).mesh.upper j)
      (hn j).le (by positivity)
  obtain ⟨hi,hb⟩ := moment_site G F hq n 1 i
  have hz : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (hn i).le) (hn j).le
  simp only [amplitude,mul_pow (48*(G n).mesh.k i*(G n).mesh.k j),integral_const_mul]
  exact ⟨hi.const_mul (c^2),mul_le_mul (pow_le_pow_left₀ hz hc 2) hb
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)⟩

theorem pair_jump (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    Mean F.prob.toMeasure (fun n z => pairJump G hq n (noise G n 0 q z)) := by
  have hy := low_random G F hp hq
  have hk := Random.spatial (γ := F.prob.toMeasure) (wick_data G hp hc hq).1
  have hx := (((Random.const F.prob.toMeasure (ν.prod ν) 48).mul hk.left).mul hk.right).mul hy.left
  have hw := hx.mul (hy.left.sub hy.right)
  refine cubic G (times G (amplitude G q) (difference G q)) hp hq hw
    (K := flowCap d a * (d*(ampCap d a q+1)+jumpCap a d q)) ?_
  intro n t ht
  have hm (i : (G n).I) := (measurable_pi_apply i).comp (noise_meas G n 0 q)
  refine test_bound G (U := amplitude G q) (W := difference G q)
    (D := jumpCap a d q) hq n ht (amp_nonneg G hq)
    (fun i j => Measurable.mul (measurable_const (a := 48*(G n).mesh.k i*(G n).mesh.k j)) (hm i))
    (fun i j => (hm i).sub (hm j)) (amp_moment G F hq n)
    (fun i j => (moment_diff G F hq n 64 i j).1) ?_
  exact trace_bound G F hq n ht

theorem r_limit (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    Mean F.prob.toMeasure (rValue G hq) :=
  r_mean G F hp hc hq (pair_jump G F hp hc hq)

end Grid

end Ordered.ScaleEvolution
end
