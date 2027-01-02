-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMeshGraph

/-! Resolve the shifted covariance into the same dyadic heat windows as the mass-one resolvent. The loss in each positive-index window is quadratic in its radius. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Windows
variable [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {A : ℝ}

def shifted (p : ℝ → I → I → ℝ) (q : ℝ) (n : ℕ) (i j : I) :=
  ∫ t in window n, Real.exp (-(1+q)*t) * p t i j

lemma shifted_int (h : Thermal.MarkovHeatSemigroup w L p A) (hq : 0 ≤ q)
    (n : ℕ) (i j : I) :
    IntegrableOn (fun t => Real.exp (-(1+q)*t) * p t i j) (window n) :=
  (h.integrableOn_exp_p (v := 1+q) (by positivity) i j (le_refl (0:ℝ))).mono_set (subset n)

lemma shifted_sum (h : Thermal.MarkovHeatSemigroup w L p A) (hq : 0 ≤ q) (i j : I) :
    HasSum (fun n => shifted p q n i j) (Thermal.freeResolvent p (1+q) i j) :=
  Series.integral_windows (h.integrableOn_exp_p (v := 1+q) (by positivity) i j (le_refl (0:ℝ)))

lemma shifted_range (h : Thermal.MarkovHeatSemigroup w L p A) (hq : 0 ≤ q)
    (n : ℕ) (i j : I) : shifted p q n i j ∈ Icc 0 (slice p n i j) := by
  constructor
  · exact setIntegral_nonneg (measurable n) fun t ht =>
      mul_nonneg (Real.exp_pos _).le (h.nonneg t (mem_Ioi.mp (subset n ht)).le i j)
  · refine setIntegral_mono_on (shifted_int h hq n i j) (integrable h n i j)
      (measurable n) fun t ht => ?_
    have hp := mem_Ioi.mp (subset n ht)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
      (h.nonneg t hp.le i j)

lemma shifted_loss (h : Thermal.MarkovHeatSemigroup w L p A) (hq : 1 ≤ q)
    (n : ℕ) (i j : I) :
    slice p n i j - shifted p q n i j ≤ 4*q * Scale.radius n ^ 2 * slice p n i j := by
  by_cases hn : n = 0
  · subst n
    refine (sub_le_self _ (shifted_range h (zero_le_one.trans hq) _ i j).1).trans ?_
    exact le_mul_of_one_le_left (nonneg h _ _ _) (by norm_num [Scale.radius]; linarith)
  have hi := integrable h n i j
  unfold slice shifted
  rw [← integral_sub hi (shifted_int h (zero_le_one.trans hq) n i j),← integral_const_mul]
  refine setIntegral_mono_on (hi.sub (shifted_int h (zero_le_one.trans hq) n i j))
    (hi.const_mul _) (measurable n) fun t ht => ?_
  have hp := mem_Ioi.mp (subset n ht)
  have he : 1-Real.exp (-(q*t)) ≤ 4*q*Scale.radius n^2 := by
    rw [window,ite_eq_right hn] at ht
    linarith [Real.add_one_le_exp (-(q*t)),mul_le_mul_of_nonneg_left ht.2 (zero_le_one.trans hq)]
  rw [show -(1+q)*t = -(q*t) + -t by ring,Real.exp_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he
    (mul_nonneg (Real.exp_pos (-t)).le (h.nonneg t hp.le i j)))

end Windows

end Ordered.ScaleEvolution
end
