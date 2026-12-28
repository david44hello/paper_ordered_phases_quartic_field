-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSmoothingDifference

/-! The second increment integrated against the heat row is small to first order in the elapsed heat time. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace Smoothing
variable {s u M p : ℝ} {w f x : I → ℝ} {G : Model I}

variable {H : Heat G}

theorem energy (b : Path G) (he : HeatEquation H) (hs : 1 ≤ s) (hu : 0 < u)
    (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ s*M) (hv : ∑ i, G.w i ≤ d) :
    let y := TruePair.Block.act G (b.C s) x
    TruePair.Block.avg G.w (H.H u) (fun i j => (y i - y j)^2) ≤ d * (2*M)^2 * (s*u) := by
  intro y
  have hs' := zero_lt_one.trans_le hs
  have hB := mul_nonneg hs'.le hM
  have hy (i) : |y i| ≤ M := (uniform b hs hB hx i).trans_eq (mul_div_cancel_left₀ _ hs'.ne')
  have hh (i) : G.w i * y i * (y i - TruePair.Block.act G (H.H u) y i) ≤
      G.w i * (M * (2*u*(s*M))) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (G.volume i).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hy i) (displacement b he hs hu hB hx i) (abs_nonneg _) hM
  rw [sum_identity hu]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.sum_mul] at h
  exact (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right hv (by positivity))) zero_le_two).trans_eq (by ring)

theorem power_bound (x A : ℝ) (h : |x| ≤ A) :
    x^128 ≤ A^126 * x^2 := by
  have he : x^126 = |x|^126 := ((show Even 126 by decide).pow_abs x).symm
  calc
    x^128 = x^126 * x^2 := by rw [← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (he.le.trans (pow_le_pow_left₀ (abs_nonneg x) h _))
      (sq_nonneg _)

theorem increments (b : Path G) (he : HeatEquation H) (hs : 1 ≤ s) (hu : 0 < u)
    (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ s*M) (hv : ∑ i, G.w i ≤ d) :
    let y := TruePair.Block.act G (b.C s) x
    TruePair.Block.avg G.w (H.H u) (fun i j => (y i - y j)^128) ≤
      d * (2*M)^128 * (s*u) := by
  intro y
  have hs' := zero_lt_one.trans_le hs
  have hB := mul_nonneg hs'.le hM
  have hy (i) : |y i| ≤ M := (uniform b hs hB hx i).trans_eq (mul_div_cancel_left₀ _ hs'.ne')
  have hm (i j) : |y i - y j| ≤ 2*M := (abs_sub _ _).trans
    ((add_le_add (hy i) (hy j)).trans_eq (two_mul _).symm)
  have hpow : (2*M)^128 = (2*M)^126 * (2*M)^2 := by rw [← pow_add]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (energy b he hs hu hM hx hv)
    (show 0 ≤ (2*M)^126 by positivity)).trans_eq ?_)
  · simp only [TruePair.Block.avg,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm ((2*M)^126)]
    exact mul_le_mul_of_nonneg_left (power_bound _ _ (hm i j))
      (mul_nonneg (mul_nonneg (G.volume i).le (G.volume j).le) (H.nonneg u hu.le i j))
  · rw [hpow]
    ac_rfl

end Smoothing

end Ordered.ScaleEvolution
end
