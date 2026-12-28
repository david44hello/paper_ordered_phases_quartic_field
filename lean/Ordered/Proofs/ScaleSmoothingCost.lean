-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSmoothingSquare
public import Ordered.Proofs.ScaleSmoothingRow

/-! An integrated bound on the scale norm after the second application of the resolvent. -/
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

theorem integrated (b : Path G) (he : HeatEquation H) (hs : 1 ≤ s)
    (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ s*M) (hv : ∑ i, G.w i ≤ d) :
    let y := TruePair.Block.act G (b.C s) x
    H.cost s y ≤ (5*d)*(2*M)^128 := by
  intro y
  have hs' := zero_lt_one.trans_le hs
  have hd := (Finset.sum_nonneg (s := Finset.univ) fun i _ => (G.volume i).le).trans hv
  have hu : ∀ u ∈ Ioc 0 s⁻¹, s*u ≤ √s*√u := by
    intro u hh
    have h0 := mul_pos hs' hh.1
    have h1 := (mul_le_mul_of_nonneg_left hh.2 hs'.le).trans_eq (mul_inv_cancel₀ hs'.ne')
    rw [← sqrt_mul hs'.le]
    exact (le_sqrt h0.le h0.le).mpr (by rw [sq]; exact mul_le_of_le_one_right h0.le h1)
  have h2 : TruePair.Block.avg G.w (H.W s) (fun i j => (y i-y j)^128) ≤
      4*(d*(2*M)^128) := by
    refine H.integrate hs' (fun _ => by simp) ?_
    intro u h
    exact (increments b he hs h.1 hM hx hv).trans
      ((mul_le_mul_of_nonneg_left (hu u h) (by positivity : 0 ≤ d*(2*M)^128)).trans_eq
        (mul_assoc _ _ _).symm)
  have h1 : (∑ i, G.w i * y i^128) ≤ d*(2*M)^128 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (G.volume i).le
    have hy : |y i| ≤ M := (uniform b hs (mul_nonneg hs'.le hM) hx i).trans_eq
      (mul_div_cancel_left₀ _ hs'.ne')
    rw [← (show Even 128 by decide).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  rw [H.exact_cost]
  refine (add_le_add h1 h2).trans_eq ?_
  generalize (2*M)^128 = z
  ring

def multiplier (d : ℝ) := 2 * (5*d)^((1:ℝ)/128)

theorem bounded (b : Path G) (he : HeatEquation H) (hs : 1 ≤ s)
    (hM : 0 ≤ M) (hx : ∀ i, |x i| ≤ s*M) (hv : ∑ i, G.w i ≤ d) :
    H.size s (TruePair.Block.act G (b.C s) x) ≤ multiplier d * M := by
  have hd := (Finset.sum_nonneg (s := Finset.univ) fun i _ => (G.volume i).le).trans hv
  have hs' := zero_lt_one.trans_le hs
  refine (rpow_le_rpow (H.cost_pos hs' _) (integrated b he hs hM hx hv)
    (by positivity : 0 ≤ (1:ℝ)/128)).trans_eq ?_
  rw [mul_rpow (by positivity) (by positivity),← rpow_natCast_mul (by positivity : 0 ≤ 2*M),
    show ((128:ℕ):ℝ) * (1/128:ℝ) = 1 by norm_num,rpow_one,multiplier]
  ring

end Smoothing

end Ordered.ScaleEvolution
end
