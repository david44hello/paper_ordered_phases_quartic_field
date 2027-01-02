-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientBound

/-! Volume and heat bounds for the derivative of the local averaged quartic. -/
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
namespace Polynomial

def radius (s m : ℝ) := s^((1:ℝ)/4) * fieldSize s m

theorem radius_eq {s : ℝ} (hs : 0 < s) (m : ℝ) : radius s m = s^((1:ℝ)/4) + m := by
  rw [radius,fieldSize,mul_add,mul_one,← mul_assoc,← rpow_add hs]
  norm_num

theorem root_bound {s m : ℝ} (hs : 1 ≤ s) (hm : 0 ≤ m) :
    1 ≤ radius s m ∧ m ≤ radius s m ∧ √s ≤ radius s m ^ 2 := by
  have hs' := zero_lt_one.trans_le hs
  rw [radius_eq hs' m]
  have h := one_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/4)
  refine ⟨by linarith,by linarith,?_⟩
  rw [sqrt_eq_rpow,show (1:ℝ)/2 = (1/4:ℝ)*((2:ℕ):ℝ) by norm_num,rpow_mul_natCast hs'.le]
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hm) _

theorem weight {g : Scale.Graph I} (b : g.HeatBlocks d) (i : I) :
    |g.b i| ≤ d + 6*d*d := by
  have hd := b.sizes.nonneg
  have hn : 0 ≤ g.D i := sub_nonneg.mpr
    (hasSum_le (fun n => b.le n i i) (b.sumK i i) (b.sumC i i))
  have he : g.b i = g.beta i + 6*g.lam i*g.D i := (sub_add_cancel _ _).symm
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (b.sizes.beta i) ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (b.sizes.lam i) (by norm_num)) (b.qBound i i)
    hn (by positivity)

theorem power {s : ℝ} {g : Model I} (H : Heat g) (hs : 0 < s) (y : I → ℝ) :
    ∑ i, g.w i * y i^128 ≤ H.size s y ^ 128 := by
  rw [H.size_pow hs y,H.exact_cost]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (g.volume i).le (g.volume j).le)
    (H.w_nonneg hs _ _)) (by positivity)

def localC (d : ℝ) := (d+1)*amplitude d (freeConst d) (d+6*d*d)

theorem first_bound (D : Concrete I d q) {s : ℝ} (hs : 1 ≤ s) (y : I → ℝ) :
    Volume.lp D.a.model.w (128/3) (fun i =>
      4*D.a.ref.lam i*(y i^3-3*(D.a.model.C i i - D.path.C s i i)*y i) +
        2*D.a.ref.b i*y i) ≤
      localC d * s^((3:ℝ)/4) * fieldSize s (D.heat.size s y)^3 := by
  have hr := regular D.path D.a.heat rfl rfl
  have hd := D.a.heat.sizes.nonneg
  have hc := hr.nonneg
  have hp := zero_lt_one.trans_le hs
  have hm : 0 ≤ D.heat.size s y := rpow_nonneg (D.heat.cost_pos hp y) _
  let L := radius s (D.heat.size s y)
  obtain ⟨h1,h2,h3⟩ := root_bound hs hm
  have hz := (power D.heat hp y).trans (pow_le_pow_left₀ hm h2 128)
  refine le_trans (cubic D.a.volume hd D.a.heat.sizes.volume
    (show 0 ≤ amplitude d (freeConst d) (d+6*d*d) by unfold amplitude; positivity)
    (zero_le_one.trans h1) hz ?_) ?_
  · intro i
    refine local_bound (h1.trans (le_max_left _ _)) hd hc (by positivity)
      (D.a.heat.sizes.lam i) ?_ (weight D.a.heat i) (le_max_right _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr (D.path.c_le hs i i))]
    exact (hr.change s hs i i).trans (mul_le_mul_of_nonneg_left
      (h3.trans (pow_le_pow_left₀ (zero_le_one.trans h1) (le_max_left _ _) _)) hc)
  · rw [radius,mul_pow,← rpow_mul_natCast hp.le,
      show (1:ℝ)/4 * ((3:ℕ):ℝ) = 3/4 by norm_num,localC]
    exact le_of_eq (mul_assoc _ _ _).symm

end Polynomial

end Ordered.ScaleEvolution
end
