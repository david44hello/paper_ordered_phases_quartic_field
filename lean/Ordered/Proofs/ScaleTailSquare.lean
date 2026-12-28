-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailFlow

/-! Use a mass shift by the inverse heat time to bound the square of the truncated kernel at every entry. -/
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
namespace ResolventTail
variable {g : Model I} (b : TruePair.Block.Path g) {p : Heat g}
variable {s t u M : ℝ}

theorem half (p : Heat g) (hs : 1 ≤ s) (hu : 0 < u) (i j : I) :
    2 * value b p (s+u⁻¹) i j u ≤ value b p s i j u := by
  have ht := le_add_of_nonneg_right (inv_pos.mpr hu).le (a := s)
  have hp : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  refine (mul_le_mul_of_nonneg_right hp (pos b p (hs.trans ht) i j hu.le)).trans ?_
  rw [value,← mul_assoc,← exp_add,show 1+ -(1+(s+u⁻¹))*u = -(1+s)*u by field_simp;ring,value]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (exp_pos _).le
  exact mul_le_mul_of_nonneg_left (decreasing b hs ht k j)
    (mul_nonneg (g.volume k).le (p.nonneg _ hu.le i k))

theorem square_bound (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s)
    (hu : u ∈ Ioc 0 s⁻¹) (i j : I) :
    value b p s i j u ^ 2 ≤ 8 * M^2 / u := by
  have hp := zero_lt_one.trans_le hs
  have hu' := hu.1
  have ht := le_add_of_nonneg_right (inv_pos.mpr hu').le (a := s)
  have hb := diff b he hs ht i j hu'.le
  have hq := h.change _ (hs.trans ht) i j
  have ha : value b p s i j u ≤ 2 * (M * √(s+u⁻¹)) := by
    linarith only [hb,hq,b.c_le hs i j,half b p hs hu' i j]
  have hc : s ≤ u⁻¹ := (le_inv_comm₀ hp hu').mpr hu.2
  refine (pow_le_pow_left₀ (pos b p hs i j hu'.le) ha 2).trans ?_
  rw [mul_pow,mul_pow,sq_sqrt (hp.trans_le ht).le,div_eq_mul_inv]
  linear_combination 4*M^2*hc

theorem end_bound (he : HeatEquation p) (h : b.Regular M) (hs : 1 ≤ s) (i j : I) :
    value b p s i j s⁻¹ ^ 3 ≤ (4*M*√s) * b.C s i j ^ 2 := by
  have hp := zero_lt_one.trans_le hs
  have hu := inv_pos.mpr hp
  have hc := square_bound b he h hs ⟨hu,le_rfl⟩ i j
  have hm := h.nonneg
  have ht : value b p s i j s⁻¹ ≤ 4*M*√s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_inv_eq_mul] at hc
    rw [mul_pow,sq_sqrt hp.le]
    linarith only [hc, mul_nonneg (sq_nonneg M) hp.le]
  rw [pow_succ']
  exact mul_le_mul ht (pow_le_pow_left₀ (pos b p hs i j hu.le) (start_bound b he hs i j hu.le) 2)
    (sq_nonneg _) (by positivity)

end ResolventTail

end Ordered.ScaleEvolution
end
