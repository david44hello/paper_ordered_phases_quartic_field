-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! The seventh field moment after a measurable increment, controlled by its normalized 128th moment. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω : Type} [MeasurableSpace Ω]
  {d q s t K : ℝ}

open Real
namespace MomentShift

def C (K : ℝ) := (2:ℝ)^7 * (1+K)

theorem C_nonneg (hK : 0 ≤ K) : 0 ≤ C K := by
  unfold C
  positivity

lemma seventh {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    (a+b)^7 ≤ C (b^128) * a^7 := by
  have ha' := zero_le_one.trans ha
  have hh : a+b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  refine (pow_le_pow_left₀ (add_nonneg ha' hb) hh 7).trans ?_
  rw [mul_pow,C,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    exact le_mul_of_one_le_left (pow_nonneg ha' 7)
      (le_add_of_nonneg_right (pow_nonneg hb 128))
  · rw [max_eq_right h]
    have hp : b^7 ≤ 1+b^128 :=
      (pow_le_pow_right₀ (ha.trans h) (by decide : 7 ≤ 128)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact hp.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha))

lemma average (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (ht : 0 < t) (hi : Integrable Z μ) (hb : (∫ ω, Z ω ∂μ) ≤ K*t^32) :
    Integrable (fun ω => C (Z ω / t^32)) μ ∧
      (∫ ω, C (Z ω / t^32) ∂μ) ≤ C K := by
  have h1 : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have hz := hi.div_const (t^32)
  unfold C
  refine ⟨(h1.add hz).const_mul _,?_⟩
  rw [integral_const_mul,integral_add h1 hz,integral_const,probReal_univ,
    one_smul,integral_div]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((div_le_iff₀ (by positivity : 0 < t^32)).mpr hb)) (by positivity)

variable (B : Concrete I d q)

lemma field_one (hs : 0 < s) (x : I → ℝ) :
    1 ≤ fieldSize s (B.heat.size s x) := by
  rw [fieldSize,← B.heat.norm_J hs]
  exact le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hs.le _) (norm_nonneg _))

lemma shift (hs : 1 ≤ s) (hst : s ≤ t) (x y : I → ℝ) :
    fieldSize t (B.heat.size t (x+y)) ≤
      fieldSize s (B.heat.size s x) + t^(-(1:ℝ)/4) * B.heat.size t y := by
  have hs' := zero_lt_one.trans_le hs
  have ht := hs'.trans_le hst
  have hw : t^(-(1:ℝ)/4) ≤ s^(-(1:ℝ)/4) :=
    rpow_le_rpow_of_nonpos hs' hst (by norm_num)
  have hx := mul_le_mul hw (B.heat.decreasingNorm s t hs hst x)
    (norm_nonneg _) (rpow_nonneg hs'.le _)
  have hh := mul_le_mul_of_nonneg_left
    (norm_add_le (B.heat.J t x) (B.heat.J t y)) (rpow_nonneg ht.le (-(1:ℝ)/4))
  rw [mul_add] at hh
  unfold fieldSize
  rw [← B.heat.norm_J ht (x+y),← B.heat.norm_J hs' x,← B.heat.norm_J ht y,
    map_add,add_assoc]
  exact add_le_add le_rfl (hh.trans (add_le_add hx le_rfl))

lemma normalized (ht : 0 < t) (y : I → ℝ) :
    (t^(-(1:ℝ)/4) * B.heat.size t y)^128 = B.heat.cost t y / t^32 := by
  rw [mul_pow,B.heat.size_pow ht,← rpow_mul_natCast ht.le,
    show -(1:ℝ)/4 * ((128:ℕ):ℝ) = -((32:ℕ):ℝ) by norm_num,
    rpow_neg ht.le,rpow_natCast,div_eq_mul_inv,mul_comm]

theorem pointwise (hs : 1 ≤ s) (hst : s ≤ t) (x y : I → ℝ) :
    fieldSize t (B.heat.size t (x+y))^7 ≤
      C (B.heat.cost t y / t^32) * fieldSize s (B.heat.size s x)^7 := by
  have ht := zero_lt_one.trans_le (hs.trans hst)
  have hy : 0 ≤ t^(-(1:ℝ)/4) * B.heat.size t y :=
    mul_nonneg (rpow_nonneg ht.le _) (rpow_nonneg (B.heat.cost_pos ht y) _)
  have hh := seventh (field_one B (zero_lt_one.trans_le hs) x) hy
  rw [normalized B ht y] at hh
  exact (pow_le_pow_left₀ (zero_le_one.trans (field_one B ht (x+y)))
    (shift B hs hst x y) 7).trans hh

lemma field_cont (ht : 0 < t) :
    Continuous (fun y : I → ℝ => fieldSize t (B.heat.size t y)) := by
  simp_rw [← B.heat.norm_J ht]
  unfold fieldSize
  exact continuous_const.add (continuous_const.mul (B.heat.J t).continuous.norm)

theorem estimate (hs : 1 ≤ s) (hst : s ≤ t) (hK : 0 ≤ K) (x : I → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → I → ℝ) (hY : Measurable Y)
    (hi : Integrable (fun ω => B.heat.cost t (Y ω)) μ)
    (hb : (∫ ω, B.heat.cost t (Y ω) ∂μ) ≤ K*t^32) :
    Integrable (fun ω => fieldSize t (B.heat.size t (x+Y ω))^7) μ ∧
      (∫ ω, fieldSize t (B.heat.size t (x+Y ω))^7 ∂μ) ≤
        C K * fieldSize s (B.heat.size s x)^7 := by
  have hs' := zero_lt_one.trans_le hs
  have ht := hs'.trans_le hst
  obtain ⟨hj,he⟩ := average μ ht hi hb
  have hxy : Measurable (fun ω => x+Y ω) := measurable_const.add hY
  have hm : Measurable (fun ω => fieldSize t (B.heat.size t (x+Y ω))^7) :=
    ((field_cont B ht).pow 7).measurable.comp hxy
  have hu : Integrable (fun ω => C (B.heat.cost t (Y ω) / t^32) *
      fieldSize s (B.heat.size s x)^7) μ := hj.mul_const _
  have hle (ω : Ω) := pointwise B hs hst x (Y ω)
  have hf : Integrable (fun ω => fieldSize t (B.heat.size t (x+Y ω))^7) μ := by
    refine hu.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (field_one B ht (x+Y ω))) 7)]
    exact hle ω
  refine ⟨hf,(integral_mono hf hu hle).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul he le_rfl (pow_nonneg (zero_le_one.trans (field_one B hs' x)) 7)
    (C_nonneg hK)

end MomentShift

end Ordered.ScaleEvolution
end
