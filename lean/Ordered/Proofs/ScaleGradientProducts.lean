-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientRows

/-! Hölder and the two symmetric convolution estimates control the differentiated products of local polynomials. -/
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
namespace Site
variable {s : ℝ} (B : Concrete I d q)

theorem second_nonneg (hd : 0 ≤ d) : 0 ≤ secondFactor d := by
  unfold secondFactor secondCost freeConst Scale.Graph.sliceBound
  positivity

theorem first_nonneg (hd : 0 ≤ d) : 0 ≤ Polynomial.localC d := by
  unfold Polynomial.localC Polynomial.amplitude freeConst Scale.Graph.sliceBound
  positivity

def costOne (d : ℝ) := secondFactor d * Polynomial.localC d
def costTwo (d : ℝ) := (d+1)*12*d*freeConst d*secondFactor d

theorem product_one (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/5) (productOne B s x) ≤ costOne d * (size B s x ^ 5 / s) := by
  have hd := B.a.heat.sizes.nonneg
  have hn := second_nonneg hd
  have hp := zero_lt_one.trans_le hs
  have hh := Volume.holder (p := 128/2) (q := 128/3) (r := 128/5) B.a.volume
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (localTwo B s x) (one B s (localOne B s x))
  have h1 := (one_norm B hs (by norm_num : (1:ℝ) ≤ 128/3) (localOne B s x)).trans
    (mul_le_mul_of_nonneg_left (cubic_estimate B hs x) (by positivity : 0 ≤ 1/s))
  exact hh.trans ((mul_le_mul (second_estimate B hs x) h1 (Volume.nonneg B.a.volume _ _)
    (by positivity)).trans_eq (by unfold costOne; ring))

theorem product_two (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/5) (productTwo B s x) ≤ costTwo d * (size B s x ^ 3 / √s) := by
  have hd := B.a.heat.sizes.nonneg
  have hc := (regular B.path B.a.heat rfl rfl).nonneg
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have hh := Volume.holder (p := 128) (q := 128/2) (r := 128/3) B.a.volume
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (localThree B x) (two B s (localTwo B s x))
  have h1 := (three_norm B (by norm_num : (0:ℝ)<128) x).trans
    (mul_le_mul_of_nonneg_left (linear_estimate B hs x) (by positivity : 0 ≤ 12*d))
  have h2 := (two_norm B hs (by norm_num : (1:ℝ) ≤ 128/2) (localTwo B s x)).trans
    (mul_le_mul_of_nonneg_left (second_estimate B hs x) (by positivity : 0 ≤ freeConst d / √s))
  have h3 := hh.trans (mul_le_mul h1 h2 (Volume.nonneg B.a.volume _ _) (by positivity))
  exact (Volume.embedding B.a.volume B.a.heat.sizes.volume (by norm_num : (1:ℝ) ≤ 128/5)
    (by norm_num : (128:ℝ)/5 ≤ 128/3) (productTwo B s x)).trans
      ((mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ d+1)).trans_eq
        (by unfold costTwo; ring))

theorem fifth {L : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L) (hsq : √s ≤ L^2) :
    L ≤ L^3 / √s ∧ L^3 / √s ≤ L^5 / s := by
  have hp := zero_lt_one.trans_le hs
  constructor
  · rw [le_div_iff₀ (sqrt_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left hsq hL).trans_eq (by ring)
  · rw [div_le_div_iff₀ (sqrt_pos.mpr hp) hp,← sq_sqrt hp.le,sqrt_sq (sqrt_nonneg _)]
    linear_combination L^3*√s*hsq

end Site

end Ordered.ScaleEvolution
end
