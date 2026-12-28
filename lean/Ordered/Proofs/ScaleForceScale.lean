-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHessianR
public import Ordered.Proofs.ScaleHessianP

/-! Control the smoothed first derivative and the two Hessian terms by a common scale power. -/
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

def rho := (9:ℝ)/(2*128)
def smoothP (d : ℝ) :=
  Smoothing.constant d (freeConst d) (128/3) * Polynomial.localC d + 1

theorem smoothP_pos (hd : 0 ≤ d) : 0 < smoothP d := by
  have hs := Smoothing.constant_nonneg (p := 128/3) hd
    (show 0 ≤ freeConst d by unfold freeConst Scale.Graph.sliceBound; positivity)
  have hl := first_nonneg hd
  unfold smoothP
  positivity

theorem smoothed_p (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    B.heat.size s (B.M.smoothed (P B) s x) ≤
      smoothP d * s^((-2:ℝ)+rho) * size B s x^3 := by
  have hd := B.a.heat.sizes.nonneg
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have h := regular B.path B.a.heat rfl rfl
  have hc := Smoothing.constant_nonneg (p := 128/3) hd h.nonneg
  rw [smoothed_eq,p_formula B hs]
  have hv := Smoothing.estimate B.path he h hs (by norm_num : (2:ℝ) ≤ 128/3)
    B.a.heat.sizes.volume (localOne B s x)
  rw [show (3:ℝ)/(2*(128/3)) = rho by unfold rho; norm_num] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left (cubic_estimate B hs x) (by positivity)).trans ?_)
  unfold smoothP
  linarith only [show 0 ≤ s^((-2:ℝ)+rho)*size B s x^3 by positivity]

def costP (d : ℝ) := secondFactor d * boundR d
def costR (d : ℝ) := (d+1) * secondR d * smoothP d
def forceCost (d : ℝ) := costP d + costR d

theorem costP_nn (hd : 0 ≤ d) : 0 ≤ costP d :=
  mul_nonneg (second_nonneg hd) (boundR_nonneg hd)

theorem forceCost_nn (hd : 0 ≤ d) : 0 ≤ forceCost d := by
  have hp := costP_nn hd
  have hr := boundR_nonneg hd
  have hs := smoothP_pos hd
  unfold forceCost costR secondR
  positivity

def common (s L : ℝ) := s^((-3:ℝ)+rho)*Real.log (2*s)*L^7

theorem p_term (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/7) (B.M.second (P B) s x (B.M.smoothed (R B) s x)) ≤
      costP d * common s (size B s x) := by
  have hd := B.a.heat.sizes.nonneg
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have hn := log_nonneg (by linarith : 1 ≤ 2*s)
  have hc := second_nonneg hd
  have ha := costP_nn hd
  have hk : 1 ≤ s^rho := one_le_rpow hs (by unfold rho; norm_num)
  refine (hess_p B hs x _).trans ((mul_le_mul_of_nonneg_left
    (smoothed_r B he hs x) (by positivity)).trans ?_)
  rw [common,rpow_add hp,rpow_neg hp.le,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) hn)
      (by positivity)) ha)
  unfold costP
  exact le_of_eq (by ring)

theorem r_term (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/7) (B.M.second (R B) s x (B.M.smoothed (P B) s x)) ≤
      costR d * common s (size B s x) := by
  have hd := B.a.heat.sizes.nonneg
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have hc := smoothP_pos hd
  have hv := hess_r B he hs x _ (by positivity : 0 < smoothP d * s^((-2:ℝ)+rho)*size B s x^3)
    (smoothed_p B he hs x)
  refine (Volume.embedding B.a.volume B.a.heat.sizes.volume (by norm_num : (1:ℝ) ≤ 128/7)
    (by norm_num : (128:ℝ)/7 ≤ 128/5) _).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
  rw [common,show (-3:ℝ)+rho = -2+rho-1 by ring,rpow_sub hp,rpow_one,costR]
  ring

end Site

end Ordered.ScaleEvolution
end
