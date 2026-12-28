-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSixRow

/-! Pointwise differentiation of the averaged cubic and the mixed volume estimate of the first Hessian. -/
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

theorem p_formula (hs : 1 ≤ s) (x : I → ℝ) :
    B.M.siteGrad (P B) s x = localOne B s x :=
  funext (derivative_cubic B.M B.a.ref B.a.volume B.ortho (zero_le_one.trans hs) x)

theorem hess_eq (hs : 1 ≤ s) (x w : I → ℝ) :
    B.M.second (P B) s x w = localTwo B s x * w := by
  have h : Test (P B) := (Action.sites B.a.ref).testP B.M (white_standard I)
  have hd := B.M.along h s x w
  simp_rw [p_formula B hs] at hd
  apply hd.unique
  refine hasDerivAt_pi.mpr fun i => ?_
  have hu : HasDerivAt (fun t : ℝ => x i + t * w i) (w i) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (w i)).const_add (x i))
  have hq := ((current B s).deriv₁_deriv i _).comp (0:ℝ) hu
  simpa only [zero_mul,add_zero] using! hq

theorem hess_p (hs : 1 ≤ s) (x w : I → ℝ) :
    Volume.lp B.a.ref.w (128/7) (B.M.second (P B) s x w) ≤
      secondFactor d * size B s x ^ 2 * Volume.lp B.a.ref.w (128/5) w := by
  rw [hess_eq B hs]
  exact (Volume.holder (p := 128/2) (q := 128/5) (r := 128/7) B.a.volume
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (localTwo B s x) w).trans
      (mul_le_mul_of_nonneg_right (second_estimate B hs x) (Volume.nonneg B.a.volume _ _))

theorem smoothed_eq (f : Params (I → ℝ) I → ℝ) (s : ℝ) (x : I → ℝ) :
    B.M.smoothed f s x =
      TruePair.Block.act B.a.model (B.path.sqC s) (B.M.siteGrad f s x) :=
  Modes.smoothing (g := B.a.model) B.ortho s (B.M.grad f (x,B.M.amp s))

theorem smoothed_r (he : HeatEquation B.heat) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/5) (B.M.smoothed (R B) s x) ≤
      (1/s) * ((1/s) * (boundR d * Real.log (2*s) * (size B s x^5/s))) := by
  have hp := zero_lt_one.trans_le hs
  have ht : (1:ℝ) ≤ 128/5 := by norm_num
  have hw : B.M.smoothed (R B) s x = one B s (one B s (rField B s x)) := by
    unfold R
    rw [smoothed_eq,gradient_row B.a.ref B.M hp.le x B.a.volume B.ortho,Path.sqC,
      Smoothing.compose]
    funext i
    simp only [one,convolve,TruePair.Block.act,smear,rField,current,mul_assoc,Reference.Data.model]
  rw [hw]
  exact (one_norm B hs ht _).trans (mul_le_mul_of_nonneg_left
    ((one_norm B hs ht _).trans (mul_le_mul_of_nonneg_left (row_estimate B he hs x)
      (by positivity))) (by positivity))

end Site

end Ordered.ScaleEvolution
end
