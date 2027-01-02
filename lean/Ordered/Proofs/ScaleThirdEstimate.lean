-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleForceAverage
public import Ordered.Proofs.ScaleGradientThirdInput

/-! Integrate the source over the remaining scales and supply the estimate for S from the free Gaussian cost. -/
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

def costS (d K : ℝ) := costAverage d K * TailLog.K

theorem costS_nonneg {K : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) : 0 ≤ costS d K :=
  mul_nonneg (mul_nonneg (forceCost_nn hd) (MomentShift.C_nonneg hK)) TailLog.K_nonneg

theorem third_gradient {K : ℝ} (he : HeatEquation B.heat) (hK : 0 ≤ K)
    (hm : IncrementMoment B K) (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/7) (B.M.siteGrad (S B) s x) ≤
      costS d K * s ^ (-(1:ℝ)/4 + 9/(2*128)) * Real.log (2*s) *
        fieldSize s (B.heat.size s x)^7 := by
  have hp := zero_lt_one.trans_le hs
  have hc : 0 ≤ costAverage d K :=
    mul_nonneg (forceCost_nn B.a.heat.sizes.nonneg) (MomentShift.C_nonneg hK)
  have hn := zero_le_one.trans (MomentShift.field_one B hp x)
  obtain ⟨hi,hb⟩ := TailLog.bound hs
  let c := costAverage d K * fieldSize s (B.heat.size s x)^7
  have hy : Integrable (averageForce B s x) (volume.restrict (Ioi s)) :=
    force_integrableOn B hp x
  rw [duhamel B hp x,Volume.neg_eq]
  refine (Volume.integral_bound B.a.volume hy (hi.const_mul c) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact average_bound B he hK hm hs ht x
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
    unfold c costS TailLog.a
    ring

theorem third_input {K : ℝ} (he : HeatEquation B.heat) (hK : 0 ≤ K)
    (hm : IncrementMoment B K) : B.Third (costS d K) :=
  ⟨costS_nonneg B.a.heat.sizes.nonneg hK,
    fun _ ht => third_gradient B he hK hm (B.hq.trans ht)⟩

end Site

end Ordered.ScaleEvolution
end
