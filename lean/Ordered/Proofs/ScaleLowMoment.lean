-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientUniform

/-! The 128th moment of the low Gaussian field in the heat norm at q. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {d q s t : ℝ}

namespace IncGaussian

omit [Fintype I] in
lemma r_anti (M : Modes (I → ℝ) I) (hs : 0 ≤ s) (hst : s ≤ t) (i : I) :
    M.r t i ≤ M.r s i := by
  unfold Modes.r
  exact inv_anti₀ (add_pos_of_pos_of_nonneg (M.pos i) hs) (add_le_add le_rfl hst)

lemma low_map (M : Modes (I → ℝ) I) (hq : 0 ≤ q) :
    M.low q = (white I).map (noiseMap M.b (M.inc 0 q)) := by
  have h : (white I).map (fun z i => M.inc 0 q i * z i) =
      independentNormal (fun i => M.r 0 i - M.r q i) :=
    white_scale (fun i => M.r 0 i - M.r q i)
      (fun i => sub_nonneg.mpr (r_anti M le_rfl hq i))
  have hm : Measurable (fun z : I → ℝ => fun i => M.inc 0 q i * z i) :=
    Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)
  rw [Modes.low,Modes.normal,← h]
  exact Measure.map_map M.synth.continuous.measurable hm

omit [Fintype I] in
lemma low_le (M : Modes (I → ℝ) I) (hq : 0 ≤ q) (i : I) :
    M.inc 0 q i ^ 2 ≤ (M.rootCoeff q i * Real.sqrt (2*q))^2 := by
  have hi := sub_nonneg.mpr (r_anti M le_rfl hq i)
  rw [Modes.inc,Real.sq_sqrt hi,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*q),
    M.root_scaled hq]
  exact sub_le_sub le_rfl (r_anti M hq (by linarith : q ≤ 2*q) i)

end IncGaussian

namespace Concrete
variable (B : Concrete I d q)

theorem low_moment (he : HeatEquation B.heat) :
    Integrable (fun y => B.heat.size q y ^ 128) (B.M.low q) ∧
    (∫ y, B.heat.size q y ^ 128 ∂B.M.low q) ≤ IncGaussian.K d * q ^ 32 := by
  have hq := zero_lt_one.trans_le B.hq
  have hreg := regular B.path B.a.heat rfl rfl
  have hr := RootEstimate.rows hreg he B.ortho B.massOne rfl
    B.a.heat.sizes.volume B.hq
  have hroot := IncGaussian.root_bound hr B.ortho hq
    (mul_nonneg (by norm_num) hreg.nonneg) B.a.heat.sizes.volume
  have hinc := IncGaussian.cost_mono B.heat B.M hq (IncGaussian.low_le B.M hq.le)
  have hk : normalConstant d ≤ IncGaussian.K d := le_max_left _ _
  have hm := (noiseMap B.M.b (B.M.inc 0 q)).continuous.measurable
  have hc := (B.heat.cost_cont q).measurable
  have hp : (fun y => B.heat.size q y ^ 128) = B.heat.cost q :=
    funext (B.heat.size_pow hq)
  rw [hp,IncGaussian.low_map B.M hq.le,
    integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  exact ⟨(IncGaussian.cost_moment B.heat B.M q (B.M.inc 0 q)).1,
    hinc.trans (hroot.trans (mul_le_mul_of_nonneg_right hk (by positivity)))⟩

end Concrete

end Ordered.ScaleEvolution
end
