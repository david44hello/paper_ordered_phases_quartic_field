-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleThirdLimit
public import Ordered.Proofs.ScaleVacuumValue

/-! The cutoff partition integral converges after subtraction of its value at the origin, with a strictly positive limit. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b)

open Along
variable {P : ℝ → X × X → ℝ}

variable (F : Realization G)

lemma centered_input (hq : 1 ≤ q) (n : ℕ) :
    CoupledInput F.prob.toMeasure q (Concrete.centerCost (Physical.allowance a d) q)
      (IncGaussian.K (Physical.allowance a d)) (cutoffSize G hq n) (centered G hq n) := by
  let B := (G n).mesh.concrete hq
  have he := ((G n).mesh.actual hq).equation
  have hm := B.low_moment he
  have hi : Measurable (fun y => B.heat.size q y ^ 128) := by
    simp_rw [B.heat.size_pow (zero_lt_one.trans_le hq)]
    exact (B.heat.cost_cont q).measurable
  rw [← low_law G F n hq,integrable_map_measure hi.aestronglyMeasurable
    (noise_meas G n 0 q).aemeasurable,integral_map (noise_meas G n 0 q).aemeasurable
      hi.aestronglyMeasurable] at hm
  exact ⟨measurable_size G hq n,measurable_center G hq n,
    fun z => B.center_bound he (noise G n 0 q z),hm.1,hm.2⟩

def trialLog (hq : 1 ≤ q) (n : ℕ) :=
  Real.log (Scale.partition F.prob.toMeasure q (cutoffSize G hq n) (centered G hq n))

theorem trial_log_limit (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hs : 16^128 * IncGaussian.K (Physical.allowance a d) / q < 1) :
    ∃ b, Tendsto (trialLog G F hq) atTop (𝓝 b) := by
  obtain ⟨_,_,hm⟩ := cutoff_limit G F hp hq
  obtain ⟨_,_,hv⟩ := centered_limit G F hp hc hq (r_limit G F hp hc hq).hasLimit
    (s_limit G F hp hc hq).hasLimit
  exact ⟨_,(Scale.centered_log_tendsto hq hs (centered_input G F hq) hm hv).2⟩

theorem trial_log_eq (hq : 1 ≤ q) (n : ℕ) :
    let B := (G n).mesh.concrete hq
    B.centeredLog = -B.potential 0 + trialLog G F hq n := by
  intro B
  have hs : Continuous (fun x => B.heat.size q x) := by
    simp_rw [← B.heat.norm_J (zero_lt_one.trans_le hq)]
    exact (B.heat.J q).continuous.norm
  have hv : Continuous B.potential :=
    ((Action.sites B.a.ref).testV B.M (white_standard _)).smooth.continuous.comp
      (continuous_id.prodMk (continuous_const (y := B.M.amp q)))
  have hm : Measurable (fun y => Scale.density q (B.heat.size q y)
      (B.potential y - B.potential 0)) :=
    (Scale.continuous_density q).measurable.comp (hs.measurable.prodMk
      (hv.measurable.sub measurable_const))
  unfold Concrete.centeredLog Scale.partition
  erw [← low_law G F n hq,integral_map (noise_meas G n 0 q).aemeasurable hm.aestronglyMeasurable]
  rfl

end Grid

end Ordered.ScaleEvolution
end
