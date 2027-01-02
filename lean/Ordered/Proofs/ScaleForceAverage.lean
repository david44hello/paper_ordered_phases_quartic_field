-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVectorIntegral
public import Ordered.Proofs.ScaleVolumeIntegral
public import Ordered.Proofs.ScaleIncSize
public import Ordered.Proofs.ScaleForceBound

/-! Estimate the Gaussian average using the cost of the increment. All spatial norms use the graph volumes. -/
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

def shifted (s t : ℝ) (z : I → ℝ) := B.M.translate s 0 t z

lemma shifted_meas (s t : ℝ) : Measurable (shifted B s t) := by
  unfold shifted Modes.translate shift
  fun_prop

lemma translated (s t : ℝ) (x z : I → ℝ) :
    B.M.translate s x t z = x + shifted B s t z := by
  simp [shifted,Modes.translate,shift]

def IncrementMoment (K : ℝ) : Prop :=
  ∀ s t : ℝ, 1 ≤ s → s < t →
    Integrable (fun z => B.heat.cost t (shifted B s t z)) (white I) ∧
    (∫ z, B.heat.cost t (shifted B s t z) ∂white I) ≤ K*t^32

def averageForce (s : ℝ) (x : I → ℝ) (t : ℝ) :=
  ∫ z, force B t (B.M.translate s x t z) ∂white I

def costAverage (d K : ℝ) := forceCost d * MomentShift.C K

theorem average_bound {t K : ℝ} (he : HeatEquation B.heat) (hK : 0 ≤ K)
    (hm : IncrementMoment B K) (hs : 1 ≤ s) (ht : s < t) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/7) (averageForce B s x t) ≤
      costAverage d K * fieldSize s (B.heat.size s x)^7 * TailLog.f t := by
  have ht' := hs.trans ht.le
  have hf : 0 ≤ TailLog.f t :=
    mul_nonneg (rpow_nonneg (zero_le_one.trans ht') _) (log_nonneg (by linarith))
  have hd := forceCost_nn B.a.heat.sizes.nonneg
  obtain ⟨hi,hb⟩ := hm s t hs ht
  obtain ⟨hint,hl⟩ := MomentShift.estimate B hs ht.le hK x (white I) (shifted B s t)
    (shifted_meas B s t) hi hb
  refine (Volume.integral_bound B.a.volume (force_integrable B s t x)
    (hint.const_mul (forceCost d * TailLog.f t)) ?_).trans ?_
  · refine ae_of_all _ fun z => ?_
    rw [translated]
    exact source_estimate B he ht' (x+shifted B s t z)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hl (mul_nonneg hd hf)).trans_eq (by unfold costAverage; ring)

end Site

end Ordered.ScaleEvolution
end
