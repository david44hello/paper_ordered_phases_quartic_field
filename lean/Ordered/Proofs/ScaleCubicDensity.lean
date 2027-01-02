-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicCut

/-! The density from differentiating a cube converges at every fixed positive heat time. Its continuum limit is measurable jointly in heat time and the endpoints. -/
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

variable {P : ℝ → X × X → ℝ}

def flowKernel (s t : ℝ) (n : ℕ) (z : X × X) :=
  3 * (truncated G s t n z)^2 * (exp (-(1+s)*t) * volumeHeat G n t z)

def flowLimit (P : ℝ → X × X → ℝ) (s t : ℝ) (z : X × X) :=
  3 * (continuumTail P s t z)^2 * (exp (-(1+s)*t) * P t z)

theorem tail_meas (hp : HeatLimit G P) (s : ℝ) :
    Measurable (fun z : (X × X) × ℝ => continuumTail P s z.2 z.1) := by
  let f := fun z : ((X × X) × ℝ) × ℝ =>
    if z.1.2 < z.2 then exp (-1*z.2) * (exp (-s*z.2) * P z.2 z.1.1) else 0
  have hm : Measurable f := by
    have hP : Measurable (fun z : ((X × X) × ℝ) × ℝ => P z.2 z.1.1) :=
      hp.meas.comp (show Measurable (fun z : ((X × X) × ℝ) × ℝ => (z.1.1,z.2)) by fun_prop)
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) hP)) measurable_const
  have he (z : (X × X) × ℝ) : continuumTail P s z.2 z.1 = ∫ t, f (z,t) := by
    rw [continuumTail,Heat.resolventCut,← integral_indicator measurableSet_Ioi]
    rfl
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem flowLimit_meas (hp : HeatLimit G P) (s : ℝ) :
    Measurable (fun z : (X × X) × ℝ => flowLimit P s z.2 z.1) :=
  (measurable_const.mul ((tail_meas G hp s).pow_const 2)).mul
    (Measurable.mul (by fun_prop) hp.meas)

theorem flow_converges (hp : HeatLimit G P) (hs : 1 ≤ s) {t : ℝ} (ht : 0 < t) :
    Converges (ν.prod ν) (flowKernel G s t) (flowLimit P s t) := by
  have hc := (tail_limit G hp (zero_le_one.trans hs) ht.le).conv one_ne_zero
  exact ((Converges.const (ν.prod ν) 3).mul hc.sq).mul
    ((Converges.const (ν.prod ν) (exp (-(1+s)*t))).mul (hp.volume_conv ht))

def timeCap (a s t : ℝ) := a * (1/(1+s) + 2 * (√t)⁻¹)

theorem tail_bound (hs : 1 ≤ s) {t : ℝ} (ht : 0 < t) (n : ℕ) (z : X × X) :
    |truncated G s t n z| ≤ timeCap a s t := by
  unfold truncated tailKernel
  rw [abs_of_nonneg (Thermal.tailResolvent_nonneg (G n).mesh.heat ht.le _ _)]
  exact Thermal.tailResolvent_le_heat (G n).mesh.heat (by linarith : 1 ≤ 1+s) ht _ _

theorem flow_bound (hp : HeatLimit G P) (hs : 1 ≤ s) {t : ℝ} (ht : 0 < t) :
    ∃ C, ∀ n z, |flowKernel G s t n z| ≤ C := by
  refine ⟨3 * (timeCap a s t)^2 *
    (exp (-(1+s)*t) * (hp.D^2 * hp.D^2 * (a*(1+t^(-(3:ℝ)/2))))),fun n z => ?_⟩
  rw [flowKernel,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (exp_pos _),
    abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (tail_bound G hs ht n z) 2) (by norm_num)) (mul_le_mul_of_nonneg_left (hp.volume_bound ht n z)
      (exp_pos _).le) (by positivity) (by positivity)

end Grid

end Ordered.ScaleEvolution
end
