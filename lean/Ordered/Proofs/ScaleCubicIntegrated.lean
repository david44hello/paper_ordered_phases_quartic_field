-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicIntegrand
public import Ordered.Proofs.ScaleCubicTrace

/-! Integrate over times below the inverse mass shift. Only the heat-weighted mean of the absolute input is needed for domination. -/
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

variable [IsProbabilityMeasure γ]
variable (W : ∀ n, (G n).I → (G n).I → Ω → ℝ)

def testedLimit {ν : Measure X} (P : ℝ → X × X → ℝ) (q : ℝ) (Z : Ω × X × X → ℝ) (z : Ω × ℝ) :=
  ∫ p, flowLimit P q z.2 p * Z (z.1,p) ∂ν.prod ν

theorem test_limit_meas (hp : HeatLimit G P) (q : ℝ) {Z : Ω × X × X → ℝ} (hm : Measurable Z) :
    Measurable (testedLimit (ν := ν) P q Z) := by
  have hh : Measurable (fun z : (Ω × ℝ) × X × X =>
      flowLimit P q z.1.2 z.2 * Z (z.1.1,z.2)) :=
    ((flowLimit_meas G hp q).comp
      (show Measurable (fun z : (Ω × ℝ) × X × X => (z.2,z.1.2)) by fun_prop)).mul
        (hm.comp (show Measurable (fun z : (Ω × ℝ) × X × X => (z.1.1,z.2)) by fun_prop))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem tested_limit (hp : HeatLimit G P) (hq : 1 ≤ q)
    {Z : Ω × X × X → ℝ} (hz : Strong (γ.prod (ν.prod ν)) 1 (pairField G W) Z)
    {t : ℝ} (ht : 0 < t) :
    Strong γ 1 (fun n z => tested G W hq n (z,t)) (fun z => testedLimit (ν := ν) P q Z (z,t)) := by
  have hv := Moments.pull (flow_converges G hp hq ht) Prod.snd measurable_snd
    (Measure.quasiMeasurePreserving_snd (μ := γ))
  obtain ⟨C,hC⟩ := flow_bound G hp hq ht
  have ht' := hz.weight hv (M := C) (fun n => ae_of_all _ fun z => hC n z.2)
  simp_rw [tested_eq,kernelRate_eq _ _ _ ht.le]
  exact ht'.rows

theorem test_mean (hp : HeatLimit G P) (hq : 1 ≤ q)
    (hz : Along.Mean (γ.prod (ν.prod ν)) (pairField G W)) {K : ℝ}
    (hb : ∀ n t, t ∈ Ioc 0 q⁻¹ → (∫ z, ‖tested G W hq n (z,t)‖ ∂γ) ≤
      K * t^((1:ℝ)/256-1)) :
    Along.Mean γ (integratedTest G W hq) := by
  obtain ⟨Z,hm,hz⟩ := hz
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := q⁻¹)
    (by norm_num : (-1:ℝ) < 1/256-1)).1.const_mul K
  have hu := test_limit_meas G hp q hm
  have h : Strong (γ.prod (volume.restrict (Ioc 0 q⁻¹))) 1
      (tested G W hq) (testedLimit (ν := ν) P q Z) := by
    refine Charts.Heat.integrated_L1 _ _ (fun n => tested_meas G W hq n (hz.meas n)) hu hi ?_
      (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hb n t ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tested_limit G W hp hq hz ht.1
  exact Along.Mean.rows ⟨_,hu,h⟩

end Grid

end Ordered.ScaleEvolution
end
