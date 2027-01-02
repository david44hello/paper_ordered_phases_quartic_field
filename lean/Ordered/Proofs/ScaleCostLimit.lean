-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHeatIntegration
public import Ordered.Proofs.ScaleSampleSequence

/-! Convergence in measure of the scale norm follows from integral convergence of its 128th power. The claim is for the actual white sample at every graph. -/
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
variable (G : ℕ → Grid ν d a b) (F : Realization G)

def integratedRate (q : ℝ) (n : ℕ) (z : Sample G) :=
  ∫ t in Ioc 0 q⁻¹, rate G q n (z,t)

def integratedLimit (q : ℝ) (P : ℝ → X × X → ℝ) (Z : Sample G × X → ℝ) (z : Sample G) :=
  ∫ t in Ioc 0 q⁻¹, limitRate G P Z (z,t)

def normCost (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :=
  ((G n).mesh.concrete hq).heat.cost q (noise G n 0 q z)

theorem cost_identity (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :
    normCost G hq n z = vertex G q n z + q^(-(1:ℝ)/4) * integratedRate G q n z := by
  let D := (G n).mesh.concrete hq
  let y := noise G n 0 q z
  have he := D.heat.weighted (zero_lt_one.trans_le hq)
    (f := fun i j => (y i-y j)^128) (fun _ => by simp)
  change D.heat.cost q y = _
  rw [D.heat.exact_cost,he.2]
  rfl

def limitingCost (q : ℝ) (P : ℝ → X × X → ℝ) (Z : Sample G × X → ℝ) (z : Sample G) :=
  pointLimit G Z z + q^(-(1:ℝ)/4) * integratedLimit G q P Z z

theorem cost_limit {P : ℝ → X × X → ℝ} {Z : Sample G × X → ℝ}
    (hp : HeatLimit G P) (hq : 1 ≤ q) (hm : Measurable Z)
    (hz : Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n 0 q) Z) :
    Strong F.prob.toMeasure 1 (normCost G hq) (limitingCost G q P Z) := by
  have he : Strong F.prob.toMeasure 1 (integratedRate G q) (integratedLimit G q P Z) :=
    (integrated G F hp hq hm hz).rows
  let c := q^(-(1:ℝ)/4)
  have hv := he.weight (Converges.const F.prob.toMeasure c)
    (M := |c|) (fun _ => ae_of_all _ fun _ => le_rfl)
  rw [show normCost G hq = _ from funext fun n => funext (cost_identity G hq n)]
  exact (vertex_limit G F hp hq hz).add hv

theorem cutoff_limit {P : ℝ → X × X → ℝ} (hp : HeatLimit G P) (hq : 1 ≤ q) :
    HasLimit F.prob.toMeasure (cutoffSize G hq) := by
  have h0 := zero_le_one.trans hq
  have ht := in_measure G F hp (le_refl (0:ℝ)) h0
  rw [zero_add] at ht
  obtain ⟨Z,hm,hz⟩ := ht
  have hh := cost_limit G F hp hq hm hz
  let f := limitingCost G q P Z
  have hf : Measurable f := by
    have h1 : Measurable (pointLimit G Z) :=
      (hm.pow_const 128).stronglyMeasurable.integral_prod_right'.measurable
    have h2 : Measurable (integratedLimit G q P Z) :=
      (limitRate_meas G hp hm).stronglyMeasurable.integral_prod_right'.measurable
    exact h1.add (measurable_const.mul h2)
  have hc := hh.conv one_ne_zero
  let c := (1:ℝ)/128
  have he : Continuous (fun a : ℝ => a^c) :=
    Real.continuous_rpow_const (by unfold c; norm_num)
  refine ⟨fun z => f z ^ c,(he.measurable.comp hf),?_⟩
  exact (hc.combine hc (fun a _ => a^c) (he.measurable.comp measurable_fst)
    (ae_of_all _ fun _ => (he.comp continuous_fst).continuousAt)).lim

end Grid

end Ordered.ScaleEvolution
end
