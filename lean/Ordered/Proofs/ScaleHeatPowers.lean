-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHeatSamples

/-! Convergence of the local power and of the weighted increments at every fixed positive heat time. -/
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

def vertex (q : ℝ) (n : ℕ) (z : Sample G) :=
  ∑ i, (G n).mesh.G.w i * (noise G n 0 q z i)^128

def pointLimit (Z : Sample G × X → ℝ) (z : Sample G) := ∫ x, Z (z,x)^128 ∂ν

def jumpLimit (P : ℝ → X × X → ℝ) (Z : Sample G × X → ℝ) (t : ℝ) (z : Sample G) :=
  ∫ p, P t p * (diffOf G Z (z,p))^128 ∂ν.prod ν

variable {P : ℝ → X × X → ℝ} {Z : Sample G × X → ℝ}

theorem vertex_limit (hp : HeatLimit G P) (hq : 1 ≤ q)
    (hz : Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n 0 q) Z) :
    Strong F.prob.toMeasure 1 (vertex G q) (pointLimit G Z) := by
  have hd := Moments.pull hp.density_conv Prod.snd measurable_snd
    (Measure.quasiMeasurePreserving_snd (μ := F.prob.toMeasure))
  have hu := (site_converges G F hq hz 128).weight hd
    (M := hp.D^2) (fun n => ae_of_all _ fun z => hp.density_le n z.2)
  simp only [one_mul] at hu
  have h := hu.rows
  have he : (fun n z => ∫ x, density G n x * rawField G n 0 q (z,x)^128 ∂ν) = vertex G q := by
    funext n z
    exact (G n).cells.sum_eq (fun i => noise G n 0 q z i ^ 128)
  rw [← he]
  exact h

theorem jump_limit (hp : HeatLimit G P) (hq : 1 ≤ q)
    (hz : Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n 0 q) Z)
    {t : ℝ} (ht : 0 < t) :
    Strong F.prob.toMeasure 1 (fun n => weightedJump G n q t) (jumpLimit G P Z t) := by
  have hd := Moments.pull (hp.volume_conv ht) Prod.snd measurable_snd
    (Measure.quasiMeasurePreserving_snd (μ := F.prob.toMeasure))
  have hu := (diff_converges G F hq hz 128).weight hd
    (M := hp.D^2 * hp.D^2 * (a * (1 + t^(-(3:ℝ)/2))))
    (fun n => ae_of_all _ fun z => hp.volume_bound ht n z.2)
  have he : (fun n => weightedJump G n q t) =
      fun n z => ∫ p, volumeHeat G n t p * diff G n q (z,p)^128 ∂ν.prod ν :=
    funext fun n => funext fun z => (heat_sum G n t (noise G n 0 q z)).symm
  rw [he]
  exact hu.rows

end Grid

end Ordered.ScaleEvolution
end
