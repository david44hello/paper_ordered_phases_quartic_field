-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScalePressureGrids

/-! Upgrade positive-time operator comparison to heat kernel convergence for unit-density partitions. The comparison splits the semigroup at half time. -/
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

structure OperatorLimit (P : ℝ → Charts.Heat.Kernel X) where
  exactVolume : ∀ n i, (G n).cells.density i = 1
  approx : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ n, ((((G n).cells.embedded t).diff (P t))).Small ν (δ n)

def OperatorLimit.heat {P : ℝ → Charts.Heat.Kernel X} (h : OperatorLimit G P)
    (hm : Measurable (fun x : (X × X) × ℝ => (P x.2).val x.1))
    (hs : ∀ t > 0, ((P t).mix (P t) ν).val = (P (t+t)).val) :
    HeatLimit G (fun t => (P t).val) where
  D := 1
  pos := zero_le_one
  lower n i := by rw [h.exactVolume]; norm_num
  upper n i := by rw [h.exactVolume,Real.sqrt_one]
  densities x := by simp only [h.exactVolume]; exact tendsto_const_nhds
  meas := hm
  heat t ht := by
    obtain ⟨δ,hδ,ha⟩ := h.approx _ (half_pos ht)
    have hv (x : X) : Tendsto (fun n =>
        (G n).cells.density ((G n).cells.site x)) atTop (𝓝 1) := by
      simp only [h.exactVolume]
      exact tendsto_const_nhds
    have he := Cells.kernel_limit (fun n => (G n).cells)
      (fun n => (G n).mesh.valid) (fun n => (G n).mesh.heat)
      (fun n => (G n).mesh.vol) hv (half_pos ht) ha hδ
    rw [hs _ (half_pos ht),add_halves] at he
    exact he.1

end Grid

end Ordered.ScaleEvolution
end
