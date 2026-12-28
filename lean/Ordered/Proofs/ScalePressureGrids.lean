-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSubtractedPressure
public import Ordered.Proofs.ScaleSeparateGrids

/-! Two physical graph approximations with the same unweighted limits have a common limit of the subtracted pressure. -/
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

structure Free (P : ℝ → X × X → ℝ) (lam m : X → ℝ) where
  heat : HeatLimit G P
  coupling : Converges ν (quartic G) lam
  residual : Converges ν (mass G) m

variable {G} {H : ℕ → Grid ν d a b} {lam m : X → ℝ}

def emptyTests (H : Grid ν d a b) : Tested ν d a b 0 := ⟨H,Fin.elim0⟩

def both (G H : ℕ → Grid ν d a b) (n : ℕ) :=
  (Alternate.combine (emptyTests ∘ G) (emptyTests ∘ H) n).graph

theorem common_pressure (hG : Free G P lam m) (hH : Free H P lam m)
    (hl : Measurable lam) (hm : Measurable m) (T : Calculus) :
    ∃ z, Tendsto (fun n => (G n).subtracted) atTop (𝓝 z) ∧
      Tendsto (fun n => (H n).subtracted) atTop (𝓝 z) := by
  let U := emptyTests ∘ G
  let W := emptyTests ∘ H
  let hp : HeatLimit (both G H) P :=
    Tested.alternateHeat (U := U) (W := W) hG.heat hH.heat
  let hc : Coefficients (both G H) :=
    ⟨lam,m,hl,hm,Alternate.measured (A := U) (B := W)
      (fun Q x => Q.graph.mesh.k (Q.graph.cells.site x)) hG.coupling hH.coupling,
      Alternate.measured (A := U) (B := W)
        (fun Q x => Q.graph.mesh.residual (Q.graph.cells.site x)/2) hG.residual hH.residual⟩
  obtain ⟨z,hz⟩ := subtracted_limit _ hp hc T
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  refine ⟨z,(hz.comp he).congr' (Eventually.of_forall fun n => ?_),
    (hz.comp ho).congr' (Eventually.of_forall fun n => ?_)⟩
  · simp only [Function.comp_apply,both,Alternate.even,emptyTests]
  · simp only [Function.comp_apply,both,Alternate.odd,emptyTests]

end Grid

end Ordered.ScaleEvolution
end
