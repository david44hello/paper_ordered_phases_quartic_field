-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCenteredPressure
public import Ordered.Proofs.ScaleSingularDiagram

/-! Remove the scale from the subtracted log integral on physical graph sequences. The additive constant at the origin is calculated before invoking convergence of diagrams. -/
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

def subtracted (H : Grid ν d a b) :=
  (H.mesh.concrete (le_refl (1:ℝ))).fullLog - 12 * H.mesh.graph.A₂ + 288 * H.mesh.graph.A₃

theorem vacuum_identity (F : Realization G) (hq : 1 ≤ q) (n : ℕ) :
    let B := (G n).mesh.concrete hq
    (G n).subtracted - (trialLog G F hq n - ((G n).graphAt hq).finitePart) =
      B.fullLog - B.centeredLog := by
  intro B
  have he := trial_log_eq G F hq n
  change B.centeredLog = _ at he
  rw [he,Site.vacuum]
  let g := (G n).graphAt hq
  change B.fullLog - 12 * g.A₂ + 288 * g.A₃ - (trialLog G F hq n - g.finitePart) =
    B.fullLog - (-g.V₀ + trialLog G F hq n)
  rw [g.subtracted_identity]
  ring

theorem subtracted_limit (hp : HeatLimit G P) (hc : Coefficients G) (T : Calculus) :
    ScalarLimit (fun n => (G n).subtracted) := by
  let b₀ := constants d a b
  obtain ⟨err,_,h0,_,h⟩ := Concrete.uniform b₀.d b₀.τ b₀.h b₀.m
    b₀.polynomialCost b₀.smoothingCost
  apply Scale.remove_scale h0
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_gt_atTop
    (16^128 * IncGaussian.K (Physical.allowance a d))] with q h hq hlarge
  have hs := (div_lt_one (zero_lt_one.trans_le hq)).mpr hlarge
  let F := joint G
  obtain ⟨_,hl⟩ := trial_log_limit G F hp hc hq hs
  obtain ⟨_,hv⟩ := finite_part_limit G hp hc hq
  refine ⟨_,_,hl.sub hv,Eventually.of_forall fun n => ?_⟩
  have he := (G n).mesh.actual hq
  have ha := h (G n).I ((G n).mesh.concrete hq) T.P T.brownian (T.rules _) he.criterion
    he.equation ((G n).mesh.estimates hq)
  exact (congrArg abs (vacuum_identity G F hq n)).le.trans ha.2.2.1

end Grid

end Ordered.ScaleEvolution
end
