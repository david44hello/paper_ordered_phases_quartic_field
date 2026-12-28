-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVacuumFactors
public import Ordered.Proofs.ScaleDiagramIntegral

/-! Convergence of the regular diagrams. All factors of a fixed dyadic term are bounded with constants allowed to depend on the term. -/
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

theorem first_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    ScalarLimit (fun n => ((G n).graphAt hq).P) := by
  obtain ⟨hK,hM,hD⟩ := wick_data G hp hc hq
  apply first_diagram G hp (f := fun n => ((G n).graphAt hq).first)
  exact (((Along.Bounded.const ν 3).mul hK).mul (hD.pow 2)).sub (hM.mul hD)

theorem pair_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) (l : ℕ) :
    ScalarLimit (fun n => ((G n).vacuumBlocks hq).pairTerm l) := by
  obtain ⟨hK,_,hB⟩ := bounded_vertices G hp hc hq
  have hQ := bounded_Q G hp hq
  have h₁ := (((hB.first ν).mul (hB.second ν)).mul (bounded_kpow G hp hq 2 l)).neg
  have scale := Along.Bounded.const (ν.prod ν)
  have h₂ := (((scale 12).mul (hK.first ν)).mul (hK.second ν)).mul (hQ.pow 2)
  have h₃ := ((scale 6).mul (bounded_cpow G hp hq 2 l)).sub
    (((scale 4).mul (bounded_c G hp hq l)).mul hQ)
  apply second_diagram G hp (f := fun n => ((G n).vacuumBlocks hq).restPair l)
  exact h₁.sub (h₂.mul (h₃.add ((scale (Scale.atom l)).mul (hQ.pow 2))))

theorem middle_bound (hp : HeatLimit G P) (hq : 1 ≤ q) (l : ℕ) :
    Along.Bounded (ν.prod ν) (edge G fun n => ((G n).vacuumBlocks hq).middle l) := by
  have hQ := bounded_Q G hp hq
  have scale := Along.Bounded.const (ν.prod ν)
  exact ((scale (3/2)).mul ((bounded_cpow G hp hq 2 l).add (bounded_kpow G hp hq 2 l))).sub
    ((scale (Scale.atom l)).mul ((hQ.pow 2).div 2))

theorem triple_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (j : ℕ × ℕ × ℕ) :
    ScalarLimit (fun n => ((G n).vacuumBlocks hq).tripleTerm j) := by
  obtain ⟨hK,_,hB⟩ := bounded_vertices G hp hc hq
  have K₁ := hK.first (ν.prod ν)
  have K₂ := (hK.first ν).second ν
  have K₃ := (hK.second ν).second ν
  have B₁ := hB.first (ν.prod ν)
  have B₂ := (hB.first ν).second ν
  have B₃ := (hB.second ν).second ν
  have scale := Along.Bounded.const (triMeasure ν)
  have X₁ := (bounded_k G hp hq j.1).xy
  have X₂ := (bounded_k G hp hq j.2.1).second ν
  have X₃ := (bounded_k G hp hq j.2.2).zx
  have h₁ := ((((scale (4/3)).mul B₁).mul B₂).mul B₃).mul (X₁.mul (X₂.mul X₃))
  have h₂ := ((((scale 12).mul K₁).mul B₂).mul B₃).mul
    ((bounded_kpow G hp hq 2 j.1).xy.mul
      ((scale (Scale.atom j.2.1)).mul (bounded_kpow G hp hq 2 j.2.2).zx))
  have h₃ := (((((scale 96).mul B₁).mul K₂).mul K₃).mul ((bounded_Q G hp hq).second ν)).mul
    (X₁.mul (((middle_bound G hp hq j.2.1).second ν).mul X₃))
  apply third_diagram G hp (f := fun n =>
    ((G n).vacuumBlocks hq).restTriple j.1 j.2.1 j.2.2)
  exact ((h₁.add h₂).sub h₃).mean

end Grid

end Ordered.ScaleEvolution
end
