-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRegularDiagram

/-! Fixed terms in the singular subtractions. The untruncated increments inside the mixed diagram enter through a strong L² limit on triples. -/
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

theorem square_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (j : ℕ × ℕ × ℕ) :
    ScalarLimit (fun n => ((G n).vacuumBlocks hq).square.term j.1 j.2.1 j.2.2) := by
  have hK := (bounded_vertices G hp hc hq).1
  have K₁ := hK.first (ν.prod ν)
  have K₂ := (hK.first ν).second ν
  have K₃ := (hK.second ν).second ν
  have C := ((bounded_cpow G hp hq 2 j.1).xy.mul
    ((bounded_cpow G hp hq 2 j.2.1).second ν)).mul (bounded_cpow G hp hq 2 j.2.2).zx
  have W := ((bounded_kpow G hp hq 2 j.1).xy.mul
    ((bounded_kpow G hp hq 2 j.2.1).second ν)).mul (bounded_kpow G hp hq 2 j.2.2).zx
  have D := (((K₁.add K₂).add K₃).div 6).mul
    ((((K₁.sub K₂).pow 2).add ((K₂.sub K₃).pow 2)).add ((K₃.sub K₁).pow 2))
  apply third_diagram G hp (f := fun n =>
    ((G n).vacuumBlocks hq).square.localTerm j.1 j.2.1 j.2.2)
  exact ((((K₁.mul K₂).mul K₃).mul (W.sub C)).sub (D.mul C)).mean

theorem fourth_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) (j : ℕ) :
    ScalarLimit (fun n => Scale.pair (G n).mesh.G.w
      (((G n).graphAt hq).pairFour (((G n).vacuumBlocks hq).Cpow 4 j))) := by
  have hK := (bounded_vertices G hp hc hq).1
  apply second_diagram G hp (f := fun n =>
    ((G n).graphAt hq).pairFour (((G n).vacuumBlocks hq).Cpow 4 j))
  exact ((Along.Bounded.const (ν.prod ν) 6).mul
    (((hK.first ν).sub (hK.second ν)).pow 2)).mul (bounded_cpow G hp hq 4 j)

theorem cube_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) (j : ℕ) :
    ScalarLimit (fun n => Scale.pair (G n).mesh.G.w
      (((G n).graphAt hq).pairCube (((G n).vacuumBlocks hq).Cpow 3 j))) := by
  obtain ⟨hK,hD,_⟩ := bounded_vertices G hp hc hq
  have scale := Along.Bounded.const (ν.prod ν)
  apply second_diagram G hp (f := fun n =>
    ((G n).graphAt hq).pairCube (((G n).vacuumBlocks hq).Cpow 3 j))
  exact ((((scale (-24)).mul (hK.first ν)).mul (hK.second ν)).mul
    (bounded_cpow G hp hq 3 j)).mul
      (((hD.first ν).add (hD.second ν)).sub ((scale 2).mul (bounded_Q G hp hq)))

theorem mixed_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) (j : ℕ) :
    ScalarLimit (fun n => Scale.triple (G n).mesh.G.w
      (((G n).graphAt hq).mixedCube (((G n).vacuumBlocks hq).Cpow 3 j))) := by
  obtain ⟨hK,_,hB⟩ := bounded_vertices G hp hc hq
  obtain ⟨_,hv,hv'⟩ := hp.shifted_limit (zero_le_one.trans hq)
  have hA := (((Along.Bounded.const (triMeasure ν) (-48)).mul
    (hB.first (ν.prod ν))).mul ((hK.first ν).second ν)).mul ((hK.second ν).second ν)
  apply third_diagram G hp (f := fun n =>
    ((G n).graphAt hq).mixedCube (((G n).vacuumBlocks hq).Cpow 3 j))
  exact (Along.square_difference hv' hv).weight (hA.mul ((bounded_cpow G hp hq 3 j).second ν))

theorem high_fixed (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) (j : ℕ) :
    ScalarLimit (fun n => ((G n).vacuumBlocks hq).high.term j) := by
  obtain ⟨_,h1⟩ := fourth_fixed G hp hc hq j
  obtain ⟨_,h2⟩ := cube_fixed G hp hc hq j
  obtain ⟨_,h3⟩ := mixed_fixed G hp hc hq j
  exact ⟨_,(h1.add h2).add h3⟩

theorem finite_part_limit (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    ScalarLimit (fun n => ((G n).graphAt hq).finitePart) := by
  let H n := (G n).vacuumBlocks hq
  obtain ⟨p,hp'⟩ := first_fixed G hp hc hq
  choose u hu using pair_fixed G hp hc hq
  choose v hv using triple_fixed G hp hc hq
  choose w hw using high_fixed G hp hc hq
  choose r hr using square_fixed G hp hc hq
  have hreg := Scale.Graph.HeatBlocks.regular_tendsto H hp' hu hv
  exact ⟨_,Scale.Graph.finitePart_tendsto (fun n => (H n).sizes')
    (fun n => (H n).high) (fun n => (H n).square) hreg hw hr⟩

end Grid

end Ordered.ScaleEvolution
end
