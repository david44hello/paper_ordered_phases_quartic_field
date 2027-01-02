-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindowLimit
public import Ordered.Proofs.ScaleVacuumBlocks
public import Ordered.Proofs.ScaleTripleCoordinates

/-! Site factors and fixed-scale window kernels converge in measure with uniform bounds. The unrestricted squared resolvent is treated separately. -/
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

def vertexData (u : ∀ n, (G n).I → ℝ) (n : ℕ) (x : X) := u n ((G n).cells.site x)
def edge (u : ∀ n, (G n).I → (G n).I → ℝ) (n : ℕ) (x : X × X) :=
  u n ((G n).cells.site x.1) ((G n).cells.site x.2)

lemma bounded_Q (hp : HeatLimit G P) (hq : 1 ≤ q) :
    Along.Bounded (ν.prod ν) (edge G fun n => ((G n).graphAt hq).Q) := by
  obtain ⟨u,hu,hU⟩ := hp.shifted_limit (le_refl (0:ℝ))
  obtain ⟨v,hv,hV⟩ := hp.shifted_limit (zero_le_one.trans hq)
  have h : Along.Bounded (ν.prod ν) (fun n z => rawKernel G 0 n z-rawKernel G q n z) :=
    ⟨_,hu.sub hv,(hU.conv (by norm_num)).sub (hV.conv (by norm_num)),
      varianceCap d a q,kernel_change G hq⟩
  refine h.congr fun n z => ?_
  rw [rawKernel,(G n).mass_one]
  rfl

lemma bounded_vertices (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    Along.Bounded ν (vertexData G fun n => ((G n).graphAt hq).lam) ∧
    Along.Bounded ν (vertexData G fun n => ((G n).graphAt hq).D) ∧
    Along.Bounded ν (vertexData G fun n => ((G n).graphAt hq).beta) := by
  obtain ⟨hK,hM,hD⟩ := wick_data G hp hc hq
  exact ⟨hK,hD,hM.sub (((Along.Bounded.const ν 6).mul hK).mul hD)⟩

lemma bounded_c (hp : HeatLimit G P) (hq : 1 ≤ q) (j : ℕ) :
    Along.Bounded (ν.prod ν) (edge G fun n => ((G n).vacuumBlocks hq).C₁ j) := by
  refine (layer_bounded G hp (le_refl (0:ℝ)) j).congr fun n x => ?_
  unfold layer Windows.shifted
  simp only [add_zero,neg_one_mul]
  rfl

lemma bounded_k (hp : HeatLimit G P) (hq : 1 ≤ q) (j : ℕ) :
    Along.Bounded (ν.prod ν) (edge G fun n => ((G n).vacuumBlocks hq).K₁ j) :=
  layer_bounded G hp (zero_le_one.trans hq) j

lemma bounded_cpow (hp : HeatLimit G P) (hq : 1 ≤ q) (p j : ℕ) :
    Along.Bounded (ν.prod ν) (edge G fun n => ((G n).vacuumBlocks hq).Cpow p j) :=
  Along.Bounded.slices (bounded_c G hp hq) p j

lemma bounded_kpow (hp : HeatLimit G P) (hq : 1 ≤ q) (p j : ℕ) :
    Along.Bounded (ν.prod ν) (edge G fun n => ((G n).vacuumBlocks hq).Kpow p j) :=
  Along.Bounded.slices (bounded_k G hp hq) p j

end Grid

end Ordered.ScaleEvolution
end
