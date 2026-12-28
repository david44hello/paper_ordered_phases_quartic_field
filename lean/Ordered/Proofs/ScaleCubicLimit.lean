-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicIntegrated
public import Ordered.Proofs.ScaleSecondLimit

/-! Recombine the heat-time integral and the bounded tail. The result handles any multiplier with the requisite spatial moments and time bound. -/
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

open Along

theorem tail_pair (hp : HeatLimit G P) (hq : 1 ≤ q)
    (hw : Random γ (ν.prod ν) (pairField G W)) :
    Mean γ (fun n z => Scale.pair (G n).mesh.G.w (fun i j =>
      heatTail G n hq q⁻¹ i j ^ 3 * W n i j z)) := by
  have hs := zero_lt_one.trans_le hq
  have ht := inv_pos.mpr hs
  have hv := tail_limit G hp hs.le ht.le
  have hm : Measurable (continuumTail P q q⁻¹) :=
    (tail_meas G hp q).comp (measurable_id.prodMk measurable_const)
  have hb : Along.Bounded (ν.prod ν) (truncated G q q⁻¹) :=
    ⟨_,hm,hv.conv one_ne_zero,_,tail_bound G hq ht⟩
  have hk : Mean (ν.prod ν) (fun n p =>
      heatTail G n hq q⁻¹ ((G n).cells.site p.1) ((G n).cells.site p.2) ^ 3) := by
    have he : Mean (ν.prod ν) (truncated G q q⁻¹) := ⟨_,hm,hv⟩
    refine ((he.weight hb).weight hb).congr fun n p => ?_
    rw [heatTail,tail_identity G hq n ht.le]
    unfold truncated
    ring
  exact pair_mean G (K := fun n i j => heatTail G n hq q⁻¹ i j ^ 3)
    (Z := fun n z i j => W n i j z) hp hk hw

theorem cubic (hp : HeatLimit G P) (hq : 1 ≤ q)
    (hw : Random γ (ν.prod ν) (pairField G W)) {K : ℝ}
    (hb : ∀ n t, t ∈ Ioc 0 q⁻¹ → (∫ z, ‖tested G W hq n (z,t)‖ ∂γ) ≤
      K * t^((1:ℝ)/256-1)) :
    Mean γ (fun n z => Scale.pair (G n).mesh.G.w (fun i j =>
      (G n).system.kernel q i j ^ 3 * W n i j z)) := by
  have ht := tail_pair G W hp hq hw
  have hi := test_mean G W hp hq hw.mean hb
  refine (hi.add ht).congr fun n z => ?_
  rw [integrated_eq,← Scale.pair_add]
  exact Scale.pair_congr _ fun i j => by ring

end Grid

end Ordered.ScaleEvolution
end
