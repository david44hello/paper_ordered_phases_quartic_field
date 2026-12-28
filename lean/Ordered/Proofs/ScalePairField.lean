-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMomentStrong

/-! The two readings in a heat increment are evaluated on the same random sample. Lift convergence to both spatial coordinates. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Moments
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℕ → X → ℝ} {g : X → ℝ}

theorem pull (hf : Converges μ f g) (p : Y → X)
    (hp : Measurable p) (hq : QuasiMeasurePreserving p ν μ) :
    Converges ν (fun n y => f n (p y)) (fun y => g (p y)) := by
  have hm (n : ℕ) := (hf.meas n).comp hp
  refine ⟨hm,(exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hm n).aestronglyMeasurable)).mpr ?_⟩
  intro ns hns
  obtain ⟨s,hs,ht⟩ := (hf.lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨s,hs,hq.ae ht⟩

variable [IsFiniteMeasure γ]

theorem left {u : ℕ → Ω × X → ℝ} {v : Ω × X → ℝ} (hu : Converges (γ.prod μ) u v) :
    Converges (γ.prod (μ.prod μ)) (fun n z => u n (z.1,z.2.1)) (fun z => v (z.1,z.2.1)) := by
  refine pull hu (fun z : Ω × X × X => (z.1,z.2.1)) (by fun_prop) ?_
  exact Measure.quasiMeasurePreserving_fst.comp (measurePreserving_prodAssoc γ μ μ).symm.quasiMeasurePreserving

theorem right {u : ℕ → Ω × X → ℝ} {v : Ω × X → ℝ} (hu : Converges (γ.prod μ) u v) :
    Converges (γ.prod (μ.prod μ)) (fun n z => u n (z.1,z.2.2)) (fun z => v (z.1,z.2.2)) := by
  refine pull (left hu) (fun z : Ω × X × X => (z.1,z.2.2,z.2.1)) (by fun_prop) ?_
  exact ((MeasurePreserving.id γ).prod Measure.measurePreserving_swap).quasiMeasurePreserving

end Moments

open Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

def diff (n : ℕ) (q : ℝ) (z : Sample G × X × X) :=
  rawField G n 0 q (z.1,z.2.1) - rawField G n 0 q (z.1,z.2.2)

def diffOf (Z : Sample G × X → ℝ) (z : Sample G × X × X) :=
  Z (z.1,z.2.1) - Z (z.1,z.2.2)

theorem diff_converges (hq : 1 ≤ q) {Z : Sample G × X → ℝ}
    (hz : Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n 0 q) Z) (r : ℕ) :
    Strong (F.prob.toMeasure.prod (ν.prod ν)) 1 (fun n z => diff G n q z ^ r)
      (fun z => diffOf G Z z ^ r) := by
  refine Moments.on_product ((Moments.left hz).sub (Moments.right hz)) r
    (K := moment r * (4*varianceCap d a q)^r) (fun n z => ?_)
  exact moment_diff G F hq n r ((G n).cells.site z.1) ((G n).cells.site z.2)

theorem site_converges (hq : 1 ≤ q) {Z : Sample G × X → ℝ}
    (hz : Converges (F.prob.toMeasure.prod ν) (fun n => rawField G n 0 q) Z) (r : ℕ) :
    Strong (F.prob.toMeasure.prod ν) 1 (fun n z => rawField G n 0 q z ^ r) (fun z => Z z ^ r) :=
  Moments.on_product hz r (fun n x => moment_site G F hq n r ((G n).cells.site x))

end Grid

end Ordered.ScaleEvolution
end
