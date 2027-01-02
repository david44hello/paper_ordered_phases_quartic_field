-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleBoundedAlgebra
public import Ordered.Proofs.ScaleStrongSecond

/-! Pull bounded factors onto triples and control the only unbounded product there by two strong squared-integral limits. -/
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
namespace Along
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {u : ℕ → X → ℝ} {v : ℕ → X × X → ℝ}

variable {A : Type} [MeasurableSpace A]

abbrev triMeasure (ν : Measure X) := ν.prod (ν.prod ν)

theorem Bounded.first (h : Bounded ν u) (μ : Measure A) [IsFiniteMeasure μ] :
    Bounded (ν.prod μ) (fun n x => u n x.1) :=
  h.pull Prod.fst measurable_fst Measure.quasiMeasurePreserving_fst

theorem Bounded.second (h : Bounded ν u) (μ : Measure A) [IsFiniteMeasure μ] :
    Bounded (μ.prod ν) (fun n x => u n x.2) :=
  h.pull Prod.snd measurable_snd Measure.quasiMeasurePreserving_snd

lemma mpFirst : MeasurePreserving (fun x : X × X × X => ((x.1,x.2.1),x.2.2))
    (triMeasure ν) ((ν.prod ν).prod ν) :=
  (measurePreserving_prodAssoc ν ν ν).symm

lemma mpFlip : MeasurePreserving (fun x : X × X × X => (x.1,x.2.2,x.2.1))
    (triMeasure ν) (triMeasure ν) :=
  (MeasurePreserving.id ν).prod Measure.measurePreserving_swap

theorem Bounded.xy (h : Bounded (ν.prod ν) v) :
    Bounded (triMeasure ν) (fun n x => v n (x.1,x.2.1)) :=
  (h.first ν).pull _ (mpFirst (ν := ν)).measurable mpFirst.quasiMeasurePreserving

theorem Bounded.xz (h : Bounded (ν.prod ν) v) :
    Bounded (triMeasure ν) (fun n x => v n (x.1,x.2.2)) :=
  h.xy.pull _ (mpFlip (ν := ν)).measurable mpFlip.quasiMeasurePreserving

theorem Bounded.zx (h : Bounded (ν.prod ν) v) :
    Bounded (triMeasure ν) (fun n x => v n (x.2.2,x.1)) :=
  (h.pull Prod.swap measurable_swap Measure.measurePreserving_swap.quasiMeasurePreserving).xz

omit [IsFiniteMeasure ν] in
theorem strong_restrict {A : Type} [MeasurableSpace A] {μ : Measure A}
    {u : ℕ → X → ℝ} {f : X → ℝ} (h : Strong ν 2 u f)
    {p : A → X} (hp : MeasurePreserving p μ ν) :
    Strong μ 2 (fun n x => u n (p x)) (fun x => f (p x)) :=
  ⟨fun n => (h.meas n).comp hp.measurable,fun n => (h.mem n).comp_measurePreserving hp,
    h.limit.comp_measurePreserving hp,h.norm.congr' (Eventually.of_forall fun n =>
      (eLpNorm_comp_measurePreserving ((h.mem n).sub h.limit).aestronglyMeasurable hp).symm)⟩

lemma strong_xy {f : X × X → ℝ} (h : Strong (ν.prod ν) 2 v f) :
    Strong (triMeasure ν) 2 (fun n x => v n (x.1,x.2.1)) (fun x => f (x.1,x.2.1)) := by
  have hs : Strong ((ν.prod ν).prod ν) 2 (fun n x => v n x.1) (fun x => f x.1) := by
    refine ⟨fun n => (h.meas n).comp measurable_fst,fun n => (h.mem n).comp_fst ν,
      h.limit.comp_fst ν,?_⟩
    let c := ν univ ^ ((1/(2:ℝ≥0∞)).toReal)
    have hc : c ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (measure_ne_top ν univ)).ne
    have ht := ENNReal.Tendsto.const_mul (a := c) h.norm (.inr hc)
    rw [mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    have hp : MeasurePreserving Prod.fst ((ν.prod ν).prod ν) (ν univ • ν.prod ν) :=
      ⟨measurable_fst,by simp⟩
    have he := eLpNorm_comp_measurePreserving
      (((h.mem n).sub h.limit).aestronglyMeasurable.smul_measure (ν univ)) hp (p := 2)
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)] at he
    exact he.symm
  exact strong_restrict hs mpFirst

theorem square_difference {f : X × X → ℝ} (h : Strong (ν.prod ν) 2 v f) (hf : Measurable f) :
    Mean (triMeasure ν) (fun n x => (v n (x.1,x.2.1) - v n (x.1,x.2.2))^2) := by
  have h1 := strong_xy h
  have h2 := strong_restrict h1 mpFlip
  have hm := hf.comp (show Measurable (fun p : X × X × X => (p.1,p.2.1)) by fun_prop)
  have hu : Mean (triMeasure ν) (fun n p => v n (p.1,p.2.1) * v n (p.1,p.2.1)) :=
    ⟨_,hm.mul hm,h1.prod h1⟩
  have hv : Mean (triMeasure ν) (fun n p => v n (p.1,p.2.2) * v n (p.1,p.2.2)) :=
    ⟨_,(hm.comp (mpFlip (ν := ν)).measurable).mul (hm.comp (mpFlip (ν := ν)).measurable),h2.prod h2⟩
  have hw : Mean (triMeasure ν) (fun n p => v n (p.1,p.2.1) * v n (p.1,p.2.2)) :=
    ⟨_,hm.mul (hm.comp (mpFlip (ν := ν)).measurable),h1.prod h2⟩
  exact ((hu.add hv).add (hw.weight (Bounded.const _ (-2)))).congr fun _ _ => by ring

end Along

end Ordered.ScaleEvolution
end
