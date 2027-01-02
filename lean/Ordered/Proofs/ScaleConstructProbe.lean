-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTestLimit

/-! Derive the sample probes from the strongly continuous heat semigroup and the exact marginal laws on the physical grids. -/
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

open ScaleMatching
variable {P : ℝ → X × X → ℝ} {u : ∀ n, (G n).I → ℝ} {v : Lp ℝ 2 ν} {t : ℝ}

def pathTest (hp : HeatLimit G P) (T : Motion ν P)
    (hu : Tendsto (fun n => (G n).embed (u n)) atTop (𝓝 v))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) : HeatTest (Lp ℝ 2 ν) where
  test n := (G (j n)).embed (u (j n))
  limit := v
  heat n := (G (j n)).flowTest (u (j n))
  path t := Real.exp (-t) • T.apply t v
  M := (bound_test G hu).choose
  fixed := hu.comp hj
  continuous n := ((G (j n)).flow_cont _).continuousOn
  continuous' := (Real.continuous_exp.comp continuous_neg).continuousOn.smul
    ((T.continuous v).mono Ioi_subset_Ici_self)
  bound n _ ht := ((G (j n)).flowTest_bound _ ht).trans ((bound_test G hu).choose_spec (j n))
  lim t ht := (flow_limit G hp T hu ht).comp hj
  strong := by
    have hc : ContinuousOn (fun t => Real.exp (-t) • T.apply t v) (Ici 0) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.smul (T.continuous v)
    have he := (hc 0 self_mem_Ici).mono Ioi_subset_Ici_self
    simpa only [ContinuousWithinAt,neg_zero,Real.exp_zero,T.zero,one_smul] using he

structure Observed (U : ∀ n, Fin l → (G n).I → ℝ)
    (α : ℕ → ProbabilityMeasure (Fin l → ℝ)) where
  index : ℕ → ℕ
  grows : Tendsto index atTop atTop
  exactLaw : ∀ᶠ j in atTop, (G (index j)).mesh.law.map (reading G _ (U (index j))) =
    (α j).toMeasure

variable {U : ∀ n, Fin l → (G n).I → ℝ} {f : Fin l → Lp ℝ 2 ν}
    {α : ℕ → ProbabilityMeasure (Fin l → ℝ)}

def approximation (hp : HeatLimit G P) (T : Motion ν P)
    (hu : ∀ i, Tendsto (fun n => (G n).embed (U n i)) atTop (𝓝 (f i)))
    (h : Observed G U α) :
    Approximation G U (fun i => pathTest G hp T (hu i) h.grows) α where
  index := h.index
  grows := h.grows
  matchTest := by
    filter_upwards [h.exactLaw] with j hj
    let H := G (h.index j)
    refine ⟨H.restrictTest,H.restrict_bound,fun i => H.restrict_lift _,?_,hj⟩
    intro i t _
    change H.restrictTest (Real.exp (-t) • H.embed (H.evolved (U (h.index j) i) t)) = _
    rw [map_smul]
    exact congrArg (Real.exp (-t) • ·) (H.restrict_lift _)

end Grid

end Ordered.ScaleEvolution
end
