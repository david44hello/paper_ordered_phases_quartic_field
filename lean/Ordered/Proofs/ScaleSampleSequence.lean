-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSampleActual

/-! Compare two subsequences of the same grid collection. The noise, its marginal laws and the limiting readings are all constructed. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts ScaleMatching
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b : ℝ}
namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

def HasLimit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → ℝ) :=
  ∃ y : Ω → ℝ, Measurable y ∧ TendstoInMeasure μ Y atTop y

structure Approximation (u : ∀ n, Fin l → (G n).I → ℝ) (v : Fin l → HeatTest V)
    (α : ℕ → ProbabilityMeasure (Fin l → ℝ)) where
  index : ℕ → ℕ
  grows : Tendsto index atTop atTop
  matchTest : ∀ᶠ j in atTop, Nonempty (Probe G (index j) (u (index j)) v j (α j))

theorem pair [CompleteSpace V] {P : ℝ → X × X → ℝ} (hp : HeatLimit G P)
    {u : ∀ n, Fin l → (G n).I → ℝ} (v : Fin l → Lp ℝ 2 ν)
    (hu : ∀ i, Tendsto (fun n => CellModes.lift (G n).cells (u n i)) atTop (𝓝 (v i)))
    {v₁ v₂ : Fin l → HeatTest V} {α β : ℕ → ProbabilityMeasure (Fin l → ℝ)}
    (a₁ : Approximation G u v₁ α) (a₂ : Approximation G u v₂ β)
    (hm : ∀ᶠ q : ℝ in atTop, ∀ hq : 1 ≤ q,
      HasLimit F.prob.toMeasure (cutoffSize G hq) ∧ HasLimit F.prob.toMeasure (centered G hq)) :
    GraphPair α β := by
  refine ⟨constants d a b,V,inferInstance,inferInstance,inferInstance,v₁,v₂,?_⟩
  filter_upwards [hm] with q hq
  intro h
  obtain ⟨⟨m,hm,hM⟩,⟨z,hz,hZ⟩⟩ := hq h
  obtain ⟨y,hy,hY⟩ := smear_limit G F (zero_le_one.trans h) hp u v hu
  let w : ScaleMatching.Sample (Sample G) (Fin l → ℝ) := ⟨m,z,y,hm,hz,hy⟩
  let c (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) : Convergence F.prob.toMeasure w :=
    ⟨fun i => actual G h u (f i), hM.comp hf,hZ.comp hf,hY.comp hf⟩
  refine ⟨Sample G,inferInstance,F.prob,w,c a₁.index a₁.grows,c a₂.index a₂.grows,?_,?_⟩
  · exact a₁.matchTest.mono fun j hj => ⟨graph_match G F h u _ hj.some⟩
  · exact a₂.matchTest.mono fun j hj => ⟨graph_match G F h u _ hj.some⟩

end Grid

end Ordered.ScaleEvolution
end
