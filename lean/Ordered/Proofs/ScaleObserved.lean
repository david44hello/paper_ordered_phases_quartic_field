-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRegression
public import Ordered.Proofs.ScaleGrid

/-! From individual smears, the true pair estimate and positive-time
heat convergence to the common law for two approximation families. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Ordered.ScaleMatching
open Scale

attribute [local instance] StoppedModel.meas StoppedModel.trueProb StoppedModel.trialProb

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
  {m n c d q B r : ℝ} {j : ℕ}

/-- The two marginals are identified at the level of the actual vector.
There is no stochastic error bound or weak convergence assumption here. -/
structure Observation (q m n c d B : ℝ) (v : Fin k → HeatTest V) (j : ℕ)
    (μ ν : ProbabilityMeasure (Fin k → ℝ)) where
  fullLog : ℝ
  trialLog : ℝ
  S : StoppedModel q m n c d fullLog trialLog
  z : Regression S.μ V q B
  field : S.Path → Fin k → ℝ
  low : S.Path → Fin k → ℝ
  mf : Measurable field
  ml : Measurable low
  trueLaw : S.μ.map field = μ.toMeasure
  trialLaw : S.ν.map low = ν.toMeasure
  read : ∀ i ω, field ω i = z.Φ ((v i).test j) ω
  smooth : ∀ i ω, low ω i = z.low (resolvent q ((v i).heat j)) ω

variable {v : Fin k → HeatTest V} {μ ν : ProbabilityMeasure (Fin k → ℝ)}

def Observation.trial (p : Observation q m n c d B v j μ ν) (hq : 0 < q)
    (hr : (∑ i, (v i).cost B q j) ≤ r) : Trial q m n c d r μ ν where
  fullLog := p.fullLog
  trialLog := p.trialLog
  S := p.S
  field := p.field
  low := p.low
  mf := p.mf
  ml := p.ml
  trueLaw := p.trueLaw
  trialLaw := p.trialLaw
  integrable := (list_cost p.z hq v j p.mf p.ml p.read p.smooth).1
  bound := (list_cost p.z hq v j p.mf p.ml p.read p.smooth).2.trans hr

variable {α β : ℕ → ProbabilityMeasure (Fin k → ℝ)}

theorem trials (hq : 1 ≤ q) (h : ∀ᶠ j in atTop,
    Nonempty (Observation q m n c d B v j (α j) (β j))) (hr : budget B q v ≤ r) :
    ∀ᶠ j in atTop, Nonempty (Trial q m n c d r (α j) (β j)) := by
  have hq' := zero_lt_one.trans_le hq
  filter_upwards [h,within_budget hq' B v] with j hj hc
  exact ⟨hj.some.trial hq' (hc.trans hr)⟩

/-- Couplings use only the unweighted inputs on the common Gaussian
space. For each graph the stopped model is on its own path space.
The two heat paths may use different finite-volume embeddings. -/
def Coupled (α β : ℕ → ProbabilityMeasure (Fin k → ℝ)) : Prop :=
  ∃ (m n c d B : ℝ) (V : Type) (_ : NormedAddCommGroup V)
    (_ : NormedSpace ℝ V) (_ : CompleteSpace V) (v₁ v₂ : Fin k → HeatTest V),
    0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ c ∧ 0 ≤ d ∧
    ∀ᶠ q : ℝ in atTop, ∀ hq : 1 ≤ q, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (γ : ProbabilityMeasure Ω) (w : Sample Ω (Fin k → ℝ)) (u v : Coupling γ.toMeasure q w),
      (∀ᶠ j in atTop, Nonempty
        (Observation q m n c d B v₁ j (α j) ((u.sample j).law (u.positive hq j)))) ∧
      ∀ᶠ j in atTop, Nonempty
        (Observation q m n c d B v₂ j (β j) ((v.sample j).law (v.positive hq j)))

theorem Coupled.approximations (h : Coupled α β) : Approximations α β := by
  obtain ⟨m,n,c,d,B,W,hW1,hW2,hW3,v₁,v₂,hm,hn,hc,hd,h⟩ := h
  let e := fun q => max (budget B q v₁) (budget B q v₂)
  have h0 : Tendsto e atTop (𝓝 0) := by
    simpa only [max_self] using (budget_zero B v₁).max (budget_zero B v₂)
  refine ⟨m,n,c,d,e,hm,hn,hc,hd,h0,?_⟩
  filter_upwards [h] with q hq
  intro hq'
  obtain ⟨Ω,mΩ,γ,w,u,v,hu,hv⟩ := hq hq'
  exact ⟨Ω,mΩ,γ,w,u,v,trials hq' hu (le_max_left _ _),trials hq' hv (le_max_right _ _)⟩

open WeakSlabs Bulk QuarticField

def Refinements (r t : ℕ → RingLaw) (U : Set Space) : Prop :=
  ∃ u : ℕ → ℕ → RingLaw,
    (∀ i d (f : Fin d → ↥(regionTests U)),
      Tendsto (fun j => vector (u i j) f) atTop (𝓝 (vector (t i) f))) ∧
    ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ d (f : Fin d → ↥(regionTests U)), Coupled
        (fun j => vector (r j) f) (fun i => vector (u i (k i)) f)

theorem Refinements.limits {r t : ℕ → RingLaw} {U : Set Space} (h : Refinements r t U) :
    CommonLimits r t U := by
  obtain ⟨u,hu,h⟩ := h
  exact Grids.common ⟨u,hu,fun k hk d f => (h k hk d f).approximations⟩

end Ordered.ScaleMatching
end
