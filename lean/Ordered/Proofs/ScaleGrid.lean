-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTrial

/-! An auxiliary time and longitude refinement at each fixed ring
count. Only one finite list of observations is handled at a time. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set QuarticField
open scoped Topology
namespace Ordered.ScaleMatching

open WeakSlabs Bulk

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : ℕ → ProbabilityMeasure X} {u : ℕ → ℕ → ProbabilityMeasure X}

/-- The inner refinement may proceed along any sequence of admissible
meshes. Even within a single list the chosen precision can depend on
the ring count. -/
theorem diagonal [ProperSpace X]
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (ν i)))
    (hs : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Approximations μ (fun i => u i (k i))) :
    ∃ τ, Tendsto μ atTop (𝓝 τ) ∧ Tendsto ν atTop (𝓝 τ) := by
  let : MetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
  have choose (i : ℕ) : ∃ j, i ≤ j ∧ dist (u i j) (ν i) < 1 / ((i:ℝ) + 1) :=
    ((eventually_ge_atTop i).and (Metric.tendsto_nhds.mp (h i)
      (1 / ((i:ℝ) + 1)) (by positivity))).exists
  choose k hk hdist using choose
  obtain ⟨τ,hμ,ht⟩ := (hs k (tendsto_atTop_mono hk tendsto_id)).share.limit
  exact ⟨τ,hμ,ht.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (hdist i).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- The true Cartesian and finite ring grid laws are compared using
the stopped process. The continuous ring laws occur only as the limits
at fixed ring count. -/
def Grids (r t : ℕ → RingLaw) (U : Set Space) : Prop :=
  ∃ u : ℕ → ℕ → RingLaw,
    (∀ i d (f : Fin d → ↥(regionTests U)),
      Tendsto (fun j => vector (u i j) f) atTop (𝓝 (vector (t i) f))) ∧
    ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ d (f : Fin d → ↥(regionTests U)), Approximations
        (fun j => vector (r j) f) (fun i => vector (u i (k i)) f)

theorem Grids.common {r t : ℕ → RingLaw} {U : Set Space} (h : Grids r t U) :
    CommonLimits r t U := by
  obtain ⟨u,hu,hs⟩ := h
  intro d f
  exact diagonal (u := fun i j => vector (u i j) f) (fun i => hu i d f)
    fun k hk => hs k hk d f

/-- Two successive refinements at fixed ring count, with a lower
constraint on the second parameter depending on the first. -/
theorem two_steps [ProperSpace X] {τ : ProbabilityMeasure X}
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (ν i))) (hν : Tendsto ν atTop (𝓝 τ))
    (fine : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, (∀ i, fine i ≤ k i) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun i => u i (k i)) atTop (𝓝 τ) := by
  let : MetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
  have choose (i : ℕ) : ∃ j, max i (fine i) ≤ j ∧ dist (ν i) (u i j) < 1 / ((i:ℝ) + 1) := by
    obtain ⟨j,hj,h'⟩ := ((eventually_ge_atTop (max i (fine i))).and
      (Metric.tendsto_nhds.mp (h i) (1 / ((i:ℝ) + 1)) (by positivity))).exists
    exact ⟨j,hj,(dist_comm _ _).trans_lt h'⟩
  choose k hk hdist using choose
  exact ⟨k,fun i => (le_max_right _ _).trans (hk i),
    tendsto_atTop_mono (fun i => (le_max_left _ _).trans (hk i)) tendsto_id,
    hν.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => (hdist i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end Ordered.ScaleMatching
end
