-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBoundCross
public import Ordered.Proofs.LongitudeBoundRows
public import Ordered.Proofs.LongitudeImages

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Covariance inputs for Section 9

`Row.uniform_rows` proves all row estimates for `Rings.Realizes` from
the time average. A uniform time marginal gives this average by
`Row.UniformTime.time`. For the doubled period use `Row.Time.double`.
No angular integration hypothesis is required.

The cross covariance requires information on the joint realization
across cutoffs. The marginal fields alone do not specify this coupling.
Use `inputs_of_increments` if independent increments are given, or
`inputs_of_blocks` for sums over independent blocks. Different frequencies
can be grouped into a block if they enter at the same cutoff, including
sine and cosine partners. Neither result requires estimates beyond those
for the scalar dispersions and the external hypercontractive input.
-/

open MeasureTheory

namespace Rings.Realizes

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
  {b R P : ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {U : ℕ → Interaction}
  {Y : Interaction} {g : ℕ → Grid b R} (W : G.Realizes M ν g P U Y)

/-- Remaining identification and Gaussian hypercontractivity conditions
after closing the row and joint covariance estimates. -/
structure InteractionInput (U : ℕ → Interaction) (Y : Interaction) : Prop where
  grid_value : ∀ i, (U i).V =ᵐ[(U i).μ] (U i).cutoffValue
  limit_value : Y.V =ᵐ[Y.μ] Y.cutoffValue
  grid_chaos : ∀ i, (U i).Hypercontractive
  limit_chaos : Y.Hypercontractive

theorem inputs_of_increments (hm : Tendsto (fun i => (g i).m) atTop atTop)
    (ht : Row.Time ν G.time P)
    (hg : ∀ i n, 1 ≤ n → ∀ m, n ≤ m → (W.grid m i).IncrementIndependent (W.grid n i))
    (hc : ∀ n, 1 ≤ n → ∀ m, n ≤ m → (W.limit m).IncrementIndependent (W.limit n))
    (h : InteractionInput U Y) : W.Inputs :=
  ⟨fun i n hn m hnm => (W.grid m i).coupled_of_increment (W.grid n i) (hg i n hn m hnm),
    fun n hn m hnm => (W.limit m).coupled_of_increment (W.limit n) (hc n hn m hnm),
    Row.uniform_rows W hm ht, h.grid_value, h.limit_value, h.grid_chaos, h.limit_chaos⟩

theorem inputs_of_blocks {I : ℕ → Type} {J : Type}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (ht : Row.Time ν G.time P)
    (hg : ∀ i, GaussianSites.Blocks (I i) (fun n => W.grid n i))
    (hc : GaussianSites.Blocks J W.limit) (h : InteractionInput U Y) : W.Inputs :=
  W.inputs_of_increments hm ht (fun i _ _ _ hnm => (hg i).increment hnm)
    (fun _ _ _ hnm => hc.increment hnm) h

end Rings.Realizes


end Ordered.Longitude
