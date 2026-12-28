-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChaosLimit
public import Ordered.Proofs.LongitudeBound

/-! Section 9. Apply degree-four hypercontractivity only after the
simultaneous Gaussian representation and the L² identification. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Ordered.Longitude.Rings.Realizes

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
  {b R P : ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {U : ℕ → Interaction}
  {Y : Interaction} {g : ℕ → Grid b R} (W : G.Realizes M ν g P U Y)

theorem chaos (hm : Tendsto (fun i => (g i).m) atTop atTop)
    (hp : 0 < P) (ht : Row.Time ν G.time P)
    (hg : ∀ i n, 1 ≤ n → ∀ m, n ≤ m → (W.grid m i).IncrementIndependent (W.grid n i))
    (hc : ∀ n, 1 ≤ n → ∀ m, n ≤ m → (W.limit m).IncrementIndependent (W.limit n))
    (hv : ∀ i, (U i).V =ᵐ[(U i).μ] (U i).cutoffValue)
    (hy : Y.V =ᵐ[Y.μ] Y.cutoffValue)
    (jg : ∀ i, GaussianSites.Joint (fun l => W.grid l i))
    (jc : GaussianSites.Joint W.limit) (d : GaussianSites.DegreeFour) :
    InteractionInput U Y := by
  obtain ⟨B,hb⟩ := W.images hm hp
  obtain ⟨H,hh⟩ := Row.uniform_rows W hm ht
  have bound (l : ℕ) := (W.fixed hm hp l).bounded
  refine ⟨hv,hy,fun i => ?_,?_⟩
  · have h : GaussianSites.RowBounds ν (fun l => W.grid l i) B H :=
      ⟨fun n hn m hnm => (W.grid m i).coupled_of_increment (W.grid n i) (hg i n hn m hnm),
       fun n _ m hnm => (hb n m hnm).1 i,fun n hn m hnm => (hh n hn m hnm).1 i⟩
    refine h.hypercontractivity d (jg i) ?_ (fun n => W.grid_action n i) (hv i)
    intro n
    obtain ⟨a,ha,_⟩ := bound n
    exact ⟨a,ha i⟩
  · have h : GaussianSites.RowBounds ν W.limit B H :=
      ⟨fun n hn m hnm => (W.limit m).coupled_of_increment (W.limit n) (hc n hn m hnm),
       fun n _ m hnm => (hb n m hnm).2,fun n hn m hnm => (hh n hn m hnm).2⟩
    refine h.hypercontractivity d jc ?_ W.limit_action hy
    intro n
    obtain ⟨a,_,ha⟩ := bound n
    exact ⟨a,ha⟩

end Ordered.Longitude.Rings.Realizes
end
