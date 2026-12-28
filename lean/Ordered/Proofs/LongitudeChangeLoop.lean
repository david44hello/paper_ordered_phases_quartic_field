-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChangeBounds
public import Ordered.Proofs.Longitude
public import Ordered.Proofs.LongitudeChaosLimit

/-! Section 11. The full varying exponential expectations and their
logarithms converge. Hypercontractivity is invoked on the same Gaussian
family at all cutoffs after the L² limit is established. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Ordered.Longitude.Rings.Realizes.Change

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
    {b R P : ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {U : ℕ → Interaction}
    {Y : Interaction} {g : ℕ → Grid b R} {W : G.Realizes M ν g P U Y}
    (Q : Change W) (hm : Tendsto (fun i => (g i).m) atTop atTop) (hp : 0 < P)
include hm hp

variable (ht : Row.Time ν G.time P)
    (hg : ∀ i n, 1 ≤ n → ∀ m, n ≤ m → (W.grid m i).IncrementIndependent (W.grid n i))
    (hc : ∀ n, 1 ≤ n → ∀ m, n ≤ m → (W.limit m).IncrementIndependent (W.limit n))
    (jg : ∀ i, GaussianSites.Joint (fun l => W.grid l i))
    (jc : GaussianSites.Joint W.limit) (d : GaussianSites.DegreeFour)
include ht hg hc jg jc d

theorem loop : LoopLimit Q.gridLaw Q.law := by
  obtain ⟨B,H,h₁,h₂⟩ := Q.rows hm hp ht hg hc
  let C := 1 + √|100 * B^2 * H|
  have hC : 0 < C := by unfold C; positivity
  have hK : 100 * B^2 * H ≤ C^2 := by
    unfold C
    nlinarith [sq_sqrt (abs_nonneg (100 * B^2 * H)), sqrt_nonneg |100 * B^2 * H|,
      le_abs_self (100 * B^2 * H)]
  obtain ⟨D,hD⟩ := Q.lowerData hm
  refine LoopLimit.of_gaussian (C := max C D) (hC.trans_le (le_max_left _ _))
    (fun n _ => Q.fixed hm hp n) (fun n hn => ?_) (fun i => ?_) ?_
  · exact ⟨fun i => ((hD n hn).1 i).mono (le_max_right _ _),
      (hD n hn).2.mono (le_max_right _ _)⟩
  · have hb (n) : ∃ A, (Q.grid n i).dataBound A := by
      obtain ⟨A,ha,_⟩ := (Q.fixed hm hp n).bounded
      exact ⟨A,ha i⟩
    have ha (n) : (Q.gridLaw i).cut n =ᵐ[(Q.gridLaw i).μ] (Q.grid n i).action ν :=
      ae_of_all _ fun _ => rfl
    have hv : (Q.gridLaw i).V =ᵐ[(Q.gridLaw i).μ] (Q.gridLaw i).cutoffValue :=
      ae_of_all _ fun _ => rfl
    have hq := ((h₁ i).nested hb hK).finiteTail hb ha
    have hmom := (h₁ i).hypercontractivity d (jg i) hb ha hv
    exact (hq.chaos hC hv hmom).mono hC (le_max_left _ _)
  · have hb (n) : ∃ A, (Q.limit n).dataBound A := by
      obtain ⟨A,_,ha⟩ := (Q.fixed hm hp n).bounded
      exact ⟨A,ha⟩
    have ha (n) : Q.law.cut n =ᵐ[Q.law.μ] (Q.limit n).action ν :=
      ae_of_all _ fun _ => rfl
    have hv : Q.law.V =ᵐ[Q.law.μ] Q.law.cutoffValue := ae_of_all _ fun _ => rfl
    have hq := (h₂.nested hb hK).finiteTail hb ha
    have hmom := h₂.hypercontractivity d jc hb ha hv
    exact (hq.chaos hC hv hmom).mono hC (le_max_left _ _)

theorem log_limit :
    Tendsto (fun i => log (Q.gridLaw i).weight) atTop (𝓝 (log Q.law.weight)) :=
  (Q.loop hm hp ht hg hc jg jc d).tendsto_log

end Ordered.Longitude.Rings.Realizes.Change
end
