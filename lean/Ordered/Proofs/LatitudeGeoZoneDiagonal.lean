-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingDiagonal
public import Ordered.Proofs.LatitudeGeoZoneCubeLimit

/-! The limit of the diagonal of all ring graphs. The counts are arbitrary sequences going to infinity, and the finitely many grids with fewer than two times do not matter. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  (K : FiniteParts.Flux.Resolution P.R)
include hS

/-- The statement of `ring_diagonal` for all ring graphs. -/
theorem ring_diagonal_counts : ∃ D₁ : Coordinates → ℝ, Measurable D₁ ∧
    (∀ (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)],
      (∀ r, 2 ≤ n r) → Tendsto n atTop atTop → Tendsto m atTop atTop → Tendsto N atTop atTop →
      Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (fun r x =>
        let y := P.label (n r) (m r) (N r) x
        (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).C y y -
          P.ringImage (n r) (m r) (N r) 0 y y / (P.smoothFactor ℓ hℓ hT).f (P.instant y.1)) D₁) ∧
    HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) univ
      (fun x => P.resolvent S x - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x.1 x.2) D₁ := by
  refine ⟨P.ringValue a K hℓ hT S,P.ringValue_measurable a K hℓ hT S,
    fun n m N _ _ _ hr hn hm hN => ?_,P.ring_averages a K hℓ hT S hS⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hN.eventually (eventually_ge_atTop 2))
  refine Converges.of_shift k (fun r => (P.partition hℓ hT (n r) (m r) (N r)).step fun y =>
    (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).C y y -
      P.ringImage (n r) (m r) (N r) 0 y y / (P.smoothFactor ℓ hℓ hT).f (P.instant y.1)) ?_
  have ht : Tendsto (fun r : ℕ => r+k) atTop atTop := tendsto_add_atTop_nat k
  exact P.ring_values a K hℓ hT S hS (n := fun r => n (r+k)) (m := fun r => m (r+k))
    (N := fun r => N (r+k)) (fun r => hr _) (hn.comp ht) (hm.comp ht) (hN.comp ht)
    (fun r => hk _ (Nat.le_add_left _ _))

end Ordered.Charts.Physical
end
