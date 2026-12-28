-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneDiagonal
public import Ordered.Proofs.LatitudeGeoZoneCubeLimit

/-! The limits of the diagonal and of the cube rows of all ring graphs, without a sequence of annular data. The proofs are in LatitudeGeoZoneDiagonal and LatitudeGeoZoneCubeLimit. -/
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
theorem ring_diagonal_zone : ∃ D₁ : Coordinates → ℝ, Measurable D₁ ∧
    (∀ (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)],
      (∀ r, 2 ≤ n r) → Tendsto n atTop atTop → Tendsto m atTop atTop → Tendsto N atTop atTop →
      Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (fun r x =>
        let y := P.label (n r) (m r) (N r) x
        (P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)).C y y -
          P.ringImage (n r) (m r) (N r) 0 y y / (P.smoothFactor ℓ hℓ hT).f (P.instant y.1)) D₁) ∧
    HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) univ
      (fun x => P.resolvent S x - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x.1 x.2) D₁ :=
  P.ring_diagonal_counts a hℓ hT S hS K

/-- The statement of `ring_cube` for all ring graphs. -/
theorem ring_cube_zone :
    (∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Integrable (P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) ∧
    Measurable (fun x => ∫ y, P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x y
      ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) ∧
    ∀ (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)],
      (∀ r, 2 ≤ n r) → Tendsto n atTop atTop → Tendsto m atTop atTop → Tendsto N atTop atTop →
      Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (fun r x =>
        let y := P.label (n r) (m r) (N r) x
        let G := P.ringModel (P.smoothFactor ℓ hℓ hT) (n r) (m r) (N r)
        ∑ z, G.mesh.w z * ((∑' l : ℤ, P.ringImage (n r) (m r) (N r) l y z ^ 3) / G.f z ^ 3 -
          G.C y z ^ 3))
        (fun x => ∫ y, P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) :=
  P.ring_cube_counts a hℓ hT S hS K

end Ordered.Charts.Physical
end
