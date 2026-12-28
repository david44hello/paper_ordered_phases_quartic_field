-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneFrame
public import Ordered.Proofs.LatitudeGeoZoneGrid
public import Ordered.Proofs.LatitudeGeoZoneSample
public import Ordered.Proofs.LatitudeGeoZoneEnergy
public import Ordered.Proofs.LatitudeGeoZoneRemnant
public import Ordered.Proofs.LatitudeGeoZoneParts
public import Ordered.Proofs.LatitudeGeoZoneCubic

/-! The statements of the free geometry on the general zone, on either copy, for Lipschitz profiles. The definitions are in LatitudeGeoZoneFrame. The proofs are exists_grid_zone (LatitudeGeoZoneGrid), quartic_limit_zone and window_limit_zone (LatitudeGeoZoneSample), folded_energy_zone (LatitudeGeoZoneEnergy), ring_bound_zone (LatitudeGeoZoneRemnant, from ring_difference in LatitudeGeoRingImages), diagonal_match_zone and cube_match_zone (LatitudeGeoZoneParts), cubic_bounds_zone, cubic_diagonal_zone and cubic_cube_zone (LatitudeGeoZoneCubic). -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {ρ : ℝ} (s : Bool)

/-- The bound is uniform in the profile. -/
theorem folded_energy_zone (C Λ : ℝ) : ∃ E₀ : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C, ∀ q : ℝ → ℝ, P.LipProfile Λ q →
      Y.G.energy (Y.quarticOf q) ≤ E₀ :=
  P.zoneEnergy_profile a hℓ hT C Λ

/-- The ring remainder with q(t_i) in place of the profile. The grid condition
is the field `aspect` of `Longitude.Grid`. -/
theorem ring_bound_zone (Λ : ℝ) : ∃ (d₀ : ℝ) (N₀ : ℕ), ∀ (n m N : ℕ) [NeZero m] [NeZero N],
    2 ≤ n → N₀ ≤ N → P.dt N ≤ P.R * (2*π/m) → ∀ q : ℝ → ℝ, P.LipProfile Λ q →
      ∀ i, |(P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).e P (fun x => q (P.instant x.1)) i| ≤ d₀ :=
  P.ring_bound_profile hℓ hT Λ

end Ordered.Charts.Physical
end
