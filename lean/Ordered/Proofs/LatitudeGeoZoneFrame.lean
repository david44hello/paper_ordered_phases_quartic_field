-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoFold

/-! The general zone of the folded graph: the points at distance more than ρ from both spheres, on either copy. The smoothing width satisfies 20ℓ ≤ ρ, so the metric is flat up to distance ρ/2 from the spheres. The couplings are those of a Lipschitz profile. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v)

/-- The radii at distance more than ρ from both spheres. -/
def zoneRadii (ρ : ℝ) : Set ℝ := Ioo (P.R+ρ) (5*P.R-ρ)

/-- The zone on copy s, in coordinates. The Euclidean radius of x is R times its profile. -/
def zoneOf (ρ : ℝ) (s : Bool) : Set Coordinates :=
  {x | P.R * P.profile (P.clock x) ∈ P.zoneRadii ρ ∧ P.arc x = s}

/-- A test or base profile on the full period. The two ends of the period are one sphere. -/
structure LipProfile (Λ : ℝ) (q : ℝ → ℝ) : Prop where
  range : ∀ t ∈ Icc 0 P.period, q t ∈ Icc (1:ℝ) 5
  lip : ∀ t ∈ Icc 0 P.period, ∀ u ∈ Icc 0 P.period, |q t - q u| ≤ Λ * |t-u|
  ends : q 0 = q P.period

/-- The lattice points of the zone. -/
def ZoneWindow (n : ℕ) (ρ : ℝ) (D : Finset Site) : Prop :=
  ∀ z, z ∈ D ↔ ‖lattice n z‖ ∈ P.zoneRadii ρ

namespace Folded
variable {P a} {F : Factor P} {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)

/-- The labels of the zone on copy s. -/
def InnerOf (ρ : ℝ) (s : Bool) (i : Y.I) : Prop :=
  Y.copy i = s ∧ ‖lattice n (Y.site i)‖ ∈ P.zoneRadii ρ

def windowOf (ρ : ℝ) (s : Bool) : Set Coordinates := {x | Y.InnerOf ρ s (Y.vertex x)}

/-- The coupling lam·q/f of a profile q at the time of the label. -/
def quarticOf (q : ℝ → ℝ) (i : Y.I) : ℝ := P.k (q (Y.time i)) (F.f (Y.time i))

theorem quarticOf_profile : Y.quarticOf P.profile = Y.quartic := rfl

end Folded

/-- The lattice cube on copy s minus the resolvent cube, in the metric volume. -/
def flatCubicOf (F : Factor P) (S : P.HeatFamily F) (s : Bool) (x y : Coordinates) : ℝ :=
  (if P.arc y = s then P.flatPair a x y ^ 3 / P.conformal F s (P.place a y) ^ 3 else 0) -
    P.resolvent S (x,y) ^ 3

theorem flatCubicOf_false (F : Factor P) (S : P.HeatFamily F) :
    P.flatCubicOf a F S false = P.flatCubic a F S := by
  funext x y
  unfold flatCubicOf flatCubic
  cases h : P.arc y <;> simp

end Ordered.Charts.Physical
end
