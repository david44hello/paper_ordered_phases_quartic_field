-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingRows
public import Ordered.Proofs.ProfileBuiltRingEnergy
public import Ordered.Proofs.LatitudeGeoRingImages

/-! The integrand of the fourth row of a ring grid after the reflection in time, and the increments of the rows of the resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built Thermal

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

section Defs
variable {n m N : ℕ} [NeZero m] [NeZero N] (F : Factor P)

/-- The symmetric second difference of the factor, for the times s and t. -/
def srBend (s t : ℝ) : ℝ := F.f t + F.f (2*s-t) - 2*F.f s

/-- The integrand of the fourth row after the reflection of the second time at the first. -/
def srEven (x y : RingSites n m N) : ℝ :=
  let G := P.ringModel F n m N
  G.C x y^4 - (∑' l, P.ringImage n m N l x y^4)/(G.f x^2 * G.f y^2) -
    4*P.srDiag F x*((∑' l, P.ringImage n m N l x y^3)/G.f y^3) +
    (∑' l, P.ringImage n m N l x y^4) * P.srBend F (P.instant x.1) (P.instant y.1) /
      (2*G.f x^2*G.f y^3)

/-- The distance of two rows of the resolvent. -/
def srGap (x y : RingSites n m N) : ℝ :=
  let G := P.ringModel F n m N
  √(∑ l, G.mesh.w l * (G.C x l - G.C y l)^2)

/-- The same distance on the product graph, before the change of metric. -/
def evenGap (x y : RingSites n m N) : ℝ :=
  √(∑ l, (P.ring n m N).w l * ((P.ring_valid n m N).C x l - (P.ring_valid n m N).C y l)^2)

/-- The time distance of image l. -/
def evenTime (x y : RingSites n m N) (l : ℤ) : ℝ := |((raw x y l : ℤ):ℝ) * (P.period/N)|

/-- All images except number l. -/
def evenFar (x y : RingSites n m N) (l : ℤ) : ℝ :=
  ∑' j, if j = l then 0 else P.ringImage n m N j x y

end Defs

end Ordered.Charts.Physical
end
