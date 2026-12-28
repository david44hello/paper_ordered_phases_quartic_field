-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderStrong
public import Ordered.Proofs.CylinderControl

/-! The cylinder admits an exchange isometry for each pair of
vertices. Time reversal follows from the symmetry of the resolvent
and the spherical reflection that swaps the two poles. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace Ordered.FiniteParts.Flux
open Curvature

variable {R : ℝ}

def mirror (x y : Sphere3 R) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ ((x:E3) - (y:E3)))ᗮ.reflection

theorem mirror_first (x y : Sphere3 R) :
    linearIsometrySphereEquiv R (mirror x y) x = y := by
  refine Subtype.ext (Submodule.reflection_sub ?_)
  exact (mem_sphere_zero_iff_norm.mp x.2).trans (mem_sphere_zero_iff_norm.mp y.2).symm

theorem mirror_last (x y : Sphere3 R) :
    linearIsometrySphereEquiv R (mirror x y) y = x := by
  have h := congrArg (linearIsometrySphereEquiv R (mirror x y)) (mirror_first x y)
  rw [← h]
  apply Subtype.ext
  change mirror x y (mirror x y (x:E3)) = _
  simp [mirror]

def exchange (p q : Cyl R) : Cyl R ≃ᵐ Cyl R :=
  (MeasurableEquiv.subLeft (p.1+q.1)).prodCongr
    (linearIsometrySphereEquiv R (mirror p.2 q.2)).toMeasurableEquiv

theorem exchange_p (p q : Cyl R) : exchange p q p = q := by
  change (p.1+q.1-p.1,linearIsometrySphereEquiv R (mirror p.2 q.2) p.2) = _
  rw [add_sub_cancel_left,mirror_first]

theorem exchange_q (p q : Cyl R) : exchange p q q = p := by
  change (p.1+q.1-q.1,linearIsometrySphereEquiv R (mirror p.2 q.2) q.2) = _
  rw [add_sub_cancel_right,mirror_last]

theorem exchange_preserves (hR : 0 < R) (p q : Cyl R) :
    MeasurePreserving (exchange p q) (cylMeasure R) (cylMeasure R) :=
  (Measure.measurePreserving_sub_left volume (p.1+q.1)).prod
    (measurePreserving_sphereEquiv hR (mirror p.2 q.2))

theorem exchange_distance (p q x y : Cyl R) :
    chord (exchange p q x) (exchange p q y) = chord x y := by
  let L := mirror p.2 q.2
  change cylDist R (p.1+q.1-y.1-(p.1+q.1-x.1)) (L x.2) (L y.2) = _
  unfold chord cylDist cylDistSq
  rw [← map_sub,L.norm_map,show p.1+q.1-y.1-(p.1+q.1-x.1) = -(y.1-x.1) by ring,
    neg_div,sinh_neg,neg_sq]

namespace Homogeneous
variable (K : Homogeneous R)

theorem same_time {x y x' y' : Cyl R}
    (ha : x'.2 = x.2) (hb : y'.2 = y.2)
    (ht : y'.1-x'.1 = y.1-x.1) : K.C x' y' = K.C x y := by
  rw [K.stationary x' y',K.stationary x y,ha]
  have he : recenter x' y' = recenter x y := Prod.ext ht hb
  rw [he]

theorem reverse (t : ℝ) (x y : Cyl R) :
    K.C (t-x.1,x.2) (t-y.1,y.2) = K.C x y := by
  have h := K.rot (mirror x.2 y.2) (t-x.1,x.2) (t-y.1,y.2)
  dsimp only at h
  rw [mirror_first,mirror_last] at h
  rw [← h,K.sym]
  exact K.same_time rfl rfl (by dsimp; ring)

theorem exchange_green (p q x y : Cyl R) :
    K.C (exchange p q x) (exchange p q y) = K.C x y :=
  (K.rot (mirror p.2 q.2) (p.1+q.1-x.1,x.2) (p.1+q.1-y.1,y.2)).trans
    (K.reverse _ x y)

end Homogeneous
end Ordered.FiniteParts.Flux
end
