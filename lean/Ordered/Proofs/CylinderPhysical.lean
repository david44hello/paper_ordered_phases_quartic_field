-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderRotation
public import Ordered.Proofs.CylinderRegion
public import Ordered.Proofs.ProfileAssembly
public import Ordered.Proofs.CylinderDominated
public import Ordered.Proofs.CylinderStrong
public import Ordered.Proofs.Singular

/-! Section 19 on the physical cylinder. The row limits below refer
to convergent differences, never individual values assigned to
divergent integrals. Both the pole and the chord are fixed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Ordered.FiniteParts.Flux
open Curvature Singular
variable {R : ℝ}

namespace Resolution
variable (K : Resolution R)

def north := pole K.physical.pos
def base := origin K.physical.pos
def B := K.physical.diagonal K.north
def J := K.physical.cubic K.north

def four (η : ℝ) :=
  (∫ z in {z : E3 | η < ‖z‖}, yukawaG ‖z‖ ^ 4) -
    (∫ z in {z : E3 | η < ‖z‖}, cylPullbackDensity R z * yukawaG ‖z‖ ^ 4) +
    (∫ b in {b | η < chord K.base b}, (yukawaG (chord K.base b) ^ 4 -
      K.C K.base b ^ 4 - 4 * K.B * K.C K.base b ^ 3) ∂cylMeasure R)

def tri (η : ℝ) :=
  let Q := K.physical.trunc η
  (∫ p : Cyl R × Cyl R, Q K.base p.1 ^ 2 * Q p.1 p.2 ^ 2 * Q p.2 K.base ^ 2
    ∂(cylMeasure R).prod (cylMeasure R)) -
      (∫ p in eucTriCutoff η, euclideanTriangleIntegrand p)

structure Limits (F G : LocalRows) : Prop where
  diag : G.γ - F.γ = K.B
  cube : G.j - F.j = K.J
  fourth : Tendsto K.four (𝓝[>] 0) (𝓝 (G.h - F.h - 4*K.B*F.j))
  triangle : Tendsto K.tri (𝓝[>] 0) (𝓝 (F.t - G.t))

variable {K} {F G : LocalRows}

theorem yuk_zero (a b : Cyl R) :
    (if chord a b = 0 then 0 else yukawaG (chord a b)) = yukawaG (chord a b) := by
  split
  next h => simp [h,yukawaG]
  rfl

theorem half_zero (a b : Cyl R) :
    (if chord a b = 0 then 0 else exp (-chord a b / 2)/(4*π*chord a b)) =
      halfYuk (chord a b) := by
  split
  next h => simp [h,halfYuk]
  rfl

def Limits.data (h : K.Limits F G) (N : NormalChart K.physical.pos) :
    Section11CylinderKernelData (cylMeasure R) F G R where
  base := K.base
  D := chord
  Fkern := K.C
  d1 p := cylNormalDist R p.1 0
  d2 p := cylNormalDist R p.2 0
  d3 p := cylNormalDist R p.1 p.2
  CR := 3/(2*R^2)
  r0 := 1/3
  cLo := 1/2
  cHi := 2
  BR1 := K.B
  JR1 := K.J
  cfp := Homogeneous.fp
  c0 := 1/(2*π)
  c1 := √rowConstant
  c2 := 1
  c83 := Flux.c83
  c2h := Flux.c2h
  c83h := Flux.c83h
  fourthExclErr := fun _ => 0
  hR := K.radius
  hcfp := by unfold Homogeneous.fp; positivity
  hc0 := by positivity
  hc1 := sqrt_nonneg _
  hc2 := zero_le_one
  hc83 := zero_le_one.trans (le_max_left _ _)
  hc2h := zero_le_one.trans (le_max_left _ _)
  hc83h := zero_le_one.trans (le_max_left _ _)
  hdiag := h.diag
  hcube := h.cube
  hfp_bound := K.physical.parts K.north
  hD_nn _ _ := cylDist_nonneg ..
  hD_symm := chord_symm
  hD_meas := chord_meas R
  hFkern_nn := K.positive
  hFkern_symm := K.sym
  hFkern_meas := K.joint
  hsup := K.physical.sup
  hnear p hp _ := K.near K.north p hp
  hL2_F := K.physical.cut_sq
  hL2_U a := by simp_rw [yuk_zero]; exact yuk_sq K.physical.pos a
  hL83_F := K.physical.cut_p
  hL83_U a := by simp_rw [yuk_zero]; exact yuk_p K.physical.pos a
  hL2_half a := by simp_rw [half_zero]; exact half_sq K.physical.pos a
  hL83_half a := by
    simp_rw [half_zero]
    exact halfBound K.physical.pos a (show 2 ≤ (8/3:ℝ) by norm_num) (by norm_num)
  h52_dom hη := annulus_bound K.physical.pos K.base hη
  hfourth_excl_o1 := tendsto_const_nhds
  hfourth_limit := by simpa only [add_zero] using! h.fourth
  hchart_cutoffs := smoothChartEdgeCutoffs_cylNormalDist K.radius
  hmid_homog_cutoff hη := ⟨K.base,(K.physical.exchange_integral hη K.base).le,
    K.physical.opposite_int hη K.base⟩
  hU_tri_decomp hη := N.decompose hη
  htri_limit := h.triangle

end Resolution
end Ordered.FiniteParts.Flux
end
