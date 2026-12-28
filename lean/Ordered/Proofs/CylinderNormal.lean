-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderEdges
public import Ordered.Proofs.Singular.MismatchedCutoffs

/-! Section 19. In the normal chart the three chord cutoffs are
literal pullbacks. The part outside the chart is an integral on
the region of a large edge. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
namespace Ordered.FiniteParts.Flux
open Curvature Singular

variable {R η : ℝ}

def normal (hR : 0 < R) (z : E3) : Cyl R :=
  (z 0,⟨sphereExpMap R z,mem_sphere_zero_iff_norm.mpr (norm_sphereExpMap hR z)⟩)

def pole (hR : 0 < R) := (normal hR 0).2
def origin (hR : 0 < R) : Cyl R := (0,pole hR)

theorem pull_chord (hR : 0 < R) (z w : E3) :
    chord (normal hR z) (normal hR w) = cylNormalDist R z w := by
  change cylDist R (w 0-z 0) (sphereExpMap R z) (sphereExpMap R w) = _
  unfold cylDist cylDistSq cylNormalDist
  rw [← neg_sub (z 0) (w 0),neg_div,sinh_neg,neg_sq]

def region (R : ℝ) := {p : E3 × E3 | max ‖p.1‖ ‖p.2‖ ≤ R/2}
def admissible (R η : ℝ) :=
  chartTriCutoff (fun p => cylNormalDist R p.1 0) (fun p => cylNormalDist R p.2 0)
    (fun p => cylNormalDist R p.1 p.2) η

def triangle (η : ℝ) (a : Cyl R) (p : Cyl R × Cyl R) :=
  edge η a p.1 ^ 2 * edge η p.1 p.2 ^ 2 * edge η p.2 a ^ 2

theorem product_meas {X : Type} [MeasurableSpace X] {U : X → X → ℝ}
    (h : Measurable (Function.uncurry U)) (a : X) :
    Measurable (fun p : X × X => U a p.1 ^ 2 * U p.1 p.2 ^ 2 * U p.2 a ^ 2) := by
  have h1 : Measurable (fun p : X × X => U a p.1) :=
    h.comp (show Measurable (fun p : X × X => (a,p.1)) from
      measurable_const.prodMk measurable_fst)
  have h2 : Measurable (fun p : X × X => U p.2 a) :=
    h.comp (show Measurable (fun p : X × X => (p.2,a)) from
      measurable_snd.prodMk measurable_const)
  exact ((h1.pow_const 2).mul (h.pow_const 2)).mul (h2.pow_const 2)

theorem triangle_meas (η : ℝ) (a : Cyl R) : Measurable (triangle η a) :=
  product_meas (U := edge η) (edge_meas R η) a

theorem edge_bound (hη : 0 < η) (x y : Cyl R) : edge η x y ≤ 1 / (4*π*η) := by
  unfold edge
  split
  next h =>
    have hd := hη.trans h
    exact (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
      (show 0 ≤ 4*π*chord x y by positivity)).trans
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left h.le (by positivity)))
  positivity

theorem triangle_int (hR : 0 < R) (hη : 0 < η) (a : Cyl R) :
    Integrable (triangle η a) ((cylMeasure R).prod (cylMeasure R)) := by
  have he (x : Cyl R) : edge η x a = edge η a x := by rw [edge,edge,chord_symm x a]
  unfold triangle
  simp_rw [he]
  refine Homogeneous.separated (k := fun x y => edge η x y ^ 2) (c := (1/(4*π*η))^2)
    (edge_sq hR a η) (edge_sq hR a η) ((edge_meas R η).pow_const 2) ?_
  intro x y
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (edge_nn _ _ _) (edge_bound hη x y) 2

def normalWeight (R : ℝ) (p : E3 × E3) :=
  normalProductJacobian R p.1 p.2 * ((yukawaG (cylNormalDist R p.1 0))^2 *
    (yukawaG (cylNormalDist R p.2 0))^2 * (yukawaG (cylNormalDist R p.1 p.2))^2)

theorem pull_triangle (hR : 0 < R) (η : ℝ) (p : E3 × E3) :
    normalProductJacobian R p.1 p.2 *
      triangle η (origin hR) (normal hR p.1,normal hR p.2) =
      (admissible R η).indicator (normalWeight R) p := by
  have he : origin hR = normal hR 0 := rfl
  simp only [he,triangle,edge,chord_symm (normal hR 0) (normal hR p.1),pull_chord]
  by_cases h1 : η < cylNormalDist R p.1 0 <;>
    by_cases h2 : η < cylNormalDist R p.2 0 <;>
    by_cases h3 : η < cylNormalDist R p.1 p.2 <;>
    simp [admissible,chartTriCutoff,indicator,normalWeight,h1,h2,h3,mul_assoc,mul_comm,mul_left_comm]

end Ordered.FiniteParts.Flux
end
