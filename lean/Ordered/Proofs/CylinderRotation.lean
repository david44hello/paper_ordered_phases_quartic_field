-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderNormal
public import Ordered.Proofs.CylinderSwap

/-! Both cutoff triangle integrals are absolutely convergent. Exchange
two vertices at fixed first integration variable, then swap integrals.
This avoids any measurable choice of a family of reflections. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace Ordered.FiniteParts.Flux
open Curvature
variable {R η : ℝ}

theorem edge_swap (η : ℝ) (a b x y : Cyl R) :
    edge η (exchange a b x) (exchange a b y) = edge η x y := by
  unfold edge
  rw [exchange_distance]

namespace Homogeneous
variable (K : Homogeneous R)

theorem trunc_swap (η : ℝ) (a b x y : Cyl R) :
    K.trunc η (exchange a b x) (exchange a b y) = K.trunc η x y := by
  unfold trunc
  rw [exchange_distance,K.exchange_green]

theorem delta_swap (η : ℝ) (a b x y : Cyl R) :
    K.delta η (exchange a b x) (exchange a b y) = K.delta η x y := by
  unfold delta
  rw [K.trunc_swap,edge_swap]

def opposite (η : ℝ) (a : Cyl R) (p : Cyl R × Cyl R) :=
  edge η a p.1 ^ 2 * K.delta η p.1 p.2 * K.trunc η p.2 a ^ 2

theorem trunc_symm (η : ℝ) (x y : Cyl R) : K.trunc η x y = K.trunc η y x := by
  unfold trunc
  rw [chord_symm x y,K.sym x y]

theorem opposite_int (hη : 0 < η) (a : Cyl R) :
    Integrable (K.opposite η a) ((cylMeasure R).prod (cylMeasure R)) := by
  let c := 1/(4*π*η)
  unfold opposite
  simp_rw [K.trunc_symm η _ a]
  refine separated (k := K.delta η) (c := (1+c)^2+c^2)
    (edge_sq K.pos a η) (K.trunc_sq η a) (K.delta_meas η) ?_
  intro x y
  rw [K.delta_eq,abs_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
  exact add_le_add (pow_le_pow_left₀ (K.trunc_nn ..) (K.trunc_bound hη _ _) _)
    (pow_le_pow_left₀ (edge_nn ..) (edge_bound hη _ _) _)

theorem exchange_integral (hη : 0 < η) (a : Cyl R) :
    (∫ p, K.opposite η a p ∂(cylMeasure R).prod (cylMeasure R)) =
    ∫ p : Cyl R × Cyl R, K.delta η a p.1 * K.trunc η p.1 p.2 ^ 2 * edge η p.2 a ^ 2
      ∂(cylMeasure R).prod (cylMeasure R) := by
  refine (integral_prod _ (K.opposite_int hη a)).trans
    (Eq.trans ?_ (integral_prod_symm _ (K.incident hη a)).symm)
  apply integral_congr_ae
  filter_upwards with x
  let g := fun y => K.delta η a y * K.trunc η y x ^ 2 * edge η x a ^ 2
  refine Eq.trans ?_ ((exchange_preserves K.pos a x).integral_comp' g)
  apply integral_congr_ae
  filter_upwards with y
  have h₁ := K.delta_swap η a x x y
  have h₂ := K.trunc_swap η a x y a
  rw [exchange_q] at h₁
  rw [exchange_p] at h₂
  have he : edge η x a = edge η a x := by rw [edge,edge,chord_symm x a]
  change edge η a x ^ 2 * K.delta η x y * K.trunc η y a ^ 2 = g (exchange a x y)
  unfold g
  rw [h₁,h₂,he]
  ring

end Homogeneous
end Ordered.FiniteParts.Flux
end
