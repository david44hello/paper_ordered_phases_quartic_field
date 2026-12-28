-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderSwap
public import Ordered.Proofs.CylinderRowsPhysical

/-! Section 19. Positive cutoffs keep all triangle factors bounded.
Two square-integrable incident rows suffice for integrability on the
product cylinder. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.FiniteParts.Flux
open Curvature

variable {R η : ℝ}

def edge (η : ℝ) (x y : Cyl R) :=
  if η < chord x y then yukawaG (chord x y) else 0

theorem edge_meas (R η : ℝ) :
    Measurable (Function.uncurry (edge (R := R) η)) := by
  have hm := chord_meas R
  have hy : Measurable yukawaG := by unfold yukawaG; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hm) (hy.comp hm) measurable_const

theorem edge_nn (η : ℝ) (x y : Cyl R) : 0 ≤ edge η x y := by
  unfold edge; split
  · exact yuk_pos (cylDist_nonneg ..)
  exact le_rfl

theorem edge_sq (hR : 0 < R) (a : Cyl R) (η : ℝ) :
    Integrable (fun b => edge η a b ^ 2) (cylMeasure R) := by
  have h : MeasurableSet {b | η < chord a b} :=
    measurableSet_lt measurable_const (chord_at _)
  have hi := (yuk_sq hR a).1.indicator h
  exact hi.congr (ae_of_all _ fun b => by
    by_cases hb : η < chord a b <;> simp [edge,hb,indicator])

namespace Homogeneous
variable (K : Homogeneous R)

def trunc (η : ℝ) (x y : Cyl R) := if η < chord x y then K.C x y else 0

theorem trunc_nn (η : ℝ) (x y : Cyl R) : 0 ≤ K.trunc η x y := by
  unfold trunc; split
  · exact K.positive _ _
  exact le_rfl

theorem trunc_meas (η : ℝ) :
    Measurable (Function.uncurry (K.trunc η)) :=
  Measurable.ite (measurableSet_lt measurable_const (chord_meas R)) K.joint measurable_const

theorem trunc_sq (η : ℝ) (a : Cyl R) :
    Integrable (fun b => K.trunc η a b ^ 2) (cylMeasure R) := by
  have h : MeasurableSet {b | η < chord a b} :=
    measurableSet_lt measurable_const (chord_at _)
  have hi := (K.sq a).indicator h
  exact hi.congr (ae_of_all _ fun b => by
    by_cases hb : η < chord a b <;> simp [trunc,hb,indicator])

def delta (η : ℝ) (a b : Cyl R) :=
  |K.trunc η a b - edge η a b| * (K.trunc η a b + edge η a b)

theorem delta_eq (η : ℝ) (a b : Cyl R) :
    K.delta η a b = |K.trunc η a b ^ 2 - edge η a b ^ 2| := by
  rw [show K.trunc η a b ^ 2 - edge η a b ^ 2 = (K.trunc η a b - edge η a b) *
      (K.trunc η a b + edge η a b) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (K.trunc_nn η a b) (edge_nn η a b))]
  rfl

theorem delta_int (η : ℝ) (a : Cyl R) : Integrable (K.delta η a) (cylMeasure R) := by
  simp_rw [show K.delta η a = fun b => |K.trunc η a b ^ 2 - edge η a b ^ 2| from
    funext (K.delta_eq η a)]
  exact ((K.trunc_sq η a).sub (edge_sq K.pos a η)).abs

theorem delta_meas (η : ℝ) :
    Measurable (Function.uncurry (K.delta η)) :=
  ((K.trunc_meas η).sub (edge_meas R η)).abs.mul
    ((K.trunc_meas η).add (edge_meas R η))

theorem trunc_bound (hη : 0 < η) (x y : Cyl R) :
    K.trunc η x y ≤ 1 + 1/(4*π*η) := by
  unfold trunc
  split
  next h =>
    have hd := hη.trans h
    have he := (abs_le.mp (K.cut_diff x y)).2
    rw [cut,ite_eq_right hd.ne'] at he
    have hh : yukawaG (chord x y) ≤ 1/(4*π*η) :=
      (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
        (show 0 ≤ 4*π*chord x y by positivity)).trans
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left h.le (by positivity)))
    linarith
  positivity

theorem separated {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {f g : X → ℝ} {k : X → X → ℝ} {c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hk : Measurable (Function.uncurry k)) (h : ∀ x y, |k x y| ≤ c) :
    Integrable (fun p : X × X => f p.1 * k p.1 p.2 * g p.2) (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : X × X => f p.1 * k p.1 p.2 * g p.2) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_fst.mul hk.aestronglyMeasurable).mul
      hg.aestronglyMeasurable.comp_snd
  refine ((hf.abs.mul_prod hg.abs).const_mul c).mono' hm ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h p.1 p.2) (abs_nonneg _))
    (abs_nonneg _)).trans_eq (by ring)

theorem incident (hη : 0 < η) (a : Cyl R) :
    Integrable (fun p : Cyl R × Cyl R =>
      K.delta η a p.1 * K.trunc η p.1 p.2 ^ 2 * edge η p.2 a ^ 2)
      ((cylMeasure R).prod (cylMeasure R)) := by
  let c := 1 + 1/(4*π*η)
  have he (x : Cyl R) : edge η x a = edge η a x := by rw [edge,edge,chord_symm x a]
  simp_rw [he]
  refine separated (k := fun x y => K.trunc η x y ^ 2) (c := c^2)
    (K.delta_int η a) (edge_sq K.pos a η) ((K.trunc_meas η).pow_const 2) ?_
  intro x y
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (K.trunc_nn _ _ _) (K.trunc_bound hη x y) 2

end Homogeneous
end Ordered.FiniteParts.Flux
end
