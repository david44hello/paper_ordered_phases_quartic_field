-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderPhysical
public import Ordered.Proofs.CylinderRemoval

/-! Uniform absolute error for the three squared edges at a positive cutoff. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux
open Curvature Singular

variable {R η : ℝ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem restrict_bound {f : X → ℝ} {A : Set X} {b : ℝ}
    (hf : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ b) (hn : ∀ x, 0 ≤ f x)
    (ha : MeasurableSet A) :
    Integrable (A.indicator f) μ ∧ (∫ x, A.indicator f x ∂μ) ≤ b := by
  refine ⟨hf.1.indicator ha,?_⟩
  rw [integral_indicator ha]
  exact (setIntegral_le_integral hf.1 (ae_of_all _ hn)).trans hf.2

namespace Homogeneous
variable (K : Homogeneous R) (a : Cyl R)

def triple (η : ℝ) (p : Cyl R × Cyl R) :=
  K.trunc η a p.1 ^ 2 * K.trunc η p.1 p.2 ^ 2 * K.trunc η p.2 a ^ 2

def residual (a : Cyl R) (p : Cyl R × Cyl R) :=
  K.C a p.1 ^ 2 * K.C p.1 p.2 ^ 2 * K.C p.2 a ^ 2 -
  yukawaG (chord a p.1) ^ 2 * yukawaG (chord p.1 p.2) ^ 2 * yukawaG (chord p.2 a) ^ 2

def least (a : Cyl R) (p : Cyl R × Cyl R) :=
  min (chord a p.1) (min (chord p.1 p.2) (chord p.2 a))

theorem least_meas : Measurable (least a) := by
  unfold least
  simp_rw [chord_symm _ a]
  exact ((chord_at a).comp measurable_fst).min
    ((chord_meas R).min ((chord_at a).comp measurable_snd))

theorem residual_eq (η : ℝ) :
    {p | η < least a p}.indicator (K.residual a) =
      fun p => K.triple a η p - triangle η a p := by
  ext p
  by_cases h : η < chord a p.1 <;> by_cases h' : η < chord p.1 p.2 <;>
    by_cases h'' : η < chord p.2 a <;>
    simp [indicator,least,lt_min_iff,residual,triple,triangle,trunc,edge,h,h',h'']

theorem bound_sq (hη : 0 < η) :
    Integrable (fun b => K.trunc η a b ^ 2) (cylMeasure R) ∧
    (∫ b, K.trunc η a b ^ 2 ∂cylMeasure R) ≤ (1:ℝ)^2 := by
  have h : (fun b => K.trunc η a b ^ 2) =
      {b | η < chord a b}.indicator (fun b => K.cut a b ^ 2) := by
    ext b
    by_cases hh : η < chord a b
    · simp [indicator,cut,trunc,hh,(hη.trans hh).ne']
    · simp [indicator,trunc,hh]
  rw [h]
  exact restrict_bound (K.cut_sq a) (fun _ => sq_nonneg _)
    (measurableSet_lt measurable_const (chord_at a))

theorem bound_p (hη : 0 < η) :
    Integrable (fun b => K.trunc η a b ^ p83) (cylMeasure R) ∧
    (∫ b, K.trunc η a b ^ p83 ∂cylMeasure R) ≤ c83^p83 := by
  have h : (fun b => K.trunc η a b ^ p83) =
      {b | η < chord a b}.indicator (fun b => K.cut a b ^ p83) := by
    ext b
    by_cases hh : η < chord a b
    · simp [indicator,cut,trunc,hh,(hη.trans hh).ne']
    · simp [indicator,trunc,hh,Real.zero_rpow (by unfold p83; norm_num : p83 ≠ 0)]
  rw [h]
  exact restrict_bound (K.cut_p a) (fun b => rpow_nonneg (K.cut_nn a b) _)
    (measurableSet_lt measurable_const (chord_at a))

theorem u_sq (hR : 0 < R) (η : ℝ) :
    Integrable (fun b => edge η a b ^ 2) (cylMeasure R) ∧
    (∫ b, edge η a b ^ 2 ∂cylMeasure R) ≤ (1:ℝ)^2 := by
  have h : (fun b => edge η a b ^ 2) =
      {b | η < chord a b}.indicator (fun b => yukawaG (chord a b) ^ 2) := by
    ext b
    by_cases hh : η < chord a b <;> simp [indicator,edge,hh]
  rw [h]
  exact restrict_bound (yuk_sq hR a) (fun _ => sq_nonneg _)
    (measurableSet_lt measurable_const (chord_at a))

theorem u_p (hR : 0 < R) (η : ℝ) :
    Integrable (fun b => edge η a b ^ p83) (cylMeasure R) ∧
    (∫ b, edge η a b ^ p83 ∂cylMeasure R) ≤ c83^p83 := by
  have h : (fun b => edge η a b ^ p83) =
      {b | η < chord a b}.indicator (fun b => yukawaG (chord a b) ^ p83) := by
    ext b
    by_cases hh : η < chord a b <;>
      simp [indicator,edge,hh,Real.zero_rpow (by unfold p83; norm_num : p83 ≠ 0)]
  rw [h]
  exact restrict_bound (yuk_p hR a) (fun _ => rpow_nonneg (yuk_pos (cylDist_nonneg ..)) _)
    (measurableSet_lt measurable_const (chord_at a))

theorem sq_error (hη : 0 < η) :
    Integrable (fun p => K.triple a η p - triangle η a p) ((cylMeasure R).prod (cylMeasure R)) ∧
    (∫ p, |K.triple a η p - triangle η a p| ∂(cylMeasure R).prod (cylMeasure R)) ≤
      6 * (1/(2*π)) * 1 * c83^4 * R⁻¹^2 := by
  refine triangle_edge_replacement_continuum _ _ _ (K.trunc_nn η) (edge_nn η)
    (K.trunc_symm η) (fun x y => by rw [edge,edge,chord_symm x y])
    (K.trunc_meas η) (edge_meas R η) (by positivity) zero_le_one
    (zero_le_one.trans (le_max_left _ _)) ?_
    (fun x => (K.bound_sq x hη).1) (fun x => (u_sq x K.pos η).1)
    (fun x => (K.bound_sq x hη).2) (fun x => (u_sq x K.pos η).2)
    (fun x => (K.bound_p x hη).1) (fun x => (u_p x K.pos η).1)
    (fun x => (K.bound_p x hη).2) (fun x => (u_p x K.pos η).2) a
    ⟨a,(K.exchange_integral hη a).le,K.opposite_int hη a⟩
  intro x y
  by_cases h : η < chord x y
  · simpa only [trunc,edge,h,↓reduceIte] using K.sup x y (hη.trans h)
  simp only [trunc,edge,h,↓reduceIte,sub_zero,abs_zero]
  positivity

end Homogeneous

end Ordered.FiniteParts.Flux
end
