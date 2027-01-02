-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderChartProduct
public import Ordered.Proofs.CylinderTriangleDiff

/-! Remove exclusions in the exterior of the normal ball by domination with the uncut tail. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Chart
open Curvature Singular

variable {R η : ℝ}

open Homogeneous

def full (a : Cyl R) (p : Cyl R × Cyl R) :=
  yukawaG (chord a p.1)^2 * yukawaG (chord p.1 p.2)^2 * yukawaG (chord p.2 a)^2

def square (hR : 0 < R) := face hR ×ˢ face hR

theorem square_meas (hR : 0 < R) : MeasurableSet (square hR) :=
  (meas_face hR).prod (meas_face hR)

theorem full_tail (hR : 0 < R) :
    IntegrableOn (full (origin hR)) (square hR)ᶜ ((cylMeasure R).prod (cylMeasure R)) := by
  let k (a b : Cyl R) := if chord a b = 0 then 0 else exp (-chord a b/2)/(4*π*chord a b)
  have hs (a : Cyl R) : Integrable (fun b => k a b ^ 2) (cylMeasure R) ∧
      (∫ b, k a b ^ 2 ∂cylMeasure R) ≤ c2h ^ 2 := by
    unfold k
    simp_rw [Resolution.half_zero]
    exact half_sq hR a
  have hp (a : Cyl R) : Integrable (fun b => k a b ^ p83) (cylMeasure R) ∧
      (∫ b, k a b ^ p83 ∂cylMeasure R) ≤ c83h ^ p83 := by
    unfold k
    simp_rw [Resolution.half_zero]
    exact halfBound hR a (show 2 ≤ p83 by unfold p83; norm_num) (by unfold p83; norm_num)
  have h := (cylinder_U_triangle_exponential_tail_continuum (cylMeasure R) chord
    (fun _ _ => 1) (fun _ _ => cylDist_nonneg ..) chord_symm (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ _ => rfl) (chord_meas R) measurable_const
    (show 0 < R/5 by positivity) (show 0 ≤ c2h from zero_le_one.trans (le_max_left _ _))
    (show 0 ≤ c83h from zero_le_one.trans (le_max_left _ _))
    (fun x => (hs x).1) (fun x => (hs x).2) (fun x => (hp x).1)
    (fun x => (hp x).2) (origin hR)).1
  simp only [one_mul,Resolution.yuk_zero] at h
  exact h.mono_set (far hR)

theorem restricted (a : Cyl R) (η : ℝ) :
    {p | η < least a p}.indicator (full a) = triangle η a := by
  ext p
  by_cases h : η < chord a p.1 <;> by_cases h' : η < chord p.1 p.2 <;>
    by_cases h'' : η < chord p.2 a <;>
    simp [indicator,least,lt_min_iff,full,triangle,edge,h,h',h'']

def rem (hR : 0 < R) (η : ℝ) :=
  ∫ p in (square hR)ᶜ, triangle η (origin hR) p ∂(cylMeasure R).prod (cylMeasure R)

theorem rem_limit (hR : 0 < R) : Tendsto (rem hR) (𝓝[>] 0) (𝓝 (rem hR 0)) := by
  have he (η : ℝ) : rem hR η =
      ∫ p in {p | η < least (origin hR) p}, full (origin hR) p
        ∂((cylMeasure R).prod (cylMeasure R)).restrict (square hR)ᶜ := by
    unfold rem
    rw [← restricted,integral_indicator (measurableSet_lt measurable_const (least_meas _))]
  rw [he 0]
  exact (removal (least_meas (origin hR)) (full_tail hR).integrableOn).congr
    (fun η => (he η).symm)

theorem local_eq (hR : 0 < R) (η : ℝ) :
    (∫ p in square hR, triangle η (origin hR) p ∂(cylMeasure R).prod (cylMeasure R)) =
      ∫ p in admissible R η ∩ region R, normalWeight R p := by
  rw [square,product hR _ (triangle_meas _ _)]
  simp_rw [pull_triangle]
  rw [setIntegral_indicator (admissible_meas R η),inter_comm]

end Ordered.FiniteParts.Flux.Chart
end
