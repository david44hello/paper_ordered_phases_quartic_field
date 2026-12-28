-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FiniteParts
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Ordered.Proofs.FinitePartsCylinder

/-! The point source in Section 10. The area element on D = ε is
written in the Euclidean polar coordinate of (q,ρ). The coefficient
of the normal derivative has limit one. Only ordinary Green identities
on domains excluding the pole enter this calculation. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace Ordered.FiniteParts.Flux

abbrev Cyl (R : ℝ) := ℝ × Sphere3 R

def distance {R : ℝ} (x : Sphere3 R) (y : Cyl R) :=
  cylDist R y.1 (x : E3) (y.2 : E3)

def metricFactor {R : ℝ} (x : Sphere3 R) (y : Cyl R) :=
  AFactor R y.1 (inner ℝ (x : E3) (y.2 : E3) / R^2)

def jac (R t : ℝ) := (Real.cosh (t/(2*R)))⁻¹

def density {R : ℝ} (x : Sphere3 R) (y : Cyl R) := metricFactor x y * jac R y.1

variable {R : ℝ}

theorem center (hR : 0 < R) (x : Sphere3 R) : density x (0,x) = 1 := by
  have hx : ‖(x:E3)‖ = R := by simp
  simp [density,metricFactor,AFactor,jac,hx,hR.ne']

theorem continuous_density (x : Sphere3 R) : Continuous (density x) := by
  have h : ∀ y : Cyl R, Real.cosh (y.1/(2*R)) ≠ 0 := fun _ => (Real.cosh_pos _).ne'
  exact (show Continuous (metricFactor x) by unfold metricFactor AFactor; fun_prop).mul
    ((show Continuous (fun y : Cyl R => Real.cosh (y.1/(2*R))) by fun_prop).inv₀ h)

theorem dist_le (hR : 0 < R) (x : Sphere3 R) (y : Cyl R) :
    dist y (0,x) ≤ distance x y := by
  have h := sq_add_norm_sub_sq_le_cylDistSq hR y.1 (x:E3) (y.2:E3)
  rw [Prod.dist_eq, max_le_iff,Real.dist_eq,sub_zero,Subtype.dist_eq,dist_comm,dist_eq_norm]
  exact ⟨abs_time_le_cylDist hR _ _ _, (Real.le_sqrt (norm_nonneg _)
    (cylDistSq_nonneg _ _ _ _)).mpr (by linarith [sq_nonneg y.1])⟩

theorem derivative {r : ℝ} (hr : 0 < r) : deriv yukawaProfile r =
    -(1+r) * Real.exp (-r) / (4 * π * r^2) := by
  have hnum : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-r)) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)
  have hden : HasDerivAt (fun t : ℝ => 4 * π * t) (4*π) r := by
    simpa using (hasDerivAt_id' r).const_mul (4*π)
  unfold yukawaProfile
  refine (hnum.div hden (by positivity)).deriv.trans ?_
  field_simp
  ring

theorem principal :
    Tendsto (fun r : ℝ => -(4*π*r^2) * deriv yukawaProfile r) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => (1+r) * Real.exp (-r)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun r : ℝ => (1+r) * Real.exp (-r)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [derivative hr']
  field_simp

theorem remainder :
    Tendsto (fun r : ℝ => 4*π*r^2 * yukawaProfile r) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r * Real.exp (-r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => r * Real.exp (-r)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi (0:ℝ)) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [yukawaProfile]
  field_simp

/-- A chart of each small level set over the angular probability space.
The factor 4π is kept outside this probability. -/
structure Shell (x : Sphere3 R) where
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : ProbabilityMeasure Ω
  atRadius : ℝ → Ω → Cyl R
  meas : ∀ r, Measurable (atRadius r)
  level : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z, distance x (atRadius r z) = r

attribute [instance] Shell.space

namespace Shell
variable {x : Sphere3 R} (s : Shell x)

def avg (f : Cyl R → ℝ) (r : ℝ) :=
  ∫ z, f (s.atRadius r z) ∂s.ν.toMeasure

theorem avg_limit (hR : 0 < R) {f : Cyl R → ℝ} (hm : Measurable f)
    (hc : ContinuousAt f (0,x)) : Tendsto (s.avg f) (𝓝[>] 0) (𝓝 (f (0,x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  filter_upwards [s.level, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hrδ
  have hb (z) : ‖f (s.atRadius r z) - f (0,x)‖ ≤ ε/2 :=
    (dist_eq_norm _ _).symm.trans_le (h ((dist_le hR x _).trans_lt
      ((hr z).trans_lt hrδ))).le
  have hi : Integrable (fun z => f (s.atRadius r z) - f (0,x)) s.ν.toMeasure :=
    Integrable.of_bound ((hm.comp (s.meas _)).sub measurable_const).aestronglyMeasurable
      _ (ae_of_all _ hb)
  have hf : Integrable (fun z => f (s.atRadius r z)) s.ν.toMeasure := by
    exact (hi.add (integrable_const (f (0,x)))).congr
      (ae_of_all _ fun z => sub_add_cancel _ _)
  have hbound := norm_integral_le_of_norm_le_const (μ := s.ν.toMeasure)
    (f := fun z => f (s.atRadius r z) - f (0,x)) (ae_of_all _ hb)
  rw [integral_sub hf (integrable_const _),integral_const,probReal_univ,one_smul,
    mul_one] at hbound
  rw [dist_eq_norm]
  exact hbound.trans_lt (half_lt_self hε)

end Shell
end Ordered.FiniteParts.Flux
end
