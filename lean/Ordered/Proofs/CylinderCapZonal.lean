-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderSource

/-! Apply the time derivative and the zonal spherical Laplacian to a function of squared chord distance. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Cap

variable {R r : ℝ} {x : Sphere3 R} {p : Cyl R}

def u (x : Sphere3 R) (q : Cyl R) := inner ℝ (x:E3) (q.2:E3) / R^2
def arg (R t v : ℝ) := 2*R^2 * (cosh (t/R)-v)
def lap (f : ℝ → ℝ → ℝ) (R t v : ℝ) :=
  deriv (deriv (fun s => f s v)) t +
    ((1-v^2) * deriv (deriv (f t)) v - 2*v*deriv (f t) v) / R^2
def test (R : ℝ) (g : ℝ → ℝ) (t v : ℝ) := g (arg R t v)
def op (x : Sphere3 R) (g : ℝ → ℝ) (q : Cyl R) :=
  test R g q.1 (u x q) - lap (test R g) R q.1 (u x q)

theorem arg_eq (hR : 0 < R) (x : Sphere3 R) (q : Cyl R) :
    arg R q.1 (u x q) = distance x q ^ 2 := by
  unfold distance cylDist
  rw [sq_sqrt (cylDistSq_nonneg ..)]
  exact (cylDistSq_eq_cosh_sub_inner hR.ne' _ (mem_sphere_zero_iff_norm.mp x.property)
    (mem_sphere_zero_iff_norm.mp q.2.property)).symm

theorem at_t (hR : 0 < R) (t v : ℝ) :
    HasDerivAt (fun s => arg R s v) (2*R*sinh (t/R)) t := by
  have h := ((((hasDerivAt_id' t).div_const R).cosh).sub_const v).const_mul (2*R^2)
  convert! h using 1
  field_simp

theorem at_v (R t v : ℝ) : HasDerivAt (arg R t) (-(2*R^2)) v := by
  have h := ((hasDerivAt_id' v).const_sub (cosh (t/R))).const_mul (2*R^2)
  convert! h using 1
  ring

theorem twice {g F G : ℝ → ℝ} {z b : ℝ}
    (h : ∀ᶠ y in 𝓝 (F z), HasDerivAt g (deriv g y) y)
    (h2 : HasDerivAt (deriv g) (deriv (deriv g) (F z)) (F z))
    (hF : ∀ y, HasDerivAt F (G y) y) (hG : HasDerivAt G b z) :
    deriv (deriv (g ∘ F)) z =
      deriv (deriv g) (F z) * (G z)^2 + deriv g (F z) * b := by
  have he : deriv (g ∘ F) =ᶠ[𝓝 z] fun y => deriv g (F y) * G y := by
    filter_upwards [(hF z).continuousAt.eventually h] with y hy
    exact (hy.comp y (hF y)).deriv
  rw [he.deriv_eq]
  convert! (((h2.comp z (hF z)).mul hG).deriv) using 1
  simp only [Function.comp_apply]
  ring

theorem formula {g : ℝ → ℝ} (hR : 0 < R) (x : Sphere3 R) (q : Cyl R)
    (h : ContDiffAt ℝ 2 g (distance x q ^ 2)) :
    op x g q = g (distance x q ^ 2) -
      (4 * metricFactor x q * distance x q ^ 2 * deriv (deriv g) (distance x q ^ 2) +
       (6 * metricFactor x q - distance x q ^ 2 / (2*R^2)) * deriv g (distance x q ^ 2)) := by
  rw [← arg_eq hR x q] at h ⊢
  let t := q.1
  let v := u x q
  have h1 : ∀ᶠ y in 𝓝 (arg R t v), HasDerivAt g (deriv g y) y :=
    (h.eventually (by norm_num)).mono fun _ hy =>
      (hy.differentiableAt (by norm_num)).hasDerivAt
  have h2 := (h.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ht : HasDerivAt (fun y => 2*R*sinh (y/R)) (2*cosh (t/R)) t := by
    convert! (((hasDerivAt_id' t).div_const R).sinh.const_mul (2*R)) using 1
    field_simp
  have htv := twice (g := g) (F := fun y => arg R y v)
    (G := fun y => 2*R*sinh (y/R)) h1 h2.hasDerivAt (fun y => at_t hR y v) ht
  have hvv := twice (g := g) (F := arg R t) (G := fun _ => -(2*R^2))
    h1 h2.hasDerivAt (at_v R t) (hasDerivAt_const v _)
  have hv := (h1.self_of_nhds.comp v (at_v R t v)).deriv
  change g (arg R t v) -
    (deriv (deriv (g ∘ (fun y => arg R y v))) t +
    ((1-v^2)*deriv (deriv (g ∘ arg R t)) v - 2*v*deriv (g ∘ arg R t) v)/R^2) = _
  rw [htv,hvv,hv]
  have hh : metricFactor x q = (cosh (t/R)+v)/2 := rfl
  rw [hh]
  change _ = g (arg R t v) - (4 * _ * arg R t v * deriv (deriv g) (arg R t v) +
    (6 * _ - arg R t v / (2 * R^2)) * deriv g (arg R t v))
  generalize deriv (deriv g) (arg R t v) = b
  generalize deriv g (arg R t v) = a
  unfold arg
  simp only [mul_pow,sinh_sq]
  field_simp
  ring

end Ordered.FiniteParts.Flux.Cap
end
