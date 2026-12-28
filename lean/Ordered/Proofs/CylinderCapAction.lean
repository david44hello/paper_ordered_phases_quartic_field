-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCapProfile
public import Ordered.Proofs.CylinderCapZonal
public import Ordered.Proofs.CylinderCapAverage

/-! A bounded continuous numerator for the cap source. Its central value is the reciprocal volume of the unit ball. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Cap

variable {R r : ℝ} {x : Sphere3 R} {p : Cyl R}

def err (x : Sphere3 R) (p : Cyl R) := FError R p.1 (x:E3) (p.2:E3)

def numerator (x : Sphere3 R) (r : ℝ) (q : Cyl R) :=
  r^2 * exp (-r)/(4*π) - (1+r)*exp (-r)/(8*π) *
    (distance x q ^ 2 - r^2 - (6*metricFactor x q - distance x q ^ 2/(2*R^2)))

theorem continuous_num (x : Sphere3 R) :
    Continuous (fun y : ℝ × Cyl R => numerator x y.1 y.2) := by
  unfold numerator metricFactor AFactor distance cylDist cylDistSq
  fun_prop

theorem num_center (hR : 0 < R) (x : Sphere3 R) : numerator x 0 (0,x) * constant = 1 := by
  have he : metricFactor x (0,x) = 1 := by
    have h := center hR x
    simpa [density,jac] using h
  have hz : distance x (0,x) = 0 := by simp [distance,cylDist,cylDistSq]
  rw [numerator,he,hz,constant,neg_zero,exp_zero]
  field_simp
  ring

theorem inner_eq (hR : 0 < R) (hr : 0 < r) (x : Sphere3 R) (q : Cyl R) :
    op x (innerPart r) q = numerator x r q / r^3 := by
  rw [formula hR _ _ (inner_smooth _ _),show deriv (innerPart r) = fun _ => slope r from
    funext (fun _ => (inner_at r _).deriv),deriv_const']
  unfold innerPart numerator slope
  rw [derivative hr,yukawaProfile]
  field_simp
  ring

theorem outer_eq (hR : 0 < R) (hp : 0 < distance x p) :
    op x outer p = err x p := by
  rw [formula hR _ _ (smooth_out (pow_pos hp 2)),outer_value hp,outer_first hp,outer_second hp]
  refine Eq.trans ?_ (yukawaProfile_cylinder_helmholtz (R := R)
    (A := metricFactor x p) (r := distance x p) hR.ne' hp.ne')
  unfold slope
  field_simp
  ring

variable {K : Cyl R → ℝ}

def source (x : Sphere3 R) (K : Cyl R → ℝ) (y : ℝ × Cyl R) := K y.2 * numerator x y.1 y.2

theorem source_meas (x : Sphere3 R) (hm : Measurable K) (r : ℝ) :
    Measurable (fun q => source x K (r,q)) :=
  hm.mul ((continuous_num x).measurable.comp (measurable_const.prodMk measurable_id))

theorem source_cont (hc : ContinuousAt K (0,x)) : ContinuousAt (source x K) (0,0,x) :=
  (hc.comp (f := Prod.snd) (x := ((0:ℝ),(0:ℝ),x)) continuous_snd.continuousAt).mul (continuous_num x).continuousAt

theorem source_limit (hR : 0 < R) (hm : Measurable K) (hc : ContinuousAt K (0,x)) :
    Tendsto (fun r => ∫ q in disk x r, K q * op x (innerPart r) q ∂cylMeasure R)
      (𝓝[>] 0) (𝓝 (K (0,x))) := by
  have h := average hR (source_cont hc) (source_meas x hm)
  rw [source,mul_assoc,num_center hR,mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun q => by
    dsimp only [source]
    rw [inner_eq hR hr,mul_div_assoc])

end Ordered.FiniteParts.Flux.Cap
end
