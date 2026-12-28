-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderSource

/-! On a small chord ball the conformal volume has the same leading constant as Euclidean volume. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Cap

variable {R r : ℝ} {x : Sphere3 R} {p : Cyl R}

def disk (x : Sphere3 R) (r : ℝ) := {q | distance x q ≤ r}
def transform (q : Cyl R) := pFactor R q.1 • (q.2:E3)
def conformal (q : Cyl R) := pFactor R q.1 ^ 3
def mass (x : Sphere3 R) (r : ℝ) := ∫ q in disk x r, conformal q ∂cylMeasure R
def constant := π*4/3

theorem measure_disk (x : Sphere3 R) (r : ℝ) : MeasurableSet (disk x r) := by
  have h : Continuous (distance x) := by unfold distance cylDist cylDistSq; fun_prop
  exact measurableSet_le h.measurable measurable_const

theorem near (hR : 0 < R) (hp : p ∈ disk x r) : dist p (0,x) ≤ r :=
  (dist_le hR x p).trans hp

theorem ball_vol (z : E3) (hr : 0 ≤ r) :
    volume.real (ball z r) = r^3 * constant := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem image (hR : 0 < R) (x : Sphere3 R) (r : ℝ) :
    mass x r = volume.real (transform '' disk x r) := by
  have h := setIntegral_cylinder_to_euclidean hR (measure_disk x r) (fun _ => 1)
  simpa only [mul_one, setIntegral_const,smul_eq_mul] using! h

theorem upper (hR : 0 < R) (x : Sphere3 R) (_hr : 0 < r) :
    transform '' disk x r ⊆ closedBall (x:E3) (r * exp (r/(2*R))) := by
  rintro _ ⟨q,hq,rfl⟩
  rw [mem_closedBall,dist_eq_norm]
  have he : ‖transform q - (x:E3)‖ = √(pFactor R q.1) * distance x q := by
    simpa using! euclidean_dist_scaled_eq hR zero_le_one q.1
      (mem_sphere_zero_iff_norm.mp x.property) (mem_sphere_zero_iff_norm.mp q.2.property)
  have hq' : q.1 ≤ r :=
    (le_abs_self _).trans ((abs_time_le_cylDist hR q.1 x q.2).trans hq)
  have hp : √(pFactor R q.1) = exp (q.1/(2*R)) := by
    rw [pFactor,← Real.sqrt_sq (Real.exp_pos (q.1/(2*R))).le]
    congr 1
    rw [sq,← exp_add]
    congr 1
    ring
  rw [he,hp,mul_comm r]
  exact mul_le_mul (exp_le_exp.mpr (div_le_div_of_nonneg_right hq' (by positivity)))
    hq (cylDist_nonneg ..) (exp_pos _).le

theorem lower (hR : 0 < R) (x : Sphere3 R) (hr : 0 < r) (hr' : r ≤ R/2) :
    ball (x:E3) (r * √(1-r/R)) ⊆ transform '' disk x r := by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,mem_sphere_zero_iff_norm.mp x.property] at hz
    have hs : √(1-r/R) ≤ 1 := sqrt_le_one.mpr (by linarith [div_pos hr hR])
    linarith [mul_le_mul_of_nonneg_left hs hr.le]
  obtain ⟨q,hq⟩ := (cylToNonzero R hR).surjective (⟨z,hn⟩ : ({(0:E3)}ᶜ : Set E3))
  have he : transform q = z := (cylToNonzero_coe hR q).symm.trans (congrArg Subtype.val hq)
  refine ⟨q,?_,he⟩
  change distance x q ≤ r
  rw [← he] at hz
  exact le_of_not_gt fun h =>
    (not_lt_of_ge ((euclidean_sandwich_of_cylDist hR hr hr' x q.2).2 h.le)) hz

theorem scaled (hR : 0 < R) (x : Sphere3 R) :
    Tendsto (fun r => mass x r / r^3) (𝓝[>] 0) (𝓝 constant) := by
  have hl : Tendsto (fun r => √(1-r/R)^3 * constant) (𝓝[>] 0) (𝓝 constant) := by
    simpa using (show Continuous (fun r => √(1-r/R)^3 * constant) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hu : Tendsto (fun r => exp (r/(2*R))^3 * constant) (𝓝[>] 0) (𝓝 constant) := by
    simpa using (show Continuous (fun r => exp (r/(2*R))^3 * constant) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hR))] with r hr h
    have hr : 0 < r := hr
    have hs := upper hR x hr
    have hn : volume (transform '' disk x r) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono hs) (measure_closedBall_lt_top ..)).ne
    rw [image hR,le_div_iff₀ (by positivity : 0 < r^3)]
    exact le_trans (le_of_eq (by rw [ball_vol _ (by positivity : 0 ≤ r * √(1-r/R))];ring))
      (measureReal_mono (lower hR x hr (le_of_lt h)) hn)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  rw [image hR,div_le_iff₀ (by positivity : 0 < r^3)]
  refine (measureReal_mono (upper hR x hr) (measure_closedBall_lt_top ..).ne).trans_eq ?_
  rw [measureReal_def,Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
    ball_vol _ (by positivity)]
  ring

end Ordered.FiniteParts.Flux.Cap
end
