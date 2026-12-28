-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderFlux
public import Ordered.Proofs.FinitePartsMain

/-! Apply Green's identity away from the pole and shrink the inner
boundary. The pole coefficient and the remainder are both computed
from this identity. The kernel need only be continuous near the
excluded point. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace Ordered.FiniteParts.Flux
variable {R : ℝ} {x : Sphere3 R} {K : Cyl R → ℝ}

def regular (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Ioi 0) ∧ ∃ C : ℝ, ∀ t ≥ 1,
    |f t| + |deriv f t| ≤ C * Real.exp (-t)

theorem profile_regular : regular yukawaProfile := by
  refine ⟨?_,3/(4*π),?_⟩
  · exact (show ContDiffOn ℝ 2 (fun t : ℝ => Real.exp (-t)) (Ioi 0) by fun_prop).div
      (show ContDiffOn ℝ 2 (fun t : ℝ => 4 * π * t) (Ioi 0) by fun_prop)
      (fun t ht => mul_ne_zero (by positivity) (show 0 < t from ht).ne')
  intro t ht
  have hp := zero_lt_one.trans_le ht
  rw [derivative hp,yukawaProfile,neg_mul,neg_div,abs_neg,
    abs_of_pos (by positivity),abs_of_pos (by positivity)]
  field_simp
  nlinarith

def helmholtz (x : Sphere3 R) (f : ℝ → ℝ) (y : Cyl R) :=
  let d := distance x y
  let A := metricFactor x y
  f d - (A * deriv (deriv f) d + (2*A/d - d/(4*R^2)) * deriv f d)

theorem equation (hR : 0 < R) (x : Sphere3 R) :
    helmholtz x yukawaProfile =ᵐ[cylMeasure R]
      fun y => FError R y.1 (x : E3) (y.2 : E3) := by
  filter_upwards [cylDist_pos_ae hR x] with y hy
  exact yukawaProfile_cylinder_helmholtz (A := metricFactor x y) hR.ne' hy.ne'

theorem remove_ball (hR : 0 < R) (x : Sphere3 R) {F : Cyl R → ℝ}
    (hi : Integrable F (cylMeasure R)) :
    Tendsto (fun r => ∫ y in {y | r < distance x y}, F y ∂cylMeasure R)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, F y ∂cylMeasure R)) := by
  have hd : Measurable (distance x) := by
    unfold distance cylDist cylDistSq
    fun_prop
  have hm (r : ℝ) : MeasurableSet {y | r < distance x y} :=
    measurableSet_lt measurable_const hd
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖F y‖) (Eventually.of_forall fun r => (hi.indicator (hm r)).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae_of_all _ fun y => norm_indicator_le_norm_self _ _) hi.norm ?_
  filter_upwards [cylDist_pos_ae hR x] with y hy
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)] with r hr
  exact (indicator_of_mem (show y ∈ {z | r < distance x z} from hr) F).symm

/-- Green identity on the exterior of D ≤ r, tested only against
ordinary smooth radial profiles. The surface coordinates absorb the
coarea factor. The second flux is the average normal derivative of the
Green function with the area factor divided out. -/
structure Exterior (x : Sphere3 R) (p : Cyl R) (K : Cyl R → ℝ) where
  shell : Shell x
  normal : ℝ → ℝ
  bounded : ∃ M : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), |normal r| ≤ M
  law : ∀ f : ℝ → ℝ, regular f → Integrable (fun y => K y * helmholtz x f y) (cylMeasure R) →
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      f (distance x p) =
        (∫ y in {y | r < distance x y}, K y * helmholtz x f y ∂cylMeasure R) +
        (-(4*π*r^2) * deriv f r) * shell.avg (fun y => K y * density x y) r -
        (4*π*r^2 * f r) * normal r

theorem Exterior.identity {p : Cyl R} (hR : 0 < R) (e : Exterior x p K)
    (hm : Measurable K) (hi : Integrable (fun y => K y^2) (cylMeasure R))
    (hc : ContinuousAt K (0,x)) :
    UKernel R p.1 (x:E3) (p.2:E3) - K (0,x) =
      ∫ y, K y * FError R y.1 (x:E3) (y.2:E3) ∂cylMeasure R := by
  have hi' := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hj := (memLp_two_iff_integrable_sq (measurable_ferror_cyl x).aestronglyMeasurable).mpr
    (ferror_sq_integrable_and_le hR x).1
  have he : (fun y => K y * helmholtz x yukawaProfile y) =ᵐ[cylMeasure R]
      (fun y => K y * FError R y.1 (x:E3) (y.2:E3)) := by
    filter_upwards [equation hR x] with y hy using congrArg (K y * ·) hy
  have hh := (hi'.integrable_mul hj).congr he.symm
  have hmain := e.shell.avg_limit hR (hm.mul (continuous_density x).measurable)
    (hc.mul (continuous_density x).continuousAt)
  rw [Pi.mul_apply,center hR,mul_one] at hmain
  obtain ⟨M,hM⟩ := e.bounded
  have hrem : Tendsto (fun r => (4*π*r^2 * yukawaProfile r) * e.normal r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have ht := remainder.norm.mul_const M
    rw [norm_zero,zero_mul] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [hM] with r hr
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  have ht := ((remove_ball hR x hh).add (principal.mul hmain)).sub hrem
  rw [one_mul,sub_zero,integral_congr_ae he] at ht
  have eid := tendsto_nhds_unique (tendsto_const_nhds
    (x := yukawaProfile (distance x p)))
    (ht.congr' ((e.law _ profile_regular hh).mono fun _ heq => heq.symm))
  exact sub_eq_iff_eq_add.mpr eid

/-- Data for the unweighted cylinder before the local comparison.
The L² row estimate uses the spherical harmonic normalization. -/
structure Green (R : ℝ) where
  C : Cyl R → Cyl R → ℝ
  meas : ∀ p, Measurable (C p)
  sym : ∀ p q, C p q = C q p
  rot : ∀ (L : E3 ≃ₗᵢ[ℝ] E3) (p q : Cyl R),
    C (p.1, linearIsometrySphereEquiv R L p.2)
      (q.1, linearIsometrySphereEquiv R L q.2) = C p q
  sq : ∀ p, Integrable (fun q => (C p q) ^ 2) (cylMeasure R)
  harmonics : ∀ p,
    (∫ q, (C p q) ^ 2 ∂cylMeasure R) ≤
      (1 / (16 * π * R ^ 2)) *
        ∑' j : ℕ, (2 * (j:ℝ) + 1) / (1 + (j:ℝ) * (j+1) / R^2) ^ ((3:ℝ)/2)
  strong : ∀ p, Tendsto (fun p' => ∫ q, (C p' q - C p q)^2 ∂cylMeasure R) (𝓝 p) (𝓝 0)
  away : ∀ p y, p ≠ y → ContinuousAt (C p) y
  exterior : ∀ (x : Sphere3 R) (p : Cyl R), p ≠ (0,x) → Nonempty (Exterior x p (C p))

def Green.kernel (g : Green R) (hR : 0 < R) : CylinderGreenKernel R where
  kernel := g.C
  row_measurable := g.meas
  symm := g.sym
  rot_invariant := g.rot
  row_sq_integrable := g.sq
  row_sq_integral_le := g.harmonics
  row_l2_continuous := g.strong
  ukernel_sub_eq_resolvent_ferror x p hp := by
    rw [g.sym (0,x) p]
    exact (g.exterior x p hp).some.identity hR (g.meas p) (g.sq p) (g.away p _ hp)

end Ordered.FiniteParts.Flux
end
