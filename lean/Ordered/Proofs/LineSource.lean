-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalk

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset MeasureTheory Real Thermal FiniteParts

/-! ## The line resolvent with source at the origin

The evolution in the second spatial variable follows from symmetry for
positive heat times. At zero we need only right continuity. The integral
at infinity vanishes by the pointwise mesh bound.
-/

variable {I : Type} [Fintype I] {ε v : ℝ}

private def damp (H : ProductHeatData I) (v : ℝ) (x y : I) (n : ℤ) (u : ℝ) :=
  exp (-v*u) * H.pProd u x y n

private theorem damp_bound (H : ProductHeatData I) (v : ℝ) (x y : I) (n : ℤ)
    {u : ℝ} (hu : 0 < u) :
    ‖damp H v x y n u‖ ≤ (H.ε * H.w y)⁻¹ * exp (-v*u) := by
  have hp : 0 ≤ H.pProd u x y n :=
    mul_nonneg (H.hpTime_nn u hu n) (H.hpSpace_nn u hu x y)
  rw [damp, Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hp), mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_right (H.pProd_le_inv_mesh hu x y n) (exp_pos _).le

theorem abs_lineGreen_le (H : ProductHeatData I) (hv : 0 < v) (x y : I) (n : ℤ) :
    |H.lineGreen v x y n| ≤ (H.ε * H.w y)⁻¹ / v := by
  rw [← Real.norm_eq_abs, ProductHeatData.lineGreen]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_neg_mul_Ioi hv 0).const_mul (H.ε * H.w y)⁻¹) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact damp_bound H v x y n hu
  · rw [integral_const_mul, integral_exp_neg_mul_Ioi hv, mul_zero, exp_zero, ← mul_div_assoc,
      mul_one]

private theorem damp_limit (H : ProductHeatData I) (hv : 0 < v) (x y : I) (n : ℤ) :
    Tendsto (fun u => -damp H v x y n u) atTop (𝓝 0) := by
  have ht := (tendsto_exp_neg_mul_atTop hv).const_mul (H.ε * H.w y)⁻¹
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [norm_neg]
  exact damp_bound H v x y n hu

variable [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {C : ℝ}

/-- For fixed mesh and target site, the same inverse cell volume
bounds the unit-mass Green function at every integer offset. -/
theorem bounded (he : 0 < ε) (h : SpatialGraphHeat w L p C) (x y : I) :
    ∃ B : ℝ, ∀ n : ℤ, |(productHeatData he h).lineGreen 1 x y n| ≤ B :=
  ⟨(ε * w y)⁻¹, fun n => by
    simpa only [div_one] using! abs_lineGreen_le (productHeatData he h) zero_lt_one x y n⟩

private theorem right_deriv (h : SpatialGraphHeat w L p C) (x y : I) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt (fun r => p r x y) (-matAct L (fun z => p u x z) y) u := by
  have hd := h.hasDeriv y x u
  rw [show (fun z => p u z x) = (fun z => p u x z) from
    funext fun z => h.symm u hu.le z x] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with r hr
  exact h.symm r hr.le x y

private def rhs (H : ProductHeatData I) (L : I → I → ℝ) (v : ℝ)
    (x y : I) (n : ℤ) (u : ℝ) :=
  v * damp H v x y n u +
    (∑ z, L y z * damp H v x z n u) +
    (2 * damp H v x y n u - damp H v x y (n+1) u - damp H v x y (n-1) u) / H.ε^2

private theorem damp_deriv (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (v : ℝ) (x y : I) (n : ℤ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun r => -damp (productHeatData he h) v x y n r)
      (rhs (productHeatData he h) L v x y n u) u := by
  have hd := ((((hasDerivAt_id' u).const_mul (-v)).exp).mul
    ((heat_deriv he hu n).mul (right_deriv h x y hu))).neg
  apply hd.congr_deriv
  have hsum : (∑ z, L y z * damp (productHeatData he h) v x z n u) =
      exp (-v*u) * heat ε u n * matAct L (fun z => p u x z) y := by
    rw [matAct, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    change L y z * (exp (-v*u) * (heat ε u n * p u x z)) = _
    ring
  rw [rhs, hsum]
  simp only [damp, ProductHeatData.pProd, productHeatData, diffusion, Pi.mul_apply]
  ring

private theorem damp_initial (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (v : ℝ) (x y : I) (n : ℤ) :
    ContinuousWithinAt (fun r => -damp (productHeatData he h) v x y n r) (Set.Ici 0) 0 := by
  have h₁ : Continuous (fun r => exp (-v*r)) := by fun_prop
  exact (h₁.continuousWithinAt.mul ((initial_deriv he n).continuousWithinAt.mul
    (h.hasDeriv x y 0).continuousAt.continuousWithinAt)).neg

private theorem damp_zero (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (v : ℝ) (x y : I) (n : ℤ) :
    damp (productHeatData he h) v x y n 0 =
      if x = y ∧ n = 0 then (ε*w x)⁻¹ else 0 := by
  change exp (-v*0) * (heat ε 0 n * p 0 x y) = _
  rw [heat_zero he, h.p_zero, mul_zero, exp_zero, one_mul]
  by_cases hx : x = y <;> by_cases hn : n = 0 <;> simp [hx, hn, mul_comm]

omit [DecidableEq I] in
private theorem rhs_integral (H : ProductHeatData I) (L : I → I → ℝ)
    (hv : 0 < v) (x y : I) (n : ℤ) :
    IntegrableOn (rhs H L v x y n) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0:ℝ), rhs H L v x y n u) =
      v * H.lineGreen v x y n + matAct L (fun z => H.lineGreen v x z n) y +
      (2 * H.lineGreen v x y n - H.lineGreen v x y (n+1) -
        H.lineGreen v x y (n-1)) / H.ε^2 := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have hi (z : I) (k : ℤ) : Integrable (damp H v x z k) μ :=
    H.integrableOn_lineGreen_integrand hv x z k
  have ha : Integrable (fun u => v * damp H v x y n u) μ := (hi y n).const_mul _
  have hm (z : I) (_ : z ∈ univ) :
      Integrable (fun u => L y z * damp H v x z n u) μ :=
    (hi z n).const_mul _
  have hb : Integrable (fun u => ∑ z, L y z * damp H v x z n u) μ :=
    integrable_finsetSum _ hm
  have hab : Integrable (fun u => v * damp H v x y n u +
      ∑ z, L y z * damp H v x z n u) μ := ha.add hb
  have hc : Integrable (fun u => 2 * damp H v x y n u - damp H v x y (n+1) u) μ :=
    ((hi y n).const_mul _).sub (hi y _)
  have hd : Integrable (fun u => (2 * damp H v x y n u - damp H v x y (n+1) u -
      damp H v x y (n-1) u) / H.ε^2) μ := (hc.sub (hi y _)).div_const _
  refine ⟨hab.add hd, ?_⟩
  unfold rhs
  rw [integral_add hab hd, integral_add ha hb, integral_const_mul, integral_finsetSum _ hm,
    integral_div, integral_sub hc (hi y (n-1)),
    integral_sub ((hi y n).const_mul _) (hi y (n+1)), integral_const_mul]
  simp_rw [integral_const_mul]
  rfl

/-- Line source identity for any strictly positive mass, with the
spatial Laplacian acting on the second variable. -/
theorem source_mass (he : 0 < ε) (h : SpatialGraphHeat w L p C)
    (hv : 0 < v) (n : ℤ) (x y : I) :
    let H := productHeatData he h
    v * H.lineGreen v x y n + matAct L (fun z => H.lineGreen v x z n) y +
      (2 * H.lineGreen v x y n - H.lineGreen v x y (n+1) - H.lineGreen v x y (n-1))/ε^2 =
      if x = y ∧ n = 0 then (ε*w x)⁻¹ else 0 := by
  let H := productHeatData he h
  obtain ⟨hint,hval⟩ := rhs_integral H L hv x y n
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto
    (damp_initial he h v x y n) (fun _ hu => damp_deriv he h v x y n hu)
    hint (damp_limit H hv x y n)
  rw [zero_sub, neg_neg, damp_zero he h] at ht
  exact hval.symm.trans ht

/-- Unit-mass Green kernel on the full time line, normalized by ε times
the site weight at the source. -/
theorem source (he : 0 < ε) (h : SpatialGraphHeat w L p C) (n : ℤ) (x y : I) :
    let H := productHeatData he h
    H.lineGreen 1 x y n + matAct L (fun z => H.lineGreen 1 x z n) y +
      (2 * H.lineGreen 1 x y n - H.lineGreen 1 x y (n+1) - H.lineGreen 1 x y (n-1))/ε^2 =
      if x = y ∧ n = 0 then (ε*w x)⁻¹ else 0 := by
  simpa only [one_mul] using source_mass he h zero_lt_one n x y

end Ordered.LineWalk
