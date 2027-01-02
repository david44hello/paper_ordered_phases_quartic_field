-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffModes

/-! Section 22. Convolution of the slice field with a small even bump is an
even longitude multiplier. At interior angles it is an integral against a
smooth test function supported in the open half circle. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude

abbrev Bump := ContDiffBump (0:ℝ)

variable (φ : Bump)

def bump (u : ℝ) : ℝ := φ.normed volume u

theorem bump_continuous : Continuous (bump φ) := φ.continuous_normed
theorem bump_nonneg (u : ℝ) : 0 ≤ bump φ u := φ.nonneg_normed u
theorem bump_even (u : ℝ) : bump φ (-u) = bump φ u := φ.normed_neg u
theorem bump_mass : (∫ u, bump φ u) = 1 := φ.integral_normed
theorem bump_integrable : Integrable (bump φ) := φ.integrable_normed

theorem bump_times {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun u => bump φ u * g u) :=
  ((bump_continuous φ).mul hg).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right

def moment (k : ℤ) : ℝ := ∫ u, bump φ u * cos (k*u)

theorem sine_zero (k : ℤ) : (∫ u, bump φ u * sin (k*u)) = 0 := by
  have h := integral_neg_eq_self (fun u => bump φ u * sin (k*u)) volume
  simp only [bump_even,mul_neg,sin_neg,integral_neg] at h
  linarith

def mollifier : Symbol where
  val := moment φ
  even k := by simp only [moment,Int.cast_neg,neg_mul,cos_neg]
  bound k := by
    rw [← bump_mass φ,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (bump_integrable φ) (ae_of_all _ fun u => ?_)
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (bump_nonneg φ u)]
    exact mul_le_of_le_one_right (bump_nonneg φ u) (abs_cos_le_one _)

theorem mollifier_defect (k : ℤ) :
    0 ≤ 1 - mollifier φ k ∧ 1 - mollifier φ k ≤ ((k:ℝ)*φ.rOut)^2/2 := by
  have hi := bump_times φ (g := fun u => cos (k*u)) (by fun_prop)
  have he : 1 - mollifier φ k = ∫ u, bump φ u * (1 - cos (k*u)) := by
    have h := integral_sub (bump_integrable φ) hi
    rw [bump_mass] at h
    refine h.symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  rw [he]
  refine ⟨integral_nonneg fun u => mul_nonneg (bump_nonneg φ u)
    (sub_nonneg.mpr (cos_le_one _)),?_⟩
  have hb (u : ℝ) : bump φ u * (1 - cos (k*u)) ≤ bump φ u * (((k:ℝ)*φ.rOut)^2/2) := by
    by_cases hu : bump φ u = 0
    · rw [hu,zero_mul,zero_mul]
    · have hs : u ∈ Function.support (φ.normed volume) := hu
      rw [φ.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
      refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg φ u)
      have h1 := one_sub_sq_div_two_le_cos (x := (k:ℝ)*u)
      have h2 : ((k:ℝ)*u)^2 ≤ ((k:ℝ)*φ.rOut)^2 := by
        rw [mul_pow,mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg _) hs.le 2
      linarith
  refine (integral_mono (bump_times φ (g := fun u => 1 - cos (k*u)) (by fun_prop))
    ((bump_integrable φ).mul_const _) hb).trans (le_of_eq ?_)
  rw [integral_mul_const,bump_mass,one_mul]

/-- Convolution with a bump fixes the angular modes up to the multiplier. -/
theorem angular_moment (k : ℤ) (θ : ℝ) :
    (∫ u, bump φ u * angular k (θ+u)) = mollifier φ k * angular k θ := by
  change _ = moment φ k * angular k θ
  have hc := bump_times φ (g := fun u => cos (k*u)) (by fun_prop)
  have hs := bump_times φ (g := fun u => sin (k*u)) (by fun_prop)
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · have h1 : ¬ k = 0 := hk.ne
    have h2 : ¬ 0 < k := not_lt.mpr hk.le
    simp only [angular,h1,h2,ite_false]
    have he (u : ℝ) : bump φ u * (√2 * sin (-(k*(θ+u)))) =
        (√2 * sin (-(k*θ))) * (bump φ u * cos (k*u)) -
          (√2 * cos (k*θ)) * (bump φ u * sin (k*u)) := by
      rw [mul_add,sin_neg,sin_neg,sin_add]
      ring
    simp only [he]
    rw [integral_sub (hc.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul,
      sine_zero,moment]
    ring
  · have h := bump_mass φ
    simp [angular,moment,h]
  · have h1 : ¬ k = 0 := hk.ne'
    simp only [angular,h1,hk,ite_false,ite_true]
    have he (u : ℝ) : bump φ u * (√2 * cos (k*(θ+u))) =
        (√2 * cos (k*θ)) * (bump φ u * cos (k*u)) -
          (√2 * sin (k*θ)) * (bump φ u * sin (k*u)) := by
      rw [mul_add,cos_add]
      ring
    simp only [he]
    rw [integral_sub (hc.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul,
      sine_zero,moment]
    ring

/-! ### Test functions at interior angles -/

variable {φ} {ρ θ : ℝ}

theorem shifted_support (θ : ℝ) :
    tsupport (fun t => bump φ (t-θ)) ⊆ Metric.closedBall θ φ.rOut := by
  refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
  have hs : t-θ ∈ Function.support (φ.normed volume) := ht
  rw [φ.support_normed_eq,Metric.mem_ball,dist_zero_right] at hs
  rw [Metric.mem_closedBall,Real.dist_eq]
  exact hs.le

theorem ball_inside (hρ : φ.rOut < ρ) (hθ : θ ∈ Icc ρ (π-ρ)) :
    Metric.closedBall θ φ.rOut ⊆ Ioo 0 π := by
  intro t ht
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at ht
  constructor <;> linarith [hθ.1,hθ.2,ht.1,ht.2]

def shifted (hρ : φ.rOut < ρ) (hθ : θ ∈ Icc ρ (π-ρ)) : Smear where
  f t := bump φ (t-θ)
  smooth := φ.contDiff_normed.comp (contDiff_id.sub contDiff_const)
  compact := (isCompact_closedBall θ φ.rOut).of_isClosed_subset (isClosed_tsupport _)
    (shifted_support θ)
  half := (shifted_support θ).trans (ball_inside hρ hθ)

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

theorem shifted_integral (hρ : φ.rOut < ρ) (hθ : θ ∈ Icc ρ (π-ρ)) (l : ℕ) (s : OU.State)
    (i : Fin n) : (∫ t in (0:ℝ)..π, (shifted hρ hθ).f t * field P l s i t) =
      filtered P (mollifier φ) l s (i,θ) := by
  have h1 : (∫ t in (0:ℝ)..π, (shifted hρ hθ).f t * field P l s i t) =
      ∫ t, bump φ (t-θ) * field P l s i t := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hz : (shifted hρ hθ).f t = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      ht (Ioo_subset_Ioc_self ((shifted hρ hθ).half hs))
    change (shifted hρ hθ).f t * _ = 0
    rw [hz,zero_mul]
  have h2 : (∫ t, bump φ (t-θ) * field P l s i t) = ∫ u, bump φ u * field P l s i (θ+u) := by
    rw [← integral_add_right_eq_self (fun t => bump φ (t-θ) * field P l s i t) θ]
    exact integral_congr_ae (ae_of_all _ fun u => by
      dsimp only
      rw [add_sub_cancel_right,add_comm u])
  rw [h1,h2]
  unfold field filtered
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have he (u : ℝ) : bump φ u * (amplitude P c i * angular c.1 (θ+u) * s ((channel P).symm c)) =
        (amplitude P c i * s ((channel P).symm c)) * (bump φ u * angular c.1 (θ+u)) := by ring
    simp only [he]
    rw [integral_const_mul,angular_moment,loading]
    ring
  · intro c _
    have hc := mode_continuous c.1
    exact bump_times φ (by fun_prop)

/-! ### Small bumps are close to the identity -/

theorem width_summable : Summable (fun k : ℤ => 4 / Cube.width k^2) := by
  have h := Cube.oneBound_summable.mul_left 4
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  have hw := Cube.width_pos k
  have h1 : 1 ≤ Cube.width k := by unfold Cube.width; linarith [abs_nonneg (k:ℝ)]
  rw [Cube.oneBound,mul_one_div]
  refine div_le_div_of_nonneg_left (by norm_num) (rpow_pos_of_pos hw _) ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- One small bump, with a prescribed distance of its multiplier to one. -/
theorem exists_mollifier {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    ∃ φ : Bump, φ.rOut < ρ ∧
      ∀ l, ∑ k ∈ low l, ((1 - mollifier φ k) / Cube.width k)^2 ≤ τ := by
  let r (j : ℕ) : ℝ := ρ/(j+2)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  let φ (j : ℕ) : Bump := ⟨r j/2,r j,half_pos (hr j),half_lt_self (hr j)⟩
  have h0 : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat ρ).comp (tendsto_add_atTop_nat 2)
    refine h.congr fun j => ?_
    simp [r]
  let a (j : ℕ) (k : ℤ) := ((1 - mollifier (φ j) k) / Cube.width k)^2
  have ha (j : ℕ) (k : ℤ) : a j k ≤ 4 / Cube.width k^2 := by
    unfold a
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h := abs_le.mp ((mollifier (φ j)).bound k)
    nlinarith [h.1,h.2]
  have hlim (k : ℤ) : Tendsto (fun j => a j k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ((k:ℝ)*r j)^2/2) atTop (𝓝 0) := by
      simpa using ((h0.const_mul (k:ℝ)).pow 2).div_const 2
    have h2 : Tendsto (fun j => 1 - mollifier (φ j) k) atTop (𝓝 0) :=
      squeeze_zero (fun j => (mollifier_defect (φ j) k).1)
        (fun j => (mollifier_defect (φ j) k).2) h1
    simpa [a] using (h2.div_const (Cube.width k)).pow 2
  have ht := tendsto_tsum_of_dominated_convergence (f := a) (g := fun _ : ℤ => (0:ℝ))
    (𝓕 := atTop) width_summable hlim (Eventually.of_forall fun j k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact ha j k)
  rw [tsum_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hτ)).exists
  refine ⟨φ j,?_,fun l => ?_⟩
  · change ρ/((j:ℝ)+2) < ρ
    exact div_lt_self hρ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  · exact (Summable.sum_le_tsum _ (fun k _ => sq_nonneg _)
      (Summable.of_nonneg_of_le (fun k => sq_nonneg _) (ha j) width_summable)).trans hj.le

end Ordered.RingLoop
end
