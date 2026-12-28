-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakFlux
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! A square integrable periodic function which is orthogonal to the range of a positive periodic Sturm-Liouville operator is zero. No regularity of the function is used. The function times the potential is approximated by right sides of the flux equation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff ENNReal
namespace Ordered.Charts.PeriodicWeak

variable {T : ℝ}

theorem cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ √(∫ x, u x^2 ∂μ) * √(∫ x, v x^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun x => |u x|) (g := fun x => |v x|)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ => abs_nonneg _) (by rw [ENNReal.ofReal_ofNat]; exact hu.abs)
    (by rw [ENNReal.ofReal_ofNat]; exact hv.abs)
  simp only [Real.rpow_two, sq_abs] at h
  rw [sqrt_eq_rpow, sqrt_eq_rpow]
  refine le_trans ?_ h
  refine (abs_integral_le_integral_abs).trans_eq ?_
  simp only [abs_mul]

theorem periodic_zero (hT : 0 < T) {f a w : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f T) (f0 : ∀ t, 0 < f t) (ha : Continuous a) (a0 : ∀ t, 0 < a t)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 T)))
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → Function.Periodic χ T →
      ∫ t in Ioc 0 T, w t * (a t * χ t - deriv (fun u => f u * deriv χ u) t) = 0) :
    w =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  let μ := volume.restrict (Ioc 0 T)
  have fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ : μ.real univ = T := by simp [μ, measureReal_def, hT.le]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) ha.continuousOn
  let g (t : ℝ) := a t * w t
  have cont {u : ℝ → ℝ} (hu : Continuous u) : MemLp u 2 μ := by
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hu.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hK t (Ioc_subset_Icc_self ht)
  have hg : MemLp g 2 μ := by
    refine (hw.const_mul M).mono (ha.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM t (Ioc_subset_Icc_self ht)).trans (le_abs_self M))
      (norm_nonneg _)
  have one : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ := memLp_const 1
  have l1 {u : ℝ → ℝ} (hu : MemLp u 2 μ) : ∫ t, |u t| ∂μ ≤ √(∫ t, u t^2 ∂μ) * √T := by
    have h1 := cauchy (u := fun t => |u t|) hu.abs one
    simp only [mul_one, sq_abs, one_pow, integral_const, hμ, smul_eq_mul] at h1
    exact (le_abs_self _).trans h1
  have g0 : ∫ t, g t ∂μ = 0 := by
    have h1 := h (fun _ => 1) contDiff_const fun _ => rfl
    simp only [deriv_const, mul_zero, mul_one, sub_zero] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  let F := ∫ s in (0:ℝ)..T, (f s)⁻¹
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg hT.le fun t _ => (inv_pos.mpr (f0 t)).le
  let B := (∫ t, |g t| ∂μ) + 2*√T
  let K := 2*F*B
  let A := K*√T + √(∫ t, w t^2 ∂μ)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∫ t, |g t| ∂μ := integral_nonneg fun _ => abs_nonneg _
    positivity
  have hK : 0 ≤ K := by positivity
  have hA : 0 ≤ A := by positivity
  have key : ∫ t, w t * g t ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    rw [zero_add]
    let ε := min 1 (ε'/(2*(A+1)))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεA : A * (2*ε) ≤ ε' := by
      have h1 : ε * (2*(A+1)) ≤ ε' := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith
    obtain ⟨r,sr,pr,hr⟩ := approximate hT hg (show 0 < ε^2 by positivity)
    have hr2 : MemLp r 2 μ := cont sr.continuous
    let m := (∫ t, r t ∂μ)/T
    let q (t : ℝ) := r t - m
    have sq : ContDiff ℝ ∞ q := sr.sub contDiff_const
    have pq : Function.Periodic q T := fun t => by change r (t+T) - m = r t - m; rw [pr]
    have hq2 : MemLp q 2 μ := cont sq.continuous
    have hq0 : ∫ t, q t ∂μ = 0 := by
      change ∫ t, (r t - m) ∂μ = 0
      rw [integral_sub (hr2.integrable one_le_two) (integrable_const _), integral_const, hμ,
        smul_eq_mul, mul_div_cancel₀ _ hT.ne', sub_self]
    have hd2 : MemLp (fun t => g t - q t) 2 μ := hg.sub hq2
    have hgr : MemLp (fun t => g t - r t) 2 μ := hg.sub hr2
    have hm : m^2*T ≤ ε^2 := by
      have h1 := cauchy hgr one
      simp only [mul_one, one_pow, integral_const, hμ, smul_eq_mul] at h1
      rw [integral_sub (hg.integrable one_le_two) (hr2.integrable one_le_two), g0, zero_sub,
        abs_neg] at h1
      have h2 : |∫ t, r t ∂μ|^2 ≤ (√(∫ t, (g t - r t)^2 ∂μ) * √T)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [mul_pow, sq_sqrt hT.le, sq_sqrt (integral_nonneg fun _ => sq_nonneg _), sq_abs] at h2
      have h3 : m^2*T = (∫ t, r t ∂μ)^2/T := by simp only [m]; field_simp
      rw [h3, div_le_iff₀ hT]
      exact h2.trans (mul_le_mul_of_nonneg_right hr hT.le)
    have hd : √(∫ t, (g t - q t)^2 ∂μ) ≤ 2*ε := by
      rw [sqrt_le_left (by positivity)]
      calc _ ≤ ∫ t, (2*(g t - r t)^2 + 2*m^2) ∂μ := by
            refine integral_mono hd2.integrable_sq
              ((hgr.integrable_sq.const_mul 2).add (integrable_const _)) fun t => ?_
            change (g t - (r t - m))^2 ≤ 2*(g t - r t)^2 + 2*m^2
            nlinarith [sq_nonneg (g t - r t - m)]
        _ = 2*(∫ t, (g t - r t)^2 ∂μ) + 2*(m^2*T) := by
            rw [integral_add (hgr.integrable_sq.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, hμ, smul_eq_mul]
            ring
        _ ≤ 2*ε^2 + 2*ε^2 := by linarith
        _ = _ := by ring
    have hq0' : ∫ t in (0:ℝ)..T, q t = 0 := by rw [intervalIntegral.integral_of_le hT.le]; exact hq0
    obtain ⟨χ,sχ,pχ,eχ,bχ,nχ⟩ := flux hT hf pf f0 sq pq hq0'
    have hd1 := l1 hd2
    have hd1' : ∫ t, |g t - q t| ∂μ ≤ 2*ε*√T :=
      hd1.trans (mul_le_mul_of_nonneg_right hd (sqrt_nonneg _))
    have hqB : ∫ s in (0:ℝ)..T, |q s| ≤ B := by
      rw [intervalIntegral.integral_of_le hT.le]
      calc _ ≤ ∫ t, (|g t| + |g t - q t|) ∂μ := by
            refine integral_mono (hq2.integrable one_le_two).abs
              ((hg.integrable one_le_two).abs.add (hd2.integrable one_le_two).abs) fun t => ?_
            have := abs_sub (g t) (g t - q t)
            rwa [sub_sub_cancel] at this
        _ = _ := integral_add (hg.integrable one_le_two).abs (hd2.integrable one_le_two).abs
        _ ≤ _ := by
            have : 2*ε*√T ≤ 2*√T := by
              have := sqrt_nonneg T
              nlinarith
            simp only [B]
            linarith
    have hχ (t : ℝ) (ht : t ∈ Ioc 0 T) : |χ t| ≤ K :=
      (bχ t (Ioc_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_left hqB (by positivity))
    have hχ2 : MemLp χ 2 μ := cont sχ.continuous
    have int {u v : ℝ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
        Integrable (fun t => u t * v t) μ := hu.integrable_mul hv
    have e1 : ∫ t, w t * q t ∂μ = ∫ t, g t * χ t ∂μ := by
      have h1 := h χ sχ pχ
      simp only [eχ] at h1
      have h2 : ∫ t, (g t * χ t - w t * q t) ∂μ = 0 := by
        rw [← h1]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        change a t * w t * χ t - w t * q t = w t * (a t * χ t - q t)
        ring
      rw [integral_sub (int hg hχ2) (int hw hq2)] at h2
      linarith
    have e2 : ∫ t, g t * χ t ∂μ ≤ K*(2*ε*√T) := by
      have h1 : ∫ t, g t * χ t ∂μ = (∫ t, (g t - q t) * χ t ∂μ) + ∫ t, q t * χ t ∂μ := by
        rw [← integral_add (int hd2 hχ2) (int hq2 hχ2)]
        exact integral_congr_ae (ae_of_all _ fun t => by ring)
      have h2 : ∫ t, q t * χ t ∂μ ≤ 0 := by rwa [intervalIntegral.integral_of_le hT.le] at nχ
      have h3 : ∫ t, (g t - q t) * χ t ∂μ ≤ ∫ t, K * |g t - q t| ∂μ := by
        refine integral_mono_ae (int hd2 hχ2) ((hd2.integrable one_le_two).abs.const_mul K) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine (le_abs_self _).trans ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hχ t ht) (abs_nonneg _)
      rw [integral_const_mul] at h3
      linarith [mul_le_mul_of_nonneg_left hd1' hK]
    have e3 : ∫ t, w t * (g t - q t) ∂μ ≤ √(∫ t, w t^2 ∂μ) * (2*ε) :=
      ((le_abs_self _).trans (cauchy hw hd2)).trans
        (mul_le_mul_of_nonneg_left hd (sqrt_nonneg _))
    have e4 : ∫ t, w t * g t ∂μ = (∫ t, w t * q t ∂μ) + ∫ t, w t * (g t - q t) ∂μ := by
      rw [← integral_add (int hw hq2) (int hw hd2)]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rw [e4, e1]
    refine le_trans ?_ hεA
    have : A * (2*ε) = K*(2*ε*√T) + √(∫ t, w t^2 ∂μ) * (2*ε) := by simp only [A]; ring
    linarith
  have pos (t : ℝ) : 0 ≤ w t * g t := by
    change 0 ≤ w t * (a t * w t)
    rw [mul_left_comm]
    exact mul_nonneg (a0 t).le (mul_self_nonneg _)
  have h1 := (integral_eq_zero_iff_of_nonneg pos (hw.integrable_mul hg)).mp
    (le_antisymm key (integral_nonneg pos))
  filter_upwards [h1] with t ht
  change w t * (a t * w t) = 0 at ht
  have := (a0 t).ne'
  simpa [this] using ht

end Ordered.Charts.PeriodicWeak
end
