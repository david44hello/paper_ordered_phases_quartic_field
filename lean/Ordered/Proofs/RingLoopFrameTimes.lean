-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsBrownian
public import Ordered.Proofs.RingModesContinuous

/-! Almost sure limits along times with errors 2⁻ᵐ, for the stationary line
and for the periodic oscillators. Squared increments are Lipschitz in time.
Also the pairing of opposite harmonics in a symmetric longitude cutoff. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Ordered.RingLoop.Times

/-- Summable second moments give convergence at almost every point. -/
theorem ae_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY : ∀ m, Measurable (Y m)) (hZ : Measurable Z) {C : ℝ}
    (hi : ∀ m, Integrable (fun x => (Y m x - Z x)^2) μ)
    (hb : ∀ m, (∫ x, (Y m x - Z x)^2 ∂μ) ≤ C * (1/2:ℝ)^m) :
    ∀ᵐ x ∂μ, Tendsto (fun m => Y m x) atTop (𝓝 (Z x)) := by
  let D (m : ℕ) (x : Ω) := (Y m x - Z x)^2
  have hd (m : ℕ) : Measurable (D m) := ((hY m).sub hZ).pow_const 2
  have hlim : (∫⁻ x, ∑' m, ENNReal.ofReal (D m x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun m => (hd m).ennreal_ofReal.aemeasurable)]
    refine ne_top_of_le_ne_top (summable_geometric_two.mul_left C).tsum_ofReal_ne_top
      (tsum_le_tsum fun m => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi m) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb m)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    (fun m => (hd m).ennreal_ofReal.aemeasurable)) hlim] with x hx
  have hs : Summable (fun m => D m x) := by
    have h := ENNReal.summable_toReal hx.ne
    simpa only [D,ENNReal.toReal_ofReal (sq_nonneg _)] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [D,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using!
    hs.tendsto_atTop_zero.sqrt

section Line
open MeridianApprox.FreeIntervals Ordered.RingModes.Noise

theorem line_mem (R : OU.Rate) (t : ℝ) (i : ℕ) : MemLp (OU.coord R t i) 2 law :=
  ((OU.gaussian R).hasGaussianLaw_eval (t,i)).memLp_two

theorem line_increment (R : OU.Rate) (t s : ℝ) (i : ℕ) :
    (∫ ω, (OU.coord R t i ω - OU.coord R s i ω)^2 ∂law) ≤ 2 * R.ω i * |t-s| := by
  have ht := line_mem R t i
  have hs := line_mem R s i
  have hm : (∫ ω, (OU.coord R t i - OU.coord R s i) ω ∂law) = 0 := by
    rw [integral_sub' (ht.integrable (by norm_num)) (hs.integrable (by norm_num)),
      OU.mean,OU.mean,sub_zero]
  have hv := variance_of_integral_eq_zero (ht.sub hs).aestronglyMeasurable.aemeasurable hm
  rw [← covariance_self (ht.sub hs).aestronglyMeasurable.aemeasurable,
    covariance_sub_sub ht hs ht hs] at hv
  simp only [OU.cov,ite_true,sub_self,abs_zero,neg_zero,zero_mul,Real.exp_zero] at hv
  change (∫ ω, ((OU.coord R t i - OU.coord R s i) ω)^2 ∂law) ≤ _
  rw [← hv,abs_sub_comm s t]
  have h := Real.add_one_le_exp (-|t-s| * R.ω i)
  linarith

theorem line_limit (R : OU.Rate) (i : ℕ) {u : ℕ → ℝ} {t : ℝ}
    (hu : ∀ m, |u m - t| ≤ (1/2:ℝ)^m) :
    ∀ᵐ ω ∂law, Tendsto (fun m => OU.coord R (u m) i ω) atTop (𝓝 (OU.coord R t i ω)) := by
  have hp : 0 ≤ 2 * R.ω i := mul_nonneg two_pos.le (zero_le_one.trans (R.gap i))
  exact ae_limit (fun m => OU.meas R _ _) (OU.meas R _ _) (C := 2 * R.ω i)
    (fun m => ((line_mem R _ i).sub (line_mem R _ i)).integrable_sq)
    (fun m => (line_increment R _ _ i).trans (mul_le_mul_of_nonneg_left (hu m) hp))

end Line

section Circle
open RingModes Longitude

variable {n : ℕ} {R b T : ℝ} {P : Model n R b} (Z : Oscillators P T)

theorem circle_meas (k : Channel n) (t : ℝ) : Measurable (fun z => Z.X k z t) :=
  (Z.joint k).comp (measurable_id.prodMk measurable_const)

theorem circle_increment (hT : 0 < T) (k : Channel n) {t s : ℝ} (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) :
    Integrable (fun z => (Z.X k z t - Z.X k z s)^2) Z.μ ∧
      (∫ z, (Z.X k z t - Z.X k z s)^2 ∂Z.μ) ≤ |t-s| := by
  obtain ⟨q,hq,hl⟩ := Z.law k 2 ![t,s] (by
    intro i; fin_cases i; exacts [ht,hs]) ![1,-1]
  have he : (fun z => ∑ i, (![1,-1] : Fin 2 → ℝ) i * Z.X k z ((![t,s] : Fin 2 → ℝ) i)) =
      fun z => Z.X k z t - Z.X k z s := by
    funext z
    simp [Fin.sum_univ_two,sub_eq_add_neg]
  rw [he] at hl
  have h := gaussian_moment hl 2
  refine ⟨h.integrable,h.value.trans_le ?_⟩
  have hd : |t-s| ∈ Icc 0 T := ⟨abs_nonneg _,abs_le.mpr
    ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩⟩
  have hb := (loop_increment (P.omega_pos k) le_rfl hT hd).2
  have hv : (q:ℝ) = 2 * (loop (P.omega k) (2*P.omega k) T 0 -
      loop (P.omega k) (2*P.omega k) T |t-s|) := by
    rw [hq]
    simp only [Fin.sum_univ_two,Model.scalar,Matrix.cons_val_zero,Matrix.cons_val_one,
      sub_self,abs_zero,abs_sub_comm s t]
    ring
  simpa [gaussMoment,hv] using hb

theorem circle_limit (hT : 0 < T) (k : Channel n) {u : ℕ → ℝ} {t : ℝ}
    (hr : ∀ m, u m ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : ∀ m, |u m - t| ≤ (1/2:ℝ)^m) :
    ∀ᵐ z ∂Z.μ, Tendsto (fun m => Z.X k z (u m)) atTop (𝓝 (Z.X k z t)) :=
  ae_limit (fun _ => circle_meas Z k _) (circle_meas Z k _) (C := 1)
    (fun m => (circle_increment Z hT k (hr m) ht).1)
    (fun m => (circle_increment Z hT k (hr m) ht).2.trans ((hu m).trans_eq (one_mul _).symm))

/-- Two sums over a symmetric cutoff agree once opposite harmonics agree in pairs. -/
theorem low_pair (l : ℕ) {F G : ℤ → ℝ} (h : ∀ k, 0 ≤ k → F k + F (-k) = G k + G (-k)) :
    ∑ k ∈ low l, F k = ∑ k ∈ low l, G k := by
  have hn (H : ℤ → ℝ) : ∑ k ∈ low l, H (-k) = ∑ k ∈ low l, H k :=
    Finset.sum_equiv (Equiv.neg ℤ) (fun k => by simp [mem_low]) (fun _ _ => rfl)
  have hh (k : ℤ) : F k + F (-k) = G k + G (-k) := by
    rcases le_total 0 k with hk|hk
    · exact h k hk
    · have := h (-k) (neg_nonneg.mpr hk)
      rw [neg_neg] at this
      linarith
  have hs := Finset.sum_congr (rfl : low l = low l) (fun k _ => hh k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hn F,hn G] at hs
  linarith

end Circle

end Ordered.RingLoop.Times
end
