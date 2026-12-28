-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicGreen
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Fourier formula for the line walk and its Gaussian limit at small spacing. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology
namespace Ordered.CubicWindow

variable {ε s : ℝ}

theorem heat_major (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) : LineWalk.heat ε s m ≤ LineWalk.major ε s m :=
  le_of_tendsto (LineWalk.lifted_limit LineWalk.stages he hs m)
    (Eventually.of_forall fun i => LineWalk.lifted_bound (by omega) he hs m)

theorem major_mono (he : 0 < ε) {t : ℝ} (hst : s ≤ t) (m : ℤ) :
    LineWalk.major ε s m ≤ LineWalk.major ε t m := by
  unfold LineWalk.major
  gcongr

def mode (t : ℝ) (m : ℤ) : ℂ := Complex.exp ((t:ℂ) * m * Complex.I)

theorem mode_norm (t : ℝ) (m : ℤ) : ‖mode t m‖ = 1 := by
  unfold mode
  have : (t:ℂ) * m * Complex.I = ((t*m : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [this,Complex.norm_exp_ofReal_mul_I]

theorem mode_add (t : ℝ) (m k : ℤ) : mode t (m+k) = mode t m * mode t k := by
  unfold mode
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem mode_zero (t : ℝ) : mode t 0 = 1 := by simp [mode]

def speed (ε t : ℝ) : ℝ := 4*Real.sin (t/2)^2/ε^2

theorem mode_pair (t : ℝ) : mode t 1 + mode t (-1) - 2 = -((4*Real.sin (t/2)^2 : ℝ) : ℂ) := by
  have h1 : mode t 1 + mode t (-1) = 2*Complex.cos t := by
    unfold mode
    rw [Complex.two_cos]
    push_cast
    ring_nf
  have h2 : Real.cos t = 1 - 2*Real.sin (t/2)^2 := by
    have := Real.cos_two_mul (t/2)
    rw [Real.cos_sq'] at this
    rw [show 2*(t/2) = t by ring] at this
    linarith
  rw [h1,← Complex.ofReal_cos,h2]
  push_cast
  ring

def char (ε t s : ℝ) : ℂ := ∑' m : ℤ, (LineWalk.heat ε s m : ℂ) * mode t m

theorem weighted_summable {f : ℤ → ℝ} (hf : Summable f) (hn : ∀ m, 0 ≤ f m) (t : ℝ) :
    Summable (fun m => (f m : ℂ) * mode t m) := by
  apply Summable.of_norm
  refine hf.congr fun m => ?_
  rw [norm_mul,mode_norm,mul_one,Complex.norm_of_nonneg (hn m)]

theorem char_summable (he : 0 < ε) (hs : 0 ≤ s) (t : ℝ) :
    Summable (fun m => (LineWalk.heat ε s m : ℂ) * mode t m) :=
  weighted_summable (LineWalk.mass he hs).summable (LineWalk.nonneg he hs) t

theorem char_shift (he : 0 < ε) (hs : 0 ≤ s) (t : ℝ) (k : ℤ) :
    HasSum (fun m => (LineWalk.heat ε s (m+k) : ℂ) * mode t m) (char ε t s * mode t (-k)) := by
  have h1 := (Equiv.addRight k).hasSum_iff.mpr (char_summable he hs t).hasSum
  have h2 := h1.mul_right (mode t (-k))
  refine h2.congr_fun fun m => ?_
  simp only [Function.comp_apply,Equiv.coe_addRight]
  rw [mul_assoc,← mode_add,add_neg_cancel_right]

theorem char_deriv (he : 0 < ε) (hs : 0 < s) (t : ℝ) :
    HasDerivAt (char ε t) (-(speed ε t : ℂ) * char ε t s) s := by
  let u : ℤ → ℝ := fun m => (LineWalk.major ε (s+1) (m+1) + LineWalk.major ε (s+1) (m-1) +
    2*LineWalk.major ε (s+1) m)/ε^2
  have hmaj := LineWalk.major_summable ε (s+1)
  have hu : Summable u :=
    (((hmaj.comp_injective (Equiv.addRight (1:ℤ)).injective).add
      (hmaj.comp_injective (Equiv.subRight (1:ℤ)).injective)).add (hmaj.mul_left 2)).div_const _
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 (s+1))
    (g := fun (m : ℤ) (r : ℝ) => (LineWalk.heat ε r m : ℂ) * mode t m)
    (g' := fun (m : ℤ) (r : ℝ) => (LineWalk.diffusion ε (LineWalk.heat ε r) m : ℂ) * mode t m)
    (y₀ := s) (y := s) hu isOpen_Ioo isPreconnected_Ioo
    (fun m r hr => (LineWalk.heat_deriv he hr.1 m).ofReal_comp.mul_const _)
    (fun m r hr => by
      rw [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      have b (k : ℤ) := (heat_major he hr.1.le k).trans (major_mono he hr.2.le k)
      have n (k : ℤ) := LineWalk.nonneg he hr.1.le k
      unfold LineWalk.diffusion
      rw [abs_div,abs_of_pos (by positivity : 0 < ε^2)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact abs_le.mpr ⟨by linarith [b (m+1),b (m-1),b m,n (m+1),n (m-1),n m],
        by linarith [b (m+1),b (m-1),b m,n (m+1),n (m-1),n m]⟩)
    ⟨hs,by linarith⟩ (char_summable he hs.le t) ⟨hs,by linarith⟩
  refine hd.congr_deriv ?_
  have h1 := char_shift he hs.le t 1
  have h2 := char_shift he hs.le t (-1)
  have h3 := (char_summable he hs.le t).hasSum
  have h4 := ((h1.add h2).sub (h3.mul_left 2)).div_const ((ε^2 : ℝ) : ℂ)
  have h5 : HasSum (fun m : ℤ => (LineWalk.diffusion ε (LineWalk.heat ε s) m : ℂ) * mode t m)
      ((char ε t s * mode t (-1) + char ε t s * mode t (- -1) - 2*char ε t s)/((ε^2:ℝ):ℂ)) := by
    refine h4.congr_fun fun m => ?_
    unfold LineWalk.diffusion
    rw [sub_eq_add_neg m 1]
    push_cast
    ring
  rw [h5.tsum_eq,neg_neg]
  have h6 := mode_pair t
  have h7 : char ε t s * mode t (-1) + char ε t s * mode t 1 - 2*char ε t s =
      char ε t s * (mode t 1 + mode t (-1) - 2) := by ring
  rw [h7,h6]
  unfold speed
  push_cast
  ring

theorem char_initial (he : 0 < ε) (t : ℝ) : Tendsto (char ε t) (𝓝[>] 0) (𝓝 ((ε⁻¹ : ℝ) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s => 2*(ε⁻¹ - LineWalk.heat ε s 0)) (𝓝[>] 0) (𝓝 0) := by
    have := LineWalk.continuous_initial he 0
    rw [ContinuousWithinAt,LineWalk.heat_zero he,ite_eq_left rfl] at this
    simpa using (this.const_sub ε⁻¹).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 ≤ s := le_of_lt hs
  have hm := LineWalk.mass he hs'
  have h1 : HasSum (fun m => (LineWalk.heat ε s m : ℂ) * mode t m - (LineWalk.heat ε s m : ℂ))
      (char ε t s - ((ε⁻¹:ℝ):ℂ)) := (char_summable he hs' t).hasSum.sub (Complex.hasSum_ofReal.mpr hm)
  have h2 : HasSum (fun m => 2*LineWalk.heat ε s m - if m = 0 then 2*LineWalk.heat ε s 0 else 0)
      (2*(ε⁻¹ - LineWalk.heat ε s 0)) := by
    have := (hm.mul_left 2).sub (hasSum_ite_eq (0:ℤ) (2*LineWalk.heat ε s 0))
    rwa [← mul_sub] at this
  rw [← h1.tsum_eq,← h2.tsum_eq]
  refine tsum_of_norm_bounded h2.summable.hasSum fun m => ?_
  by_cases hz : m = 0
  · simp [hz,mode_zero]
  · rw [show (LineWalk.heat ε s m : ℂ) * mode t m - (LineWalk.heat ε s m : ℂ) =
      (LineWalk.heat ε s m : ℂ) * (mode t m - 1) by ring,norm_mul,
      Complex.norm_of_nonneg (LineWalk.nonneg he hs' m),ite_eq_right hz,sub_zero,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (LineWalk.nonneg he hs' m)
    refine (norm_sub_le _ _).trans ?_
    rw [mode_norm,norm_one]
    norm_num

theorem char_eq (he : 0 < ε) (hs : 0 < s) (t : ℝ) :
    char ε t s = ((ε⁻¹ * Real.exp (-(speed ε t * s)) : ℝ) : ℂ) := by
  let F := fun r : ℝ => Complex.exp ((speed ε t : ℂ) * r) * char ε t r
  have hF (r : ℝ) (hr : 0 < r) : HasDerivAt F 0 r := by
    have h1 : HasDerivAt (fun r : ℝ => Complex.exp ((speed ε t : ℂ) * r))
        (Complex.exp ((speed ε t : ℂ) * r) * (speed ε t : ℂ)) r := by
      have := (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (speed ε t : ℂ)
      simpa using this.cexp
    refine (h1.mul (char_deriv he hr t)).congr_deriv ?_
    ring
  have hconst (r : ℝ) (hr : 0 < r) : F r = F s :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hF x hx).deriv) (show r ∈ Ioi (0:ℝ) from hr) (show s ∈ Ioi (0:ℝ) from hs)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (1 * ((ε⁻¹:ℝ):ℂ))) := by
    refine Tendsto.mul ?_ (char_initial he t)
    have : Continuous fun r : ℝ => Complex.exp ((speed ε t : ℂ) * r) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl' : Tendsto F (𝓝[>] 0) (𝓝 (F s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (hconst r hr).symm
  have h := tendsto_nhds_unique hl' hl
  change Complex.exp ((speed ε t : ℂ) * s) * char ε t s = 1 * _ at h
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.exp_neg,Complex.ofReal_mul,
    ← one_mul ((ε⁻¹:ℝ):ℂ),← h]
  field_simp

theorem heat_fourier (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    ((2*Real.pi*LineWalk.heat ε s m : ℝ) : ℂ) =
      ∫ t in Icc (-Real.pi) Real.pi, ((ε⁻¹ * Real.exp (-(speed ε t * s)) : ℝ) : ℂ) * mode t (-m) := by
  have hm := LineWalk.mass he hs.le
  have hcont (k : ℤ) : Continuous fun t : ℝ => (LineWalk.heat ε s k : ℂ) * mode t (k + -m) := by
    unfold mode
    fun_prop
  have hint (k : ℤ) : Integrable (fun t : ℝ => (LineWalk.heat ε s k : ℂ) * mode t (k + -m))
      (volume.restrict (Icc (-Real.pi) Real.pi)) := (hcont k).integrableOn_Icc
  have hsum : Summable fun k : ℤ => ∫ t in Icc (-Real.pi) Real.pi, ‖(LineWalk.heat ε s k : ℂ) * mode t (k + -m)‖ := by
    refine (hm.summable.mul_left (volume.real (Icc (-Real.pi) Real.pi))).congr fun k => ?_
    simp only [norm_mul,mode_norm,mul_one,Complex.norm_of_nonneg (LineWalk.nonneg he hs.le k),
      setIntegral_const,smul_eq_mul]
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 (k : ℤ) : (∫ t in Icc (-Real.pi) Real.pi, (LineWalk.heat ε s k : ℂ) * mode t (k + -m)) =
      if k = m then ((2*Real.pi*LineWalk.heat ε s m : ℝ) : ℂ) else 0 := by
    rw [integral_const_mul]
    unfold mode
    rw [circle_mode]
    by_cases hk : k = m
    · subst k
      simp
      ring
    · have : k + -m ≠ 0 := by omega
      simp [hk,this]
  simp only [h1] at h
  have h2 := h.unique (hasSum_ite_eq m _)
  rw [← h2]
  congr 1
  funext t
  rw [← char_eq he hs t]
  unfold char
  rw [← tsum_mul_right]
  exact tsum_congr fun k => by rw [mode_add,mul_assoc]

theorem heat_scaled (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    ((2*Real.pi*LineWalk.heat ε s m : ℝ) : ℂ) =
      ∫ x : ℝ, (Icc (-Real.pi) Real.pi).indicator (fun t : ℝ => ((Real.exp (-(speed ε t * s)) : ℝ) : ℂ) *
        mode t (-m)) (ε*x) := by
  rw [heat_fourier he hs,Measure.integral_comp_mul_left (g := (Icc (-Real.pi) Real.pi).indicator _),
    integral_indicator measurableSet_Icc,abs_of_pos (inv_pos.mpr he),← integral_smul]
  congr 1
  funext t
  rw [Complex.real_smul]
  push_cast
  ring

theorem speed_lower (he : 0 < ε) {x : ℝ} (hx : ε*x ∈ Icc (-Real.pi) Real.pi) :
    4/Real.pi^2*x^2 ≤ speed ε (ε*x) := by
  have hp := Real.pi_pos
  have ha : |ε*x/2| ≤ Real.pi/2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have h1 := Real.mul_abs_le_abs_sin ha
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq_abs,mul_pow,sq_abs] at h2
  unfold speed
  rw [le_div_iff₀ (by positivity)]
  have h3 : (2/Real.pi)^2*(ε*x/2)^2 = 1/Real.pi^2*x^2*ε^2 := by
    field_simp
  rw [h3] at h2
  calc
    _ = 4*(1/Real.pi^2*x^2*ε^2) := by ring
    _ ≤ _ := by linarith

theorem speed_limit {l : Filter ℕ} {e : ℕ → ℝ} (hl : Tendsto e l (𝓝 0)) (hp : ∀ n, 0 < e n) (x : ℝ) :
    Tendsto (fun n => speed (e n) (e n*x)) l (𝓝 (x^2)) := by
  have h1 : HasDerivAt (fun y : ℝ => Real.sin (y*(x/2))) (x/2) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const (x/2)).sin
    simpa using this
  have h2 := h1.tendsto_slope_zero
  have h3 : Tendsto e l (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n => (hp n).ne'⟩
  have h4 := ((h2.comp h3).pow 2).const_mul 4
  have h5 : 4*(x/2)^2 = x^2 := by ring
  rw [h5] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp_apply,zero_add,zero_mul,Real.sin_zero,sub_zero,smul_eq_mul]
  unfold speed
  rw [show e n*x/2 = e n*(x/2) by ring]
  have := (hp n).ne'
  field_simp

/-- Local limit of the line walk. -/
theorem heat_gauss {e : ℕ → ℝ} (hl : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n) {m : ℕ → ℤ} {x : ℝ}
    (hm : Tendsto (fun n => e n * m n) atTop (𝓝 x)) (hs : 0 < s) :
    Tendsto (fun n => LineWalk.heat (e n) s (m n)) atTop
      (𝓝 ((√(4*Real.pi*s))⁻¹ * Real.exp (-x^2/(4*s)))) := by
  have hpi := Real.pi_pos
  let f : ℕ → ℝ → ℂ := fun n y => (Icc (-Real.pi) Real.pi).indicator
    (fun t : ℝ => ((Real.exp (-(speed (e n) t * s)) : ℝ) : ℂ) * mode t (-m n)) (e n*y)
  let F : ℝ → ℂ := fun y => ((Real.exp (-(y^2*s)) : ℝ) : ℂ) * Complex.exp (((-(x*y) : ℝ) : ℂ) * Complex.I)
  have hmode (n : ℕ) (y : ℝ) : mode (e n*y) (-m n) = Complex.exp (((-(e n*m n*y) : ℝ) : ℂ) * Complex.I) := by
    unfold mode
    congr 1
    push_cast
    ring
  have hlim : Tendsto (fun n => ∫ y, f n y) atTop (𝓝 (∫ y, F y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => Real.exp (-(4/Real.pi^2*s)*y^2)) ?_
      (integrable_exp_neg_mul_sq (by positivity)) ?_ ?_
    · intro n
      apply Measurable.aestronglyMeasurable
      have hg : Measurable (fun t : ℝ => ((Real.exp (-(speed (e n) t * s)) : ℝ) : ℂ) * mode t (-m n)) := by
        apply Continuous.measurable
        unfold speed mode
        fun_prop
      exact (hg.indicator measurableSet_Icc).comp (measurable_const_mul _)
    · intro n
      filter_upwards with y
      change ‖(Icc (-Real.pi) Real.pi).indicator _ (e n*y)‖ ≤ _
      by_cases hy : e n*y ∈ Icc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hy,norm_mul,mode_norm,mul_one,Complex.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right (speed_lower (hp n) hy) hs.le
        linarith
      · rw [Set.indicator_of_notMem hy,norm_zero]
        exact (Real.exp_pos _).le
    · filter_upwards with y
      have h1 : Tendsto (fun n => e n*y) atTop (𝓝 0) := by simpa using hl.mul_const y
      have h2 : ∀ᶠ n in atTop, e n*y ∈ Icc (-Real.pi) Real.pi :=
        h1.eventually (Icc_mem_nhds (by linarith) hpi)
      have h3 : Tendsto (fun n => ((Real.exp (-(speed (e n) (e n*y) * s)) : ℝ) : ℂ) *
          Complex.exp (((-(e n*m n*y) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (F y)) := by
        refine Tendsto.mul ?_ ?_
        · exact (Complex.continuous_ofReal.tendsto _).comp
            ((Real.continuous_exp.tendsto _).comp ((speed_limit hl hp y).mul_const s).neg)
        · refine (Complex.continuous_exp.tendsto _).comp (Tendsto.mul_const _ ?_)
          exact (Complex.continuous_ofReal.tendsto _).comp (hm.mul_const y).neg
      refine h3.congr' ?_
      filter_upwards [h2] with n hn
      change _ = (Icc (-Real.pi) Real.pi).indicator _ (e n*y)
      rw [Set.indicator_of_mem hn,hmode]
  have hF : (∫ y, F y) = ((√(Real.pi/s) * Real.exp (-x^2/(4*s)) : ℝ) : ℂ) := by
    have := fourierIntegral_gaussian (b := (s:ℂ)) (by simpa using hs) (-x : ℂ)
    have h1 : (∫ y, F y) = ∫ y : ℝ, Complex.exp (Complex.I * (-x:ℂ) * y) * Complex.exp (-(s:ℂ) * (y:ℂ)^2) := by
      congr 1
      funext y
      change ((Real.exp (-(y^2*s)) : ℝ) : ℂ) * _ = _
      rw [mul_comm]
      push_cast
      ring_nf
    rw [h1,this,Complex.ofReal_mul,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hval : (fun n => ((2*Real.pi*LineWalk.heat (e n) s (m n) : ℝ) : ℂ)) = fun n => ∫ y, f n y :=
    funext fun n => heat_scaled (hp n) hs (m n)
  rw [← hval,hF] at hlim
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Function.comp_def,Complex.ofReal_re] at hre
  have h6 := hre.const_mul (2*Real.pi)⁻¹
  have h7 : (2*Real.pi)⁻¹*(√(Real.pi/s) * Real.exp (-x^2/(4*s))) =
      (√(4*Real.pi*s))⁻¹ * Real.exp (-x^2/(4*s)) := by
    rw [← mul_assoc]
    congr 1
    have h8 : √(Real.pi/s) * √(4*Real.pi*s) = 2*Real.pi := by
      rw [← Real.sqrt_mul (by positivity),show Real.pi/s*(4*Real.pi*s) = (2*Real.pi)^2 by field_simp; norm_num,
        Real.sqrt_sq (by positivity)]
    have h9 : 0 < √(4*Real.pi*s) := by positivity
    rw [← h8]
    have : 0 < √(Real.pi/s) := by positivity
    field_simp
  rw [h7] at h6
  refine h6.congr fun n => ?_
  field_simp

end Ordered.CubicWindow
end
