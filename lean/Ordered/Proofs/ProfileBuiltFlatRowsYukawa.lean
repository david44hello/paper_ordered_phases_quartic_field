-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsLimit
public import Ordered.Proofs.FinitePartsLog

/-! The heat integral of the continuum is the Yukawa kernel, and the diagonal difference of two masses is explicit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat

theorem gauss_eq {s : ℝ} (hs : 0 < s) (x : ℝ) : gauss s x = (√(4*π*s))⁻¹ * exp (-x^2/(4*s)) := by
  have hp := pi_pos
  have hb : 0 < ((s:ℝ):ℂ).re := by simpa using hs
  have h := fourierIntegral_gaussian hb (x:ℂ)
  have e (k : ℝ) : cos (x*k) * exp (-(s*k^2)) =
      RCLike.re (Complex.exp (Complex.I*(x:ℂ)*(k:ℂ)) * Complex.exp (-(s:ℂ)*(k:ℂ)^2)) := by
    have e1 : Complex.I*(x:ℂ)*(k:ℂ) = ((x*k:ℝ):ℂ)*Complex.I := by push_cast; ring
    have e2 : -(s:ℂ)*(k:ℂ)^2 = ((-(s*k^2):ℝ):ℂ) := by push_cast; ring
    rw [e1,e2,← Complex.ofReal_exp,mul_comm (Complex.exp _)]
    change _ = (((exp (-(s*k^2)):ℝ):ℂ) * Complex.exp (((x*k:ℝ):ℂ)*Complex.I)).re
    rw [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,mul_comm]
  have hi : Integrable fun k : ℝ => Complex.exp (Complex.I*(x:ℂ)*(k:ℂ)) * Complex.exp (-(s:ℂ)*(k:ℂ)^2) := by
    refine (integrable_cexp_quadratic hb (Complex.I*x) 0).congr (ae_of_all _ fun k => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    ring
  have e3 : ((π:ℂ)/(s:ℂ))^(1/2:ℂ) * Complex.exp (-(x:ℂ)^2/(4*(s:ℂ))) =
      ((√(π/s)*exp (-x^2/(4*s)):ℝ):ℂ) := by
    rw [sqrt_eq_rpow,Complex.ofReal_mul,Complex.ofReal_cpow (by positivity),Complex.ofReal_exp]
    push_cast
    rfl
  unfold gauss
  simp only [e]
  rw [integral_re hi,h,e3]
  change (2*π)⁻¹ * (((√(π/s)*exp (-x^2/(4*s)):ℝ):ℂ)).re = _
  rw [Complex.ofReal_re,← mul_assoc]
  congr 1
  have h1 : √(4*π*s) = 2*(√π*√s) := by
    rw [mul_assoc,sqrt_mul (by norm_num),sqrt_mul hp.le]
    congr 1
    rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
  have h2 := mul_self_sqrt hp.le
  have h3 : 0 < √π := sqrt_pos.mpr hp
  have h4 : 0 < √s := sqrt_pos.mpr hs
  rw [h1,sqrt_div hp.le]
  field_simp
  nlinarith

/-- Euclidean length. -/
def len (x : X) : ℝ := √(x 0^2 + x 1^2 + x 2^2)

theorem len_sq (x : X) : len x^2 = x 0^2 + x 1^2 + x 2^2 := sq_sqrt (by positivity)

theorem len_pos {x : X} (hx : x ≠ 0) : 0 < len x := by
  refine sqrt_pos.mpr (lt_of_le_of_ne (by positivity) fun h => hx ?_)
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  funext d
  fin_cases d
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (show x 0^2 = 0 by linarith)
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (show x 1^2 = 0 by linarith)
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp (show x 2^2 = 0 by linarith)

theorem gauss_product {s : ℝ} (hs : 0 < s) (x : X) : gauss s (x 0)*gauss s (x 1)*gauss s (x 2) =
    ((√(4*π))⁻¹)^3 * ((√s)⁻¹*s⁻¹) * exp (-len x^2/(4*s)) := by
  have hp := pi_pos
  have h1 := mul_self_sqrt hs.le
  have h2 : 0 < √s := sqrt_pos.mpr hs
  have h3 : (√s)⁻¹^3 = (√s)⁻¹*s⁻¹ := by
    rw [show (√s)⁻¹^3 = (√s)⁻¹*(√s*√s)⁻¹ by rw [mul_inv]; ring,h1]
  rw [gauss_eq hs,gauss_eq hs,gauss_eq hs,len_sq,← h3,sqrt_mul (by positivity : 0 ≤ 4*π),mul_inv]
  have e : exp (-(x 0^2+x 1^2+x 2^2)/(4*s)) =
      exp (-x 0^2/(4*s))*exp (-x 1^2/(4*s))*exp (-x 2^2/(4*s)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [e]
  ring

/-! One Laplace integral, by an explicit primitive. -/

def erf (t : ℝ) : ℝ := ∫ v in (0:ℝ)..t, exp (-v^2)

theorem erf_deriv (t : ℝ) : HasDerivAt erf (exp (-t^2)) t :=
  ((by fun_prop : Continuous fun v : ℝ => exp (-v^2)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem erf_top : Tendsto erf atTop (𝓝 (√π/2)) := by
  have hi : IntegrableOn (fun v : ℝ => exp (-v^2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Ioi 0)
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have e := integral_gaussian_Ioi 1
  simp only [neg_mul,one_mul,div_one] at e
  rw [e] at h
  exact h

theorem erf_neg (t : ℝ) : erf (-t) = -erf t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) fun v : ℝ => exp (-v^2)
  simp only [neg_sq,neg_zero] at h
  unfold erf
  rw [intervalIntegral.integral_symm,← h]

theorem erf_bot : Tendsto erf atBot (𝓝 (-(√π/2))) := by
  have h := (erf_top.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun t => ?_
  simp [erf_neg]

def primitive (w r s : ℝ) : ℝ := exp (w*r)*erf (r/2*(√s)⁻¹ + w*√s) + exp (-(w*r))*erf (r/2*(√s)⁻¹ - w*√s)

theorem primitive_deriv {w r s : ℝ} (hs : 0 < s) : HasDerivAt (primitive w r)
    (-(r/2*((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s)))) s := by
  have hq := sqrt_pos.mpr hs
  have h2 := sq_sqrt hs.le
  have h1 := hasDerivAt_sqrt hs.ne'
  have h3 := (h1.inv hq.ne').const_mul (r/2)
  have h4 := h1.const_mul w
  have h5 := ((erf_deriv _).comp s (h3.add h4)).const_mul (exp (w*r))
  have h6 := ((erf_deriv _).comp s (h3.sub h4)).const_mul (exp (-(w*r)))
  have e1 : exp (w*r)*exp (-(r/2*(√s)⁻¹ + w*√s)^2) = exp (-(w^2)*s)*exp (-r^2/(4*s)) := by
    rw [← exp_add,← exp_add]
    congr 1
    field_simp
    rw [h2]
    ring
  have e2 : exp (-(w*r))*exp (-(r/2*(√s)⁻¹ - w*√s)^2) = exp (-(w^2)*s)*exp (-r^2/(4*s)) := by
    rw [← exp_add,← exp_add]
    congr 1
    field_simp
    rw [h2]
    ring
  refine (h5.add h6).congr_deriv ?_
  rw [← mul_assoc,← mul_assoc]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.inv_apply] at *
  rw [e1,e2,h2]
  ring

theorem laplace {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    IntegrableOn (fun s => ((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s))) (Ioi 0) ∧
    ∫ s in Ioi (0:ℝ), ((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s)) = 2*√π/r*exp (-(w*r)) := by
  let L := exp (w*r)*(√π/2) + exp (-(w*r))*(√π/2)
  let G := Function.update (primitive w r) 0 L
  have hG {s : ℝ} (hs : 0 < s) : HasDerivAt G (-(r/2*((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s)))) s := by
    refine (primitive_deriv hs).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with t ht
    exact Function.update_of_ne ht.ne' _ _
  have hs0 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sqrt_pos.mpr hs
  have hi0 : Tendsto (fun s : ℝ => r/2*(√s)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hs0).const_mul_atTop (half_pos hr)
  have hw0 : Tendsto (fun s : ℝ => w*√s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs0).const_mul w
  have h0 : ContinuousWithinAt G (Ici 0) 0 := by
    refine continuousWithinAt_update_same.mpr ?_
    rw [show Ici (0:ℝ) \ {0} = Ioi 0 by ext t; simp [lt_iff_le_and_ne,eq_comm]]
    exact ((erf_top.comp (hi0.atTop_add hw0)).const_mul _).add
      ((erf_top.comp (hi0.atTop_add hw0.neg)).const_mul _)
  have hi1 : Tendsto (fun s : ℝ => r/2*(√s)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul (r/2)
  have hw1 : Tendsto (fun s : ℝ => w*√s) atTop atTop := tendsto_sqrt_atTop.const_mul_atTop hw
  have h1 : Tendsto G atTop (𝓝 (exp (w*r)*(√π/2) + exp (-(w*r))*(-(√π/2)))) := by
    have h2 : Tendsto (primitive w r) atTop (𝓝 (exp (w*r)*(√π/2) + exp (-(w*r))*(-(√π/2)))) :=
      ((erf_top.comp (hi1.add_atTop hw1)).const_mul _).add
        ((erf_bot.comp (hi1.add_atBot (tendsto_neg_atTop_atBot.comp hw1))).const_mul _)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (Function.update_of_ne hs.ne' _ _).symm
  have hn : ∀ s ∈ Ioi (0:ℝ), -(r/2*((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s))) ≤ 0 := by
    intro s hs
    have hs' : 0 < s := hs
    exact neg_nonpos.mpr (by positivity)
  have i1 := (integrableOn_Ioi_deriv_of_nonpos h0 (fun s hs => hG hs) hn h1).const_mul (-(2/r))
  have i2 := integral_Ioi_of_hasDerivAt_of_nonpos h0 (fun s hs => hG hs) hn h1
  have e (s : ℝ) : -(2/r)*(-(r/2*((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s)))) =
      ((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-r^2/(4*s)) := by field_simp
  refine ⟨i1.congr (ae_of_all _ e),?_⟩
  rw [← integral_congr_ae (ae_of_all _ e),integral_const_mul,i2]
  have e3 : G 0 = L := Function.update_self _ _ _
  rw [e3]
  unfold L
  field_simp
  ring

/-! The two constants. -/

def yukawa (w r : ℝ) : ℝ := exp (-(w*r))/(4*π*r)

theorem constant_cube : ((√(4*π))⁻¹)^3*(2*√π) = (4*π)⁻¹ := by
  have hp := pi_pos
  have h3 : 0 < √π := sqrt_pos.mpr hp
  have h2 := mul_self_sqrt hp.le
  have h1 : √(4*π) = 2*√π := by
    rw [sqrt_mul (by norm_num)]
    congr 1
    rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
  rw [h1]
  field_simp
  nlinarith

theorem field_integrable {w : ℝ} (hw : 0 < w) {x : X} (hx : x ≠ 0) : IntegrableOn
    (fun s => exp (-(w^2)*s)*(gauss s (x 0)*gauss s (x 1)*gauss s (x 2))) (Ioi 0) := by
  have h : IntegrableOn (fun s => ((√(4*π))⁻¹)^3*(((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-len x^2/(4*s))))
    (Ioi 0) := (laplace hw (len_pos hx)).1.const_mul _
  refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only
  rw [gauss_product hs]
  ring

theorem field_eq {w : ℝ} (hw : 0 < w) {x : X} (hx : x ≠ 0) : field (w^2) x = yukawa w (len x) := by
  have h := (laplace hw (len_pos hx)).2
  have h1 : field (w^2) x = ((√(4*π))⁻¹)^3 *
      ∫ s in Ioi (0:ℝ), ((√s)⁻¹*s⁻¹)*exp (-(w^2)*s)*exp (-len x^2/(4*s)) := by
    unfold field
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [gauss_product hs]
    ring
  have hl := len_pos hx
  rw [h1,h,yukawa]
  calc
    _ = ((√(4*π))⁻¹)^3*(2*√π)*(exp (-(w*len x))/len x) := by ring
    _ = _ := by rw [constant_cube]; field_simp

theorem corner_eq {w : ℝ} (hw : 0 < w) : corner (w^2) = (w-1)/(4*π) := by
  let x (t : ℝ) : X := fun d => if d = 0 then t else 0
  have hx {t : ℝ} (ht : 0 < t) : x t ≠ 0 := fun h => ht.ne' (by simpa [x] using congrFun h 0)
  have hl {t : ℝ} (ht : 0 < t) : len (x t) = t := by
    unfold len
    simp [x,sqrt_sq ht.le]
  let κ := min (w^2) 1
  have hk : 0 < κ := lt_min (by positivity) one_pos
  have h1 : Tendsto (fun t : ℝ => ∫ s in Ioi (0:ℝ), (exp (-1*s) - exp (-(w^2)*s)) *
      (gauss s (x t 0)*gauss s (x t 1)*gauss s (x t 2))) (𝓝[>] 0) (𝓝 (corner (w^2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ((√(4*π))⁻¹)^3*|1-w^2| * (s^(-(1/2):ℝ)*exp (-κ*s))) ?_ ?_
      ((power_integrable hk (by norm_num : (-1:ℝ) < -(1/2))).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h2 := (field_integrable one_pos (hx ht)).sub (field_integrable hw (hx ht))
      refine h2.aestronglyMeasurable.congr (ae_of_all _ fun s => ?_)
      simp only [Pi.sub_apply,one_pow]
      ring
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      have hs' : 0 < s := hs
      have h2 := exp_change hs' (min_le_right (w^2) 1) (min_le_left (w^2) 1)
      have h3 : exp (-len (x t)^2/(4*s)) ≤ 1 := exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      rw [gauss_product hs',norm_mul,Real.norm_of_nonneg (by positivity :
        0 ≤ ((√(4*π))⁻¹)^3 * ((√s)⁻¹*s⁻¹) * exp (-len (x t)^2/(4*s))),← inv_root hs']
      calc
        _ ≤ (|1-w^2| * s*exp (-κ*s))*(((√(4*π))⁻¹)^3 * ((√s)⁻¹*s⁻¹) * 1) := by gcongr; exact h2
        _ = _ := by field_simp
    · have hs' : 0 < s := hs
      have h2 : Continuous fun t : ℝ => ((√(4*π))⁻¹)^3 * ((√s)⁻¹*s⁻¹) * exp (-t^2/(4*s)) := by fun_prop
      have h3 := ((h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul
        (exp (-1*s) - exp (-(w^2)*s))
      have h4 : gauss s 0*gauss s 0*gauss s 0 =
          ((√(4*π))⁻¹)^3 * ((√s)⁻¹*s⁻¹) * exp (-(0:ℝ)^2/(4*s)) := by
        have h5 := gauss_product hs' (0:X)
        simpa [len] using h5
      rw [h4]
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [gauss_product hs',hl ht]
  have h2 : Tendsto (fun t : ℝ => (4*π)⁻¹*(t⁻¹*(exp (-(1*t)) - exp (-(w*t))))) (𝓝[>] 0)
      (𝓝 ((4*π)⁻¹*(w-1))) := by
    have h3 (a : ℝ) : HasDerivAt (fun t : ℝ => exp (-(a*t))) (-a) 0 := by
      have h4 := (((hasDerivAt_id (0:ℝ)).const_mul a).neg).exp
      simpa using h4
    have h5 := ((h3 1).sub (h3 w)).tendsto_slope_zero_right
    refine Tendsto.const_mul _ ?_
    rw [show w-1 = -1 - -w by ring]
    refine h5.congr fun t => ?_
    simp
  have h3 : (w-1)/(4*π) = (4*π)⁻¹*(w-1) := by ring
  rw [h3]
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have h4 : ∫ s in Ioi (0:ℝ), (exp (-1*s) - exp (-(w^2)*s)) *
      (gauss s (x t 0)*gauss s (x t 1)*gauss s (x t 2)) = field (1^2) (x t) - field (w^2) (x t) := by
    unfold field
    rw [← integral_sub (field_integrable one_pos (hx ht)) (field_integrable hw (hx ht))]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [one_pow]
    ring
  rw [h4,field_eq one_pos (hx ht),field_eq hw (hx ht),hl ht,yukawa,yukawa]
  field_simp

end Ordered.Profile.Built.Flat
end
