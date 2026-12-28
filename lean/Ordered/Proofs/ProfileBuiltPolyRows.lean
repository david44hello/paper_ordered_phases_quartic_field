-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rows of the propagator (t+L)⁻¹, of its powers and of the cube difference against a slow weight, from the heat bound alone. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {k : ℕ} {w : Fin k → ℝ} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ t : ℝ}

/-- A nonnegative function which the generator moves by at most an eighth of itself. -/
def Slow (L : Fin k → Fin k → ℝ) (f : Fin k → ℝ) : Prop :=
  ∀ i, 0 ≤ f i ∧ |matAct L f i| ≤ f i / 8

theorem act_zero (h : MarkovHeatSemigroup w L T A₀) (f : Fin k → ℝ) (i : Fin k) :
    Weighted.act w (T 0) f i = f i := by
  unfold Weighted.act
  rw [Finset.sum_eq_single i]
  · rw [h.p_zero,ite_eq_left rfl,mul_inv_cancel₀ (h.hω i).ne',one_mul]
  · intro j _ hj
    rw [h.p_zero,ite_eq_right (Ne.symm hj),mul_zero,zero_mul]
  · simp

theorem act_deriv (h : MarkovHeatSemigroup w L T A₀) (f : Fin k → ℝ) (i : Fin k) {s : ℝ}
    (hs : 0 < s) : HasDerivAt (fun u => Weighted.act w (T u) f i)
      (-Weighted.act w (T s) (matAct L f) i) s := by
  have hd : ∀ j, HasDerivAt (fun u => T u i j) (-matAct L (fun u => T s u i) j) s := fun j =>
    (h.hasDeriv j i s).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs] with u hu using h.symm u (le_of_lt hu) i j)
  have hh := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((hd j).const_mul (w j)).mul_const (f j)
  refine hh.congr_deriv ?_
  unfold Weighted.act matAct
  simp only [mul_neg,neg_mul,Finset.sum_neg_distrib,neg_inj,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.symm s hs.le i u]
  have := h.hL.symm j u
  linear_combination (T s u i * f j) * this

theorem act_continuous (h : MarkovHeatSemigroup w L T A₀) (f : Fin k → ℝ) (i : Fin k) :
    Continuous fun s => Weighted.act w (T s) f i := by
  have := fun j => h.continuous_p i j
  unfold Weighted.act
  fun_prop

/-- A slow weight grows by at most e^{s/8} along the heat flow. -/
theorem growth (h : MarkovHeatSemigroup w L T A₀) {f : Fin k → ℝ} (hf : Slow L f) (i : Fin k)
    {s : ℝ} (hs : 0 ≤ s) : Weighted.act w (T s) f i ≤ Real.exp (s/8) * f i := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => Real.exp (-u/8)) (Real.exp (-u/8) * (-1/8)) u :=
    fun u => (((hasDerivAt_id' u).neg).div_const 8).exp
  have ha : AntitoneOn (fun u => Real.exp (-u/8) * Weighted.act w (T u) f i) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by have := act_continuous h f i; fun_prop) ?_ ?_
    · intro u hu
      rw [interior_Ici] at hu
      exact ((hd u).mul (act_deriv h f i hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hq : HasDerivAt (fun u => Real.exp (-u/8) * Weighted.act w (T u) f i) _ u :=
        (hd u).mul (act_deriv h f i hu)
      rw [hq.deriv]
      have : 0 ≤ Weighted.act w (T u) f i / 8 + Weighted.act w (T u) (matAct L f) i := by
        unfold Weighted.act
        rw [Finset.sum_div,← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        have h₁ := mul_nonneg (h.hω j).le (h.nonneg u (le_of_lt hu) i j)
        have h₂ := (abs_le.mp (hf j).2).1
        nlinarith
      have he := Real.exp_pos (-u/8)
      nlinarith
  have hh := ha (mem_Ici.mpr le_rfl) hs hs
  simp only [neg_zero,zero_div,Real.exp_zero,one_mul,act_zero h] at hh
  have he : Real.exp (s/8) * Real.exp (-s/8) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have := mul_le_mul_of_nonneg_left hh (Real.exp_pos (s/8)).le
  rwa [← mul_assoc,he,one_mul] at this

theorem tail_tendsto (h : MarkovHeatSemigroup w L T A₀) (ht : 0 < t) (i j : Fin k) :
    Tendsto (fun s => tailResolvent T t s i j) atTop (𝓝 0) := by
  have hh : Tendsto (fun s => (w j)⁻¹ * (Real.exp (-t*s)/t)) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_mul_atTop ht).div_const t).const_mul (w j)⁻¹
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [Ici_mem_atTop (0:ℝ)] with s hs using tailResolvent_nonneg h hs i j
  · filter_upwards [Ici_mem_atTop (0:ℝ)] with s hs using tailResolvent_le_weight h ht hs i j

/-- Powers of the propagator, retaining the shortest heat time. -/
theorem power (h : MarkovHeatSemigroup w L T A₀) (ht : 0 < t) (i j : Fin k) (n : ℕ) :
    IntegrableOn (fun s => Real.exp (-t*s) * T s i j * ((n+1:ℕ) * tailResolvent T t s i j^n)) (Ioi 0) ∧
      freeResolvent T t i j^(n+1) =
        ∫ s in Ioi (0:ℝ), Real.exp (-t*s) * T s i j * ((n+1:ℕ) * tailResolvent T t s i j^n) := by
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivAt (fun s => -tailResolvent T t s i j^(n+1))
      (Real.exp (-t*s) * T s i j * ((n+1:ℕ) * tailResolvent T t s i j^n)) s := by
    intro s hs
    refine ((hasDerivAt_tailResolvent h ht hs i j).pow (n+1)).neg.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    ring
  have hc : ContinuousWithinAt (fun s => -tailResolvent T t s i j^(n+1)) (Ici 0) 0 :=
    ((continuousWithinAt_tailResolvent_zero h ht i j).pow (n+1)).neg
  have hn : ∀ s ∈ Ioi (0:ℝ), 0 ≤ Real.exp (-t*s) * T s i j *
      ((n+1:ℕ) * tailResolvent T t s i j^n) := fun s hs =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (h.nonneg s (le_of_lt hs) i j))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (tailResolvent_nonneg h (le_of_lt hs) i j) _))
  have hl : Tendsto (fun s => -tailResolvent T t s i j^(n+1)) atTop (𝓝 0) := by
    simpa using ((tail_tendsto h ht i j).pow (n+1)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn hl]
  change _ = 0 - -(freeResolvent T t i j)^(n+1)
  ring

/-- One row of a power against a slow weight. -/
theorem power_row (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) {f : Fin k → ℝ}
    (hf : Slow L f) (i : Fin k) (n : ℕ) (g : ℝ → ℝ)
    (hg : IntegrableOn (fun s => Real.exp (-(t-1/8)*s) * g s) (Ioi 0))
    (hb : ∀ s > 0, ∀ j, (n+1:ℕ) * tailResolvent T t s i j^n ≤ g s) :
    ∑ j, w j * freeResolvent T t i j^(n+1) * f j ≤
      (∫ s in Ioi (0:ℝ), Real.exp (-(t-1/8)*s) * g s) * f i := by
  have ht₀ : 0 < t := by linarith
  have hi := fun j => ((power h ht₀ i j n).1.const_mul (w j)).mul_const (f j)
  have he : ∑ j, w j * freeResolvent T t i j^(n+1) * f j = ∫ s in Ioi (0:ℝ), ∑ j,
      w j * (Real.exp (-t*s) * T s i j * ((n+1:ℕ) * tailResolvent T t s i j^n)) * f j := by
    rw [setIntegral_finset_sum_fn _ fun j _ => hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(power h ht₀ i j n).2,integral_mul_const,integral_const_mul]
  rw [he,← integral_mul_const]
  refine setIntegral_mono_on (integrableOn_finset_sum_fn _ fun j _ => hi j) (hg.mul_const _)
    measurableSet_Ioi fun s hs => ?_
  have hs' : (0:ℝ) < s := hs
  have hg₀ : 0 ≤ g s := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (tailResolvent_nonneg h hs'.le i i) _)) (hb s hs' i)
  calc
    _ ≤ ∑ j, Real.exp (-t*s) * g s * (w j * T s i j * f j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h₁ : 0 ≤ Real.exp (-t*s) * (w j * T s i j * f j) := mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (h.hω j).le (h.nonneg s hs'.le i j)) (hf j).1)
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hb s hs' j) h₁).trans_eq ?_) <;> ring
    _ = Real.exp (-t*s) * g s * Weighted.act w (T s) f i := by rw [← Finset.mul_sum]; rfl
    _ ≤ Real.exp (-t*s) * g s * (Real.exp (s/8) * f i) :=
      mul_le_mul_of_nonneg_left (growth h hf i hs'.le) (mul_nonneg (Real.exp_pos _).le hg₀)
    _ = _ := by
      have : Real.exp (-(t-1/8)*s) = Real.exp (-t*s) * Real.exp (s/8) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      ring

theorem shifted_inv (ht : 1 ≤ t) : (t-1/8)⁻¹ ≤ 8/7*t⁻¹ ∧ (Real.sqrt (t-1/8))⁻¹ ≤ 8/7*(Real.sqrt t)⁻¹ := by
  have ht₀ : 0 < t := by linarith
  have h₁ : 7/8*t ≤ t-1/8 := by linarith
  have h₂ : 7/8*Real.sqrt t ≤ Real.sqrt (t-1/8) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow,Real.sq_sqrt ht₀.le]
    linarith
  constructor
  · refine (inv_anti₀ (by positivity) h₁).trans_eq ?_
    rw [mul_inv]; norm_num
  · refine (inv_anti₀ (by positivity) h₂).trans_eq ?_
    rw [mul_inv]; norm_num

theorem first_row (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) {f : Fin k → ℝ}
    (hf : Slow L f) (i : Fin k) : Weighted.act w (freeResolvent T t) f i ≤ 2*t⁻¹ * f i := by
  have hv : 0 < t-1/8 := by linarith
  have hh := power_row h ht hf i 0 (fun _ => 1)
    (by simpa using integrableOn_exp_neg_mul_Ioi hv 0) (fun s _ j => by simp)
  simp only [mul_one,zero_add,pow_one,integral_exp_neg_mul_Ioi hv 0,mul_zero,Real.exp_zero] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (hf i).1)
  rw [one_div]
  have := inv_nonneg.mpr (zero_le_one.trans ht)
  linarith [(shifted_inv ht).1]

theorem tail_le (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) {s : ℝ} (hs : 0 < s)
    (i j : Fin k) : tailResolvent T t s i j ≤ A₀*(1+2*(Real.sqrt s)⁻¹) := by
  refine (tailResolvent_le_heat h ht hs i j).trans (mul_le_mul_of_nonneg_left ?_ h.hA₀.le)
  have : 1/t ≤ 1 := by rw [div_le_one (by linarith)]; exact ht
  linarith

theorem second_row (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) {f : Fin k → ℝ}
    (hf : Slow L f) (i : Fin k) :
    Weighted.act w (fun i j => freeResolvent T t i j^2) f i ≤ 16*A₀*(Real.sqrt t)⁻¹ * f i := by
  have hv : 0 < t-1/8 := by linarith
  have hs := integral_exp_div_sqrt_Ioi_le hv
  have he := integrableOn_exp_neg_mul_Ioi hv 0
  have hfun : (fun s : ℝ => Real.exp (-(t-1/8)*s) * (2*A₀*(1+2*(Real.sqrt s)⁻¹))) =
      fun s => 2*A₀*Real.exp (-(t-1/8)*s) + 4*A₀*(Real.exp (-(t-1/8)*s)*(Real.sqrt s)⁻¹) := by
    funext s; ring
  have hh := power_row h ht hf i 1 (fun s => 2*A₀*(1+2*(Real.sqrt s)⁻¹))
    (by rw [hfun]; exact (he.const_mul _).add (hs.1.const_mul _)) (fun s hs' j => by
      have := tail_le h ht hs' i j
      push_cast
      rw [pow_one]
      linarith)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (hf i).1)
  rw [hfun,integral_add (he.const_mul _) (hs.1.const_mul _),integral_const_mul,integral_const_mul,
    integral_exp_neg_mul_Ioi hv 0]
  have h₁ := shifted_inv ht
  have hq : t⁻¹ ≤ (Real.sqrt t)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have hA := h.hA₀
  have h₂ : (∫ s in Ioi (0:ℝ), Real.exp (-(t-1/8)*s)*(Real.sqrt s)⁻¹) ≤ 24/7*(Real.sqrt t)⁻¹ := by
    linarith [hs.2]
  have h₃ : Real.exp (-(t-1/8)*0)/(t-1/8) ≤ 8/7*(Real.sqrt t)⁻¹ := by
    rw [mul_zero,Real.exp_zero,one_div]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h₂ hA.le,mul_le_mul_of_nonneg_left h₃ hA.le]

theorem free_mono (h : MarkovHeatSemigroup w L T A₀) {r : ℝ} (hr : 1 ≤ r) (hrt : r ≤ t)
    (i j : Fin k) : 0 ≤ freeResolvent T t i j ∧ freeResolvent T t i j ≤ freeResolvent T r i j :=
  ⟨freeResolvent_nonneg h i j,sub_nonneg.mp (freeResolvent_mass_diff h hr hrt i j).1⟩

theorem cube_sub {a b d : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hd : a-b ≤ d) : a^3-b^3 ≤ 3*d*a^2 := by
  have h₁ : a^3-b^3 = (a-b)*(a^2+a*b+b^2) := by ring
  have h₂ : a^2+a*b+b^2 ≤ 3*a^2 := by nlinarith
  rw [h₁]
  calc _ ≤ (a-b)*(3*a^2) := mul_le_mul_of_nonneg_left h₂ (by linarith)
    _ ≤ d*(3*a^2) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by ring

/-- One dyadic step of the cube difference. -/
theorem cube_step (h : MarkovHeatSemigroup w L T A₀) {r : ℝ} (hr : 1 ≤ r) (hrt : r ≤ t)
    (ht : t ≤ 2*r) {f : Fin k → ℝ} (hf : Slow L f) (i : Fin k) :
    ∑ j, w j * (freeResolvent T r i j^3 - freeResolvent T t i j^3) * f j ≤ 336*A₀^2 * f i := by
  have hs : (1:ℝ) ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr
  have hs' : Real.sqrt t ≤ 3/2*Real.sqrt r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by linarith)]
    linarith
  have hd : ∀ j, freeResolvent T r i j - freeResolvent T t i j ≤ 7*A₀*Real.sqrt r := fun j => by
    refine (freeResolvent_mass_diff h hr hrt i j).2.trans ?_
    nlinarith [h.hA₀]
  calc
    _ ≤ ∑ j, 3*(7*A₀*Real.sqrt r) * (w j * freeResolvent T r i j^2 * f j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hm := free_mono h hr hrt i j
      have hh := mul_le_mul_of_nonneg_left (cube_sub hm.1 hm.2 (hd j))
        (mul_nonneg (h.hω j).le (hf j).1)
      linarith
    _ = 3*(7*A₀*Real.sqrt r) * Weighted.act w (fun i j => freeResolvent T r i j^2) f i := by
      rw [← Finset.mul_sum]; rfl
    _ ≤ 3*(7*A₀*Real.sqrt r) * (16*A₀*(Real.sqrt r)⁻¹ * f i) :=
      mul_le_mul_of_nonneg_left (second_row h hr hf i) (by have := h.hA₀; positivity)
    _ = _ := by field_simp; ring

/-- The cube difference has a logarithmic row. -/
theorem cube_row (h : MarkovHeatSemigroup w L T A₀) (ht : 1 ≤ t) {f : Fin k → ℝ}
    (hf : Slow L f) (i : Fin k) :
    ∑ j, w j * (freeResolvent T 1 i j^3 - freeResolvent T t i j^3) * f j ≤ 672*A₀^2*ell t * f i := by
  have main : ∀ n : ℕ, ∀ r : ℝ, 1 ≤ r → r ≤ 2^n →
      ∑ j, w j * (freeResolvent T 1 i j^3 - freeResolvent T r i j^3) * f j ≤ 336*A₀^2*n * f i := by
    intro n
    induction n with
    | zero =>
      intro r h₁ h₂
      have : r = 1 := le_antisymm (by simpa using h₂) h₁
      subst this
      simp
    | succ n ih =>
      intro r h₁ h₂
      have h₃ : max 1 (r/2) ≤ r := max_le h₁ (by linarith)
      have h₄ : r ≤ 2*max 1 (r/2) := by linarith [le_max_right (1:ℝ) (r/2)]
      have h₅ : max 1 (r/2) ≤ 2^n := max_le (one_le_pow₀ (by norm_num)) (by rw [pow_succ] at h₂; linarith)
      have a := ih _ (le_max_left _ _) h₅
      have b := cube_step h (le_max_left _ _) h₃ h₄ hf i
      have e : ∑ j, w j * (freeResolvent T 1 i j^3 - freeResolvent T r i j^3) * f j =
          ∑ j, w j * (freeResolvent T 1 i j^3 - freeResolvent T (max 1 (r/2)) i j^3) * f j +
          ∑ j, w j * (freeResolvent T (max 1 (r/2)) i j^3 - freeResolvent T r i j^3) * f j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      push_cast
      linarith
  have hl := Real.log_nonneg ht
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : t ≤ 2^(⌈Real.log t / Real.log 2⌉₊) := by
    rw [← Real.log_le_log_iff (by linarith) (by positivity),Real.log_pow]
    exact (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
  have hn : ((⌈Real.log t / Real.log 2⌉₊:ℕ):ℝ) ≤ 2*ell t := by
    have h₁ := (Nat.ceil_lt_add_one (div_nonneg hl (by linarith : (0:ℝ) ≤ Real.log 2))).le
    have h₂ : Real.log t / Real.log 2 ≤ 2*Real.log t := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    unfold ell
    linarith
  refine (main _ t ht hp).trans (mul_le_mul_of_nonneg_right ?_ (hf i).1)
  have := h.hA₀
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 336*A₀^2)]

end Ordered.Profile.Built.Poly
end
