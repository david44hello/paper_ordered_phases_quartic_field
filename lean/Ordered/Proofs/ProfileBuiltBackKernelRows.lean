-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBack
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Row estimates for the propagator (t+L)⁻¹ of a heat semigroup: weights with |Lv| ≤ v/8, the square with a weight, the resolvent identity, and the two dyadic sums over the mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Thermal

section BackRows
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {L : ι → ι → ℝ}
  {T : ℝ → ι → ι → ℝ} {A₀ : ℝ}

/-- The maximum principle for a weight. -/
theorem backRow_weight (h : MarkovHeatSemigroup w L T A₀) {v : ι → ℝ}
    (hL : ∀ i, -(v i/8) ≤ matAct L v i) {t : ℝ} (ht : 1 ≤ t) (i : ι) :
    ∑ j, w j * freeResolvent T t i j * v j ≤ v i / (t-1/8) := by
  have ht0 : 0 < t-1/8 := by linarith
  rw [le_div_iff₀ ht0,← freeResolvent_left_inv h (zero_lt_one.trans_le ht) v i,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hL j])
    (mul_nonneg (h.hω j).le (freeResolvent_nonneg h i j))

/-- The resolvent identity. -/
theorem backRow_identity (h : MarkovHeatSemigroup w L T A₀) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (i j : ι) : freeResolvent T a i j - freeResolvent T b i j =
      (b-a) * ∑ l, w l * freeResolvent T a i l * freeResolvent T b l j := by
  have h₁ := freeResolvent_left_inv h ha (fun l => freeResolvent T b l j) i
  have h₂ (l : ι) : w l * freeResolvent T a i l *
      (matAct L (fun u => freeResolvent T b u j) l + a * freeResolvent T b l j) =
      (if l = j then freeResolvent T a i l else 0) -
        (b-a) * (w l * freeResolvent T a i l * freeResolvent T b l j) := by
    have h₃ := freeResolvent_eq h hb l j
    have h₄ : matAct L (fun u => freeResolvent T b u j) l =
        (if l = j then (w l)⁻¹ else 0) - b * freeResolvent T b l j := by linarith
    rw [h₄]
    have := (h.hω l).ne'
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun l _ => h₂ l,Finset.sum_sub_distrib,← Finset.mul_sum] at h₁
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h₁
  linarith

theorem backRow_product (h : MarkovHeatSemigroup w L T A₀) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (i j : ι) : ∑ l, w l * freeResolvent T a i l * freeResolvent T b l j ≤
      7 * A₀ * (Real.sqrt a)⁻¹ := by
  have hb := ha.trans hab
  have h₁ := freeResolvent_row_L2 h ha i
  have h₂ := freeResolvent_row_L2 h hb j
  have h₃ : (Real.sqrt b)⁻¹ ≤ (Real.sqrt a)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hab)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 7*A₀ by linarith [h.hA₀])
  have h₅ : ∑ l, w l * freeResolvent T a i l * freeResolvent T b l j ≤
      (wL2Sq w (freeResolvent T a i) + wL2Sq w (freeResolvent T b j)) / 2 := by
    unfold wL2Sq
    rw [← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [freeResolvent_symm h b l j]
    have := mul_nonneg (h.hω l).le (sq_nonneg (freeResolvent T a i l - freeResolvent T b j l))
    linarith
  linarith

theorem backRow_product_nonneg (h : MarkovHeatSemigroup w L T A₀) (a b : ℝ) (i j : ι) :
    0 ≤ ∑ l, w l * freeResolvent T a i l * freeResolvent T b l j :=
  Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (h.hω l).le (freeResolvent_nonneg h i l))
    (freeResolvent_nonneg h l j)

/-- One step in the mass, at most by a factor two. -/
theorem backRow_step (h : MarkovHeatSemigroup w L T A₀) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2*a) (i j : ι) : 0 ≤ freeResolvent T a i j - freeResolvent T b i j ∧
      freeResolvent T a i j - freeResolvent T b i j ≤ 7 * A₀ * Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have h₀ := h.hA₀
  rw [backRow_identity h ha0 (ha0.trans_le hab)]
  refine ⟨mul_nonneg (by linarith) (backRow_product_nonneg h a b i j),?_⟩
  refine (mul_le_mul (show b-a ≤ a by linarith) (backRow_product h ha hab i j)
    (backRow_product_nonneg h a b i j) ha0.le).trans_eq ?_
  have hs := Real.sqrt_pos.mpr ha0
  nth_rw 1 [← Real.mul_self_sqrt ha0.le]
  field_simp

/-- Induction over factors of two. -/
theorem backRow_doubling {p : ℝ → Prop} (h₁ : ∀ t, 1 ≤ t → t ≤ 2 → p t)
    (h₂ : ∀ t, 2 ≤ t → p (t/2) → p t) (t : ℝ) (ht : 1 ≤ t) : p t := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  induction n generalizing t with
  | zero => exact absurd hn (by simpa using ht)
  | succ n ih =>
    rcases le_total t 2 with h | h
    · exact h₁ t ht h
    · refine h₂ t h (ih _ (by linarith) ?_)
      rw [pow_succ] at hn
      linarith

theorem backRow_variance (h : MarkovHeatSemigroup w L T A₀) (i : ι) (t : ℝ) (ht : 1 ≤ t) :
    0 ≤ freeResolvent T 1 i i - freeResolvent T t i i ∧
      freeResolvent T 1 i i - freeResolvent T t i i ≤ 28 * A₀ * Real.sqrt t := by
  have h₀ := h.hA₀
  refine backRow_doubling (p := fun t => 0 ≤ freeResolvent T 1 i i - freeResolvent T t i i ∧
    freeResolvent T 1 i i - freeResolvent T t i i ≤ 28 * A₀ * Real.sqrt t) ?_ ?_ t ht
  · intro t ht h2
    have h₁ := backRow_step h le_rfl ht (by linarith) i i
    refine ⟨h₁.1,h₁.2.trans ?_⟩
    have h₂ := Real.sqrt_le_sqrt ht
    have h₃ := mul_le_mul_of_nonneg_left h₂ h₀.le
    rw [Real.sqrt_one] at h₃ ⊢
    linarith
  · intro t ht ih
    have h₁ := backRow_step h (show 1 ≤ t/2 by linarith) (show t/2 ≤ t by linarith) (by linarith) i i
    refine ⟨by linarith [h₁.1,ih.1],?_⟩
    have h₂ : Real.sqrt (t/2) ≤ 4/5 * Real.sqrt t := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by linarith)]
      linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ h₀.le
    linarith [h₁.2,ih.2]

theorem backRow_cube (h : MarkovHeatSemigroup w L T A₀) (i : ι) (t : ℝ) (ht : 1 ≤ t) :
    (∀ j, freeResolvent T t i j ≤ freeResolvent T 1 i j) ∧
      ∑ j, w j * (freeResolvent T 1 i j^3 - freeResolvent T t i j^3) ≤ 294 * A₀^2 * ell t := by
  have h₀ := h.hA₀
  have step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
      ∑ j, w j * (freeResolvent T a i j^3 - freeResolvent T b i j^3) ≤ 147 * A₀^2 := by
    have hs := Real.sqrt_pos.mpr (show 0 < a by linarith)
    have h₁ : ∑ j, w j * (freeResolvent T a i j^3 - freeResolvent T b i j^3) ≤
        21 * A₀ * Real.sqrt a * wL2Sq w (freeResolvent T a i) := by
      unfold wL2Sq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨h₂,h₃⟩ := backRow_step h ha hab hb i j
      have h₄ := freeResolvent_nonneg h (v := b) i j
      have h₅ := freeResolvent_nonneg h (v := a) i j
      set x := freeResolvent T a i j
      set y := freeResolvent T b i j
      have h₆ : x^3-y^3 ≤ 3*x^2*(x-y) := by
        have := mul_nonneg h₂ (mul_nonneg h₂ (show 0 ≤ 2*x+y by linarith))
        linarith
      have h₇ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*x^2 by positivity)
      have h₈ := mul_le_mul_of_nonneg_left (h₆.trans h₇) (h.hω j).le
      linarith
    refine h₁.trans ((mul_le_mul_of_nonneg_left (freeResolvent_row_L2 h ha i)
      (by positivity)).trans_eq ?_)
    field_simp
    ring
  refine backRow_doubling (p := fun t => (∀ j, freeResolvent T t i j ≤ freeResolvent T 1 i j) ∧
      ∑ j, w j * (freeResolvent T 1 i j^3 - freeResolvent T t i j^3) ≤ 294 * A₀^2 * ell t) ?_ ?_ t ht
  · intro t ht h2
    refine ⟨fun j => by linarith [(backRow_step h le_rfl ht (by linarith) i j).1],
      (step le_rfl ht (by linarith)).trans ?_⟩
    have := mul_nonneg (sq_nonneg A₀) (Real.log_nonneg ht)
    unfold ell
    linarith [sq_nonneg A₀]
  · intro t ht ih
    have h1 : 1 ≤ t/2 := by linarith
    refine ⟨fun j => (sub_nonneg.mp
      (backRow_step h h1 (show t/2 ≤ t by linarith) (by linarith) i j).1).trans (ih.1 j),?_⟩
    have h₁ := step h1 (show t/2 ≤ t by linarith) (by linarith)
    have h₂ := add_le_add ih.2 h₁
    rw [← Finset.sum_add_distrib] at h₂
    refine (le_of_eq (Finset.sum_congr rfl fun j _ => by ring)).trans (h₂.trans ?_)
    have h₃ : ell (t/2) = ell t - Real.log 2 := by
      unfold ell
      rw [Real.log_div (by linarith) (by norm_num)]
      ring
    have h₄ : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg A₀)
    rw [h₃]
    linarith

/-- The heat semigroup acting on a function, with the generator on the function. -/
theorem backRow_generator (h : MarkovHeatSemigroup w L T A₀) (f : ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun r => ∑ j, w j * T r j i * f j) (-∑ j, w j * T s j i * matAct L f j) s := by
  have h₁ : -∑ j, w j * T s j i * matAct L f j =
      ∑ j, w j * (-matAct L (fun u => T s u i) j) * f j := by
    have h₂ := h.hL.self_adjoint (fun j => T s j i) f
    unfold wInner at h₂
    rw [h₂,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h₁]
  exact HasDerivAt.fun_sum fun j _ => ((h.hasDeriv j i s).const_mul (w j)).mul_const (f j)

theorem backRow_heat (h : MarkovHeatSemigroup w L T A₀) {v : ι → ℝ}
    (hL : ∀ i, -(v i/8) ≤ matAct L v i) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    ∑ j, w j * T s i j * v j ≤ Real.exp (s/8) * v i := by
  let f (r : ℝ) := Real.exp (-(r/8)) * ∑ j, w j * T r j i * v j
  have hd (r : ℝ) : HasDerivAt f (Real.exp (-(r/8)) *
      (-∑ j, w j * T r j i * (v j/8 + matAct L v j))) r := by
    have h₁ : HasDerivAt (fun r : ℝ => Real.exp (-(r/8))) (Real.exp (-(r/8)) * (-(1/8))) r :=
      ((hasDerivAt_id' r).div_const 8).neg.exp
    convert h₁.mul (backRow_generator h v i r) using 1
    have h₂ : ∑ j, w j * T r j i * (v j/8 + matAct L v j) =
        (∑ j, w j * T r j i * v j)/8 + ∑ j, w j * T r j i * matAct L v j := by
      rw [Finset.sum_div,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h₂]
    ring
  have hm : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).hasDerivWithinAt) fun r hr => ?_
    have hr' : 0 ≤ r := interior_subset hr
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr ?_)
    exact Finset.sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (h.hω j).le (h.nonneg r hr' j i)) (by linarith [hL j])
  have h₁ := hm self_mem_Ici (show s ∈ Ici (0:ℝ) from hs) hs
  have h₂ : f 0 = v i := by
    simp only [f,h.p_zero]
    have := (h.hω i).ne'
    simp [this]
  rw [h₂] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (s/8)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h₃
  exact (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [h.symm s hs i j])).trans h₃

/-- The square of the propagator keeps the shorter heat time. -/
theorem backRow_square (h : MarkovHeatSemigroup w L T A₀) {t : ℝ} (ht : 1 ≤ t) (i j : ι) :
    IntegrableOn (fun s => 2 * (Real.exp (-t*s) * T s i j) * tailResolvent T t s i j) (Ioi 0) ∧
      freeResolvent T t i j^2 =
        ∫ s in Ioi (0:ℝ), 2 * (Real.exp (-t*s) * T s i j) * tailResolvent T t s i j := by
  have hv0 : 0 < t := by linarith
  let f : ℝ → ℝ := fun s => -(tailResolvent T t s i j)^2
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivAt f
      (2 * (Real.exp (-t*s) * T s i j) * tailResolvent T t s i j) s := by
    intro s hs
    convert ((hasDerivAt_tailResolvent h hv0 hs i j).pow 2).neg using 1
    ring
  have hc : ContinuousWithinAt f (Ici 0) 0 :=
    ((continuousWithinAt_tailResolvent_zero h hv0 i j).pow 2).neg
  have hl : Tendsto f atTop (𝓝 0) := by
    have hrt : Tendsto (fun s => tailResolvent T t s i j) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        rw [show (0:ℝ) = (w j)⁻¹ * (0/t) by ring]
        exact tendsto_const_nhds.mul ((tendsto_exp_neg_mul_atTop hv0).div_const t))
      filter_upwards [Ici_mem_atTop (0:ℝ)] with s hs
      rw [Real.norm_eq_abs,abs_of_nonneg (tailResolvent_nonneg h (v := t) hs i j)]
      exact tailResolvent_le_weight h hv0 hs i j
    simpa [f] using (hrt.pow 2).neg
  have hn : ∀ s ∈ Ioi (0:ℝ),
      0 ≤ 2 * (Real.exp (-t*s) * T s i j) * tailResolvent T t s i j := fun s hs =>
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le
      (h.nonneg s hs.out.le i j))) (tailResolvent_nonneg h (v := t) hs.out.le i j)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn hl]
  simp [f,tailResolvent,freeResolvent]

theorem backRow_square_weight (h : MarkovHeatSemigroup w L T A₀) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hL : ∀ i, -(v i/8) ≤ matAct L v i) {t : ℝ} (ht : 1 ≤ t) (i : ι) :
    ∑ j, w j * freeResolvent T t i j^2 * v j ≤ 40 * A₀ * (Real.sqrt t)⁻¹ * v i := by
  have h₀ := h.hA₀
  have ht0 : 0 < t := by linarith
  have ha : 0 < t/2 := by linarith
  have hint (j : ι) := (backRow_square h ht i j).1.const_mul (w j * v j)
  have h₁ : ∑ j, w j * freeResolvent T t i j^2 * v j = ∫ s in Ioi (0:ℝ), ∑ j, w j * v j *
      (2 * (Real.exp (-t*s) * T s i j) * tailResolvent T t s i j) := by
    rw [setIntegral_finset_sum_fn _ fun j _ => hint j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,← (backRow_square h ht i j).2]
    ring
  let F (s : ℝ) := 2*A₀*v i*(Real.exp (-t/2*s) + 2*(Real.exp (-(t/2)*s)*(Real.sqrt s)⁻¹))
  obtain ⟨h₂,h₃⟩ := integral_exp_div_sqrt_Ioi_le ha
  have h₄ : IntegrableOn (fun s => Real.exp (-t/2*s)) (Ioi 0) := by
    simpa only [neg_div] using integrableOn_exp_neg_mul_Ioi ha 0
  have hF : IntegrableOn F (Ioi 0) := (h₄.add (h₂.const_mul 2)).const_mul _
  rw [h₁]
  refine (setIntegral_mono_on (integrableOn_finset_sum_fn _ fun j _ => hint j) hF
    measurableSet_Ioi fun s hs => ?_).trans ?_
  · have hs0 : 0 < s := hs
    have h₅ : 0 ≤ (Real.sqrt s)⁻¹ := by positivity
    have h₆ (j : ι) : tailResolvent T t s i j ≤ A₀*(1+2*(Real.sqrt s)⁻¹) :=
      (tailResolvent_le_heat h ht hs0 i j).trans (mul_le_mul_of_nonneg_left
        (by linarith [div_le_one_of_le₀ ht ht0.le]) h₀.le)
    calc
      _ ≤ ∑ j, w j * v j * (2 * (Real.exp (-t*s) * T s i j) * (A₀*(1+2*(Real.sqrt s)⁻¹))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₆ j)
          (mul_nonneg zero_le_two (mul_nonneg (Real.exp_pos _).le (h.nonneg s hs0.le i j))))
          (mul_nonneg (h.hω j).le (hv j))
      _ = 2*Real.exp (-t*s)*(A₀*(1+2*(Real.sqrt s)⁻¹)) * ∑ j, w j * T s i j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2*Real.exp (-t*s)*(A₀*(1+2*(Real.sqrt s)⁻¹)) * (Real.exp (s/8) * v i) :=
        mul_le_mul_of_nonneg_left (backRow_heat h hL hs0.le i) (by positivity)
      _ = (2*A₀*(1+2*(Real.sqrt s)⁻¹)*v i) * Real.exp (-t*s+s/8) := by
        rw [Real.exp_add]; ring
      _ ≤ (2*A₀*(1+2*(Real.sqrt s)⁻¹)*v i) * Real.exp (-(t/2)*s) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (by positivity) (hv i))
        have := mul_nonneg hs0.le (show 0 ≤ t/2-1/8 by linarith)
        linarith
      _ = F s := by
        dsimp only [F]
        rw [show -t/2*s = -(t/2)*s by ring]
        ring
  · have h₅ : ∫ s in Ioi (0:ℝ), Real.exp (-t/2*s) = 2/t := by
      have := integral_exp_neg_mul_Ioi ha 0
      rw [show -t/2 = -(t/2) by ring,this]
      simp
    have h₆ : ∫ s in Ioi (0:ℝ), F s = 2*A₀*v i*(2/t +
        2*∫ s in Ioi (0:ℝ), Real.exp (-(t/2)*s)*(Real.sqrt s)⁻¹) := by
      dsimp only [F]
      rw [integral_const_mul,integral_add h₄ (h₂.const_mul 2),integral_const_mul,h₅]
    rw [h₆]
    have hs := Real.sqrt_pos.mpr ht0
    have h₇ : (Real.sqrt (t/2))⁻¹ ≤ 3/2*(Real.sqrt t)⁻¹ := by
      rw [show 3/2*(Real.sqrt t)⁻¹ = (2/3*Real.sqrt t)⁻¹ by rw [mul_inv]; norm_num]
      refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow,Real.sq_sqrt ht0.le]
      linarith
    have h₈ : 2/t ≤ 2*(Real.sqrt t)⁻¹ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hs ?_) zero_le_two
      rw [Real.sqrt_le_left ht0.le]
      nlinarith
    refine (mul_le_mul_of_nonneg_left (show _ ≤ 11*(Real.sqrt t)⁻¹ by linarith)
      (mul_nonneg (by positivity) (hv i))).trans ?_
    have : 0 ≤ A₀*v i*(Real.sqrt t)⁻¹ := mul_nonneg (mul_nonneg h₀.le (hv i)) (by positivity)
    linarith

end BackRows

end Ordered.Profile.Built
end
