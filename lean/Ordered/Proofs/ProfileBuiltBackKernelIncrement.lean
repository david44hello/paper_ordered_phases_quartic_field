-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackKernelRows

/-! The cube of the propagator against the increments of H f, estimated by duality. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackIncrement
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w v : ι → ℝ} {L : ι → ι → ℝ}
  {T : ℝ → ι → ι → ℝ} {A₀ : ℝ}

omit [DecidableEq ι] in
theorem backInc_schur (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) {K : ι → ι → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K j i = K i j) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (row : ∀ i, ∑ j, w j * K i j ≤ R) (col : ∀ i, ∑ j, w j * K i j * v j ≤ S * v i) (f : ι → ℝ) :
    Weighted.energy w v (Weighted.act w K f) ≤ R * S * Weighted.energy w v f := by
  refine (Weighted.both (fun i => (hw i).le) hv hK hs hR hS row (fun i => ?_) f).1
  have h : Weighted.mass w (Weighted.conjugate K v) i = (∑ j, w j * K i j * v j) / v i := by
    unfold Weighted.mass Weighted.conjugate
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact (div_le_iff₀ (hv i)).mpr (col i)

omit [DecidableEq ι] in
theorem backInc_inner (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (f g : ι → ℝ) :
    Weighted.inner w v f g ≤ Real.sqrt (Weighted.energy w v f) * Real.sqrt (Weighted.energy w v g) := by
  have h := Weighted.pairing (fun i => (hw i).le) (fun i => (hv i).le) f g
  rw [← Real.sqrt_mul (Weighted.energy_nonneg (fun i => (hw i).le) (fun i => (hv i).le) f)]
  exact Real.le_sqrt_of_sq_le h

/-- The increment of the heat flow against the function itself, by the mean value theorem. -/
theorem backInc_pairing (h : MarkovHeatSemigroup w L T A₀) (hv : ∀ i, 0 < v i)
    (hL : ∀ i, -(v i/8) ≤ matAct L v i) (u : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Weighted.inner w v u (fun i => u i - Weighted.act w (T s) u i) ≤
      s * (Real.sqrt (Weighted.energy w v u) *
        Real.sqrt (Real.exp (s/8) * Weighted.energy w v (matAct L u))) := by
  let f (r : ℝ) := ∑ i, w i * v i * u i * ∑ j, w j * T r j i * u j
  let f' (r : ℝ) := ∑ i, w i * v i * u i * -∑ j, w j * T r j i * matAct L u j
  have hd (r : ℝ) : HasDerivAt f (f' r) r :=
    HasDerivAt.fun_sum fun i _ => (backRow_generator h u i r).const_mul _
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' hs
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  have h₀ : f 0 = ∑ i, w i * v i * u i * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [h.p_zero]
    have := (h.hω i).ne'
    simp [this]
  have h₁ : Weighted.inner w v u (fun i => u i - Weighted.act w (T s) u i) = f 0 - f s := by
    rw [h₀,Weighted.inner,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₂ : Weighted.act w (T s) u i = ∑ j, w j * T s j i * u j :=
      Finset.sum_congr rfl fun j _ => by rw [h.symm s hs.le i j]
    rw [h₂]
    ring
  have h₃ : f' x = -Weighted.inner w v u (Weighted.act w (T x) (matAct L u)) := by
    rw [Weighted.inner,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₂ : Weighted.act w (T x) (matAct L u) i = ∑ j, w j * T x j i * matAct L u j :=
      Finset.sum_congr rfl fun j _ => by rw [h.symm x hx.1.le i j]
    rw [h₂]
    ring
  rw [h₃,sub_zero,eq_div_iff hs.ne'] at he
  rw [h₁,show f 0 - f s = s * Weighted.inner w v u (Weighted.act w (T x) (matAct L u)) by linarith]
  refine mul_le_mul_of_nonneg_left ((backInc_inner h.hω hv _ _).trans ?_) hs.le
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  refine (backInc_schur h.hω hv (h.nonneg x hx.1.le) (fun i j => h.symm x hx.1.le j i) zero_le_one
    (Real.exp_pos (s/8)).le (fun i => (h.markov x hx.1.le i).le) (fun i => ?_) _).trans_eq (by rw [one_mul])
  exact (backRow_heat h hL hx.1.le i).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [hx.2])) (hv i).le)

/-- The increments of H f over heat time s. -/
theorem backInc_bound (h : MarkovHeatSemigroup w L T A₀) (hv : ∀ i, 0 < v i)
    (hL : ∀ i, -(v i/8) ≤ matAct L v i) {t : ℝ} (ht : 1 ≤ t) (f : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    let u := Weighted.act w (freeResolvent T t) (Weighted.act w (freeResolvent T t) f)
    Weighted.increment w v (T s) u ≤ 58 * (s * Real.exp (s/8)) * (t⁻¹)^3 * Weighted.energy w v f := by
  intro u
  let K := freeResolvent T t
  let g := Weighted.act w K f
  have ht0 : 0 < t := by linarith
  have hw := h.hω
  have hE (g : ι → ℝ) := Weighted.energy_nonneg (fun i => (hw i).le) (fun i => (hv i).le) g
  set q := t⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr ht0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ ht
  have htq : t*q = 1 := mul_inv_cancel₀ ht0.ne'
  have hK (f : ι → ℝ) : Weighted.energy w v (Weighted.act w K f) ≤
      (2*q)*(2*q) * Weighted.energy w v f := by
    refine backInc_schur hw hv (freeResolvent_nonneg h) (fun i j => freeResolvent_symm h t j i)
      (by positivity) (by positivity) (fun i => ?_) (fun i => ?_) f
    · rw [freeResolvent_row_sum h ht0 i,one_div]
      linarith
    · refine (backRow_weight h hL ht i).trans ?_
      rw [div_eq_mul_inv,mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hv i).le
      rw [show 2*q = (t/2)⁻¹ by rw [inv_div]; ring]
      exact inv_anti₀ (by linarith) (by linarith)
  have hg := hK f
  have hu := hK g
  have hLu (i : ι) : matAct L u i = g i - t*u i := by
    have h₁ : matAct L u i = ∑ l, w l * g l * matAct L (fun j => K j l) i := by
      unfold matAct
      simp only [u,Weighted.act,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
        simp only [g,K,Weighted.act,Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
    have h₂ (l : ι) : w l * g l * matAct L (fun j => K j l) i =
        (if i = l then g l else 0) - t * (w l * K i l * g l) := by
      have h₃ := freeResolvent_eq h ht0 i l
      have h₄ : matAct L (fun j => K j l) i = (if i = l then (w i)⁻¹ else 0) - t*K i l := by
        linarith
      rw [h₄]
      split_ifs with hi
      · subst hi
        have := (hw i).ne'
        field_simp
      · ring
    rw [h₁,Finset.sum_congr rfl fun l _ => h₂ l,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  have hl : Weighted.energy w v (matAct L u) ≤ 40*q^2*Weighted.energy w v f := by
    have h₁ : Weighted.energy w v (matAct L u) ≤
        2*Weighted.energy w v g + 2*t^2*Weighted.energy w v u := by
      unfold Weighted.energy
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hLu]
      have := mul_nonneg (mul_pos (hw i) (hv i)).le (sq_nonneg (g i+t*u i))
      linarith
    have h₂ := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
      (show 0 ≤ 2*t^2 by positivity)
    have h₃ : 2*t^2*(2*q*(2*q)*(2*q*(2*q)*Weighted.energy w v f)) =
        32*(t*q)^2*q^2*Weighted.energy w v f := by ring
    rw [h₃,htq] at h₂
    linarith
  have hu' : Weighted.energy w v u ≤ 16*q^4*Weighted.energy w v f := by
    refine (hu.trans (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq (by ring)
  set E := Weighted.energy w v f
  have hE0 : 0 ≤ E := hE f
  have he1 : 1 ≤ Real.exp (s/8) := Real.one_le_exp (by linarith)
  set e := Real.exp (s/8)
  have h₁ : Real.sqrt (Weighted.energy w v u) ≤ 4*q^2*Real.sqrt E := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hu'.trans_eq ?_⟩
    rw [mul_pow,Real.sq_sqrt hE0]
    ring
  have h₂ : Real.sqrt (e*Weighted.energy w v (matAct L u)) ≤ 7*e*q*Real.sqrt E := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hE0]
    have h₃ := mul_le_mul_of_nonneg_left hl (show 0 ≤ e by linarith)
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 (show 0 ≤ e by linarith))
      (show 0 ≤ q^2*E by positivity)
    have h₅ : 0 ≤ e*(q^2*E) := by positivity
    linarith
  have h₃ := (backInc_pairing h hv hL u hs).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)) hs.le)
  have h₄ : s*(4*q^2*Real.sqrt E*(7*e*q*Real.sqrt E)) = 28*(s*e)*q^3*E := by
    rw [show s*(4*q^2*Real.sqrt E*(7*e*q*Real.sqrt E)) =
      28*(s*e)*q^3*(Real.sqrt E*Real.sqrt E) by ring,Real.mul_self_sqrt hE0]
  rw [h₄] at h₃
  have h₅ : Weighted.energy w (fun i => Weighted.act w (T s) v i - v i) u ≤
      s/8*e*Weighted.energy w v u := by
    unfold Weighted.energy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₆ : e - 1 ≤ s/8*e := by
      have h₇ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(s/8))) (Real.exp_pos (s/8)).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₇
      linarith
    have h₈ : Weighted.act w (T s) v i - v i ≤ s/8*e*v i := by
      have h₉ : Weighted.act w (T s) v i ≤ e*v i := backRow_heat h hL hs.le i
      linarith [mul_le_mul_of_nonneg_right h₆ (hv i).le]
    have := mul_le_mul_of_nonneg_left h₈ (mul_nonneg (hw i).le (sq_nonneg (u i)))
    linarith
  have h₆ : s/8*e*Weighted.energy w v u ≤ 2*(s*e)*q^3*E := by
    refine (mul_le_mul_of_nonneg_left hu' (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 2*(s*e)*q^3*E by positivity)
    linarith
  rw [Weighted.increment_eq w v (T s) u (fun i j => h.symm s hs.le j i) (h.markov s hs.le)]
  linarith

/-- The cube against a nonnegative function which vanishes at the base point. -/
theorem backInc_cube (h : MarkovHeatSemigroup w L T A₀) {t : ℝ} (ht : 1 ≤ t) (i : ι) {y : ι → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hi : y i = 0) :
    IntegrableOn (fun s => Real.exp (-t*s) * (1+s⁻¹) * ∑ j, w j * T s i j * y j) (Ioi 0) ∧
      ∑ j, w j * freeResolvent T t i j^3 * y j ≤ 27 * A₀^2 *
        ∫ s in Ioi (0:ℝ), Real.exp (-t*s) * (1+s⁻¹) * ∑ j, w j * T s i j * y j := by
  have he : (fun s => Real.exp (-t*s) * (1+s⁻¹) * ∑ j, w j * T s i j * y j) = fun s =>
      ∑ j, (w j * y j) * (if i = j then 0 else Real.exp (-t*s) * (1+s⁻¹) * T s i j) := by
    funext s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · subst hj; rw [hi]; ring
    · ring
  have hint (j : ι) : IntegrableOn (fun s => (w j * y j) *
      (if i = j then 0 else Real.exp (-t*s) * (1+s⁻¹) * T s i j)) (Ioi 0) := by
    by_cases hj : i = j
    · subst hj; simp
    · simp only [hj,↓reduceIte]
      exact (hm_cube_bound h ht hj).1.const_mul _
  rw [he]
  refine ⟨integrableOn_finset_sum_fn _ fun j _ => hint j,?_⟩
  rw [setIntegral_finset_sum_fn _ fun j _ => hint j,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  by_cases hj : i = j
  · subst hj; simp [hi]
  · simp only [hj,↓reduceIte]
    have := mul_le_mul_of_nonneg_left (hm_cube_bound h ht hj).2 (mul_nonneg (h.hω j).le (hy j))
    linarith

theorem backInc_kernel (h : MarkovHeatSemigroup w L T A₀) (hv : ∀ i, 0 < v i)
    (hL : ∀ i, -(v i/8) ≤ matAct L v i) {t : ℝ} (ht : 1 ≤ t) (f : ι → ℝ) :
    let u := Weighted.act w (freeResolvent T t) (Weighted.act w (freeResolvent T t) f)
    Weighted.energy w v (fun i => ∑ j, w j * freeResolvent T t i j^3 * |u i - u j|) ≤
      58 * (972*A₀^2)^2 * (t⁻¹)^4 * Weighted.energy w v f := by
  intro u
  have ht0 : 0 < t := by linarith
  have hw := h.hω
  have hE (g : ι → ℝ) := Weighted.energy_nonneg (fun i => (hw i).le) (fun i => (hv i).le) g
  let q (i : ι) := ∑ j, w j * freeResolvent T t i j^3 * |u i - u j|
  let y (s : ℝ) (i : ι) := ∑ j, w j * T s i j * |u i - u j|
  let F (s : ℝ) (i : ι) := Real.exp (-t*s) * (1+s⁻¹) * y s i
  have hF (i : ι) := backInc_cube h ht i (y := fun j => |u i - u j|) (fun j => abs_nonneg _) (by simp)
  have hq (i : ι) : 0 ≤ q i := Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hw j).le (pow_nonneg (freeResolvent_nonneg h i j) 3)) (abs_nonneg _)
  change Weighted.energy w v q ≤ _
  set E := Weighted.energy w v f
  have hE0 : 0 ≤ E := hE f
  set X := Real.sqrt (Weighted.energy w v q)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  set B := Real.sqrt (58*(t⁻¹)^3*E)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hy (s : ℝ) (hs : 0 < s) : Weighted.energy w v (y s) ≤
      58 * (s * Real.exp (s/8)) * (t⁻¹)^3 * E := by
    refine le_trans ?_ (backInc_bound h hv hL ht f hs)
    unfold Weighted.energy Weighted.increment Scale.pair
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ := Weighted.jensen (fun j => (hw j).le) (h.nonneg s hs.le) (fun j => |u i - u j|) i
    have h₂ : Weighted.mass w (T s) i = 1 := h.markov s hs.le i
    rw [h₂,one_mul] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (mul_pos (hw i) (hv i)).le).trans_eq ?_
    change w i * v i * (∑ j, w j * T s i j * |u i - u j|^2) =
      ∑ j, w i * w j * (v i * T s i j * (u i - u j)^2)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq_abs]
    ring
  have hpoint (s : ℝ) (hs : 0 < s) : ∑ i, w i * v i * q i * F s i ≤
      X * B * 8 * (Real.exp (-(t/2)*s) * (Real.sqrt s)⁻¹) := by
    have h₁ : ∑ i, w i * v i * q i * F s i =
        Real.exp (-t*s) * (1+s⁻¹) * Weighted.inner w v q (y s) := by
      unfold Weighted.inner
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [F]; ring
    have hr := Real.sqrt_pos.mpr hs
    have h₂ : Real.sqrt (Weighted.energy w v (y s)) ≤ B * (Real.sqrt s * Real.exp (s/8)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,(hy s hs).trans ?_⟩
      rw [mul_pow,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (by positivity)]
      have h₃ : Real.exp (s/8) ≤ Real.exp (s/8)^2 :=
        le_self_pow₀ (Real.one_le_exp (by linarith)) (by norm_num)
      have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 58*(t⁻¹)^3*E*s by positivity)
      linarith
    rw [h₁]
    refine (mul_le_mul_of_nonneg_left ((backInc_inner hw hv q (y s)).trans
      (mul_le_mul_of_nonneg_left h₂ hX)) (by positivity)).trans ?_
    have h₅ : (1+s⁻¹)*Real.sqrt s ≤ 8*Real.exp (s/8)*(Real.sqrt s)⁻¹ := by
      have h₆ := Real.add_one_le_exp (s/8)
      have h₇ : (1+s⁻¹)*Real.sqrt s = (s+1)*(Real.sqrt s)⁻¹ := by
        have h₈ : s⁻¹ = (Real.sqrt s)⁻¹*(Real.sqrt s)⁻¹ := by
          rw [← mul_inv,Real.mul_self_sqrt hs.le]
        have h₉ : s = Real.sqrt s*Real.sqrt s := (Real.mul_self_sqrt hs.le).symm
        rw [h₈]
        nth_rw 4 [h₉]
        field_simp
      rw [h₇]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h₆ : Real.exp (-t*s)*(Real.exp (s/8)*Real.exp (s/8)) ≤ Real.exp (-(t/2)*s) := by
      rw [← Real.exp_add,← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_nonneg hs.le (show 0 ≤ t/2-1/4 by linarith)
      linarith
    calc
      _ = X*B*(Real.exp (-t*s)*Real.exp (s/8))*((1+s⁻¹)*Real.sqrt s) := by ring
      _ ≤ X*B*(Real.exp (-t*s)*Real.exp (s/8))*(8*Real.exp (s/8)*(Real.sqrt s)⁻¹) :=
        mul_le_mul_of_nonneg_left h₅ (by positivity)
      _ = X*B*8*(Real.sqrt s)⁻¹*(Real.exp (-t*s)*(Real.exp (s/8)*Real.exp (s/8))) := by ring
      _ ≤ X*B*8*(Real.sqrt s)⁻¹*Real.exp (-(t/2)*s) :=
        mul_le_mul_of_nonneg_left h₆ (by positivity)
      _ = _ := by ring
  have hint (i : ι) := (hF i).1.const_mul (w i * v i * q i)
  obtain ⟨h₂,h₃⟩ := integral_exp_div_sqrt_Ioi_le (show 0 < t/2 by linarith)
  have h₁ : Weighted.energy w v q ≤ 27*A₀^2*∫ s in Ioi (0:ℝ), ∑ i, w i * v i * q i * F s i := by
    rw [setIntegral_finset_sum_fn _ fun i _ => hint i,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left (hF i).2 (mul_nonneg (mul_pos (hw i) (hv i)).le (hq i))
    change w i * v i * q i * q i ≤ _ at this
    linarith
  have h₄ : ∫ s in Ioi (0:ℝ), ∑ i, w i * v i * q i * F s i ≤ X*B*8*(9/2*(Real.sqrt t)⁻¹) := by
    refine (setIntegral_mono_on (integrableOn_finset_sum_fn _ fun i _ => hint i)
      (h₂.const_mul (X*B*8)) measurableSet_Ioi hpoint).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (h₃.trans ?_) (by positivity)
    have h₇ : (Real.sqrt (t/2))⁻¹ ≤ 3/2*(Real.sqrt t)⁻¹ := by
      rw [show 3/2*(Real.sqrt t)⁻¹ = (2/3*Real.sqrt t)⁻¹ by rw [mul_inv]; norm_num]
      have hs := Real.sqrt_pos.mpr ht0
      refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow,Real.sq_sqrt ht0.le]
      linarith
    linarith
  set Y := 972*A₀^2*B*(Real.sqrt t)⁻¹
  have hY : 0 ≤ Y := by positivity
  have h₅ : X*X ≤ X*Y := by
    rw [Real.mul_self_sqrt (hE q)]
    refine (h₁.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))).trans_eq ?_
    simp only [Y]
    ring
  have h₆ : X ≤ Y := by
    rcases hX.eq_or_lt with h₀ | h₀
    · rw [← h₀]; exact hY
    · exact le_of_mul_le_mul_left h₅ h₀
  have h₇ : Weighted.energy w v q = X^2 := (Real.sq_sqrt (hE q)).symm
  rw [h₇]
  refine (pow_le_pow_left₀ hX h₆ 2).trans_eq ?_
  simp only [Y,mul_pow,inv_pow]
  rw [Real.sq_sqrt ht0.le,Real.sq_sqrt (by positivity)]
  simp only [inv_pow]
  field_simp

end BackIncrement

end Ordered.Profile.Built
end
