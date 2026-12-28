-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowLaw

/-! The linear equation for the trigonometric averages of the corrected path,
and its solution. The one-time laws agree with those of the free observation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I] {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} {B : Input M μ} {V : (I → ℝ) → ℝ}

omit [Fintype I] in
lemma power_pos [Fintype I] (l : I → ℝ) (t : ℝ) : 0 ≤ power M l t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma power_le (l : I → ℝ) {t : ℝ} (ht : 0 ≤ t) : power M l t ≤ power M l 0 := by
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (M.r_pos ht k).le (rate_le M ht k) 2)
    (sq_nonneg _)

variable (hV : Well V)
include hV

lemma inn_int {t : ℝ} (ht : 0 ≤ t) (k : I) : Integrable (fun x => inn B V t x k) (law B V) := by
  have hp := probability (B := B) hV
  unfold inn
  rw [max_eq_right ht]
  exact (coord_int hV ht k).add (vel_prod hV k 0 t).swap.integral_prod_left

lemma kick_facts (l : I → ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) :
    Integrable (fun x => kick B l t s x ^ 2) (law B V) ∧
      (∫ x, kick B l t s x ^ 2 ∂law B V) ≤ (Fintype.card I) * ((s-t) * power M l t) ∧
      (∀ c k, Integrable (fun x => Real.sin (tone B V l c t x) *
        (B.W s x k - B.W t x k)) (law B V) ∧
        (∫ x, Real.sin (tone B V l c t x) * (B.W s x k - B.W t x k) ∂law B V) = 0) := by
  have hp := probability (B := B) hV
  have hl := (jump_indep (B := B) hV ht hs).1
  have hj := jump_meas B t s
  have hq : 0 < Real.sqrt (s-t) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hx (k : I) : Test (fun y : I → ℝ => y k) :=
    test_of (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) fun _ => rfl
  have h1 (k : I) : (∫ y, y k ∂white I) = 0 := by
    have h := (white_standard I).parts k (fun _ => 1) (Test.const 1)
    simpa [Test.D_const] using h
  have h2 (k : I) : (∫ y, y k ^ 2 ∂white I) = 1 := by
    simp_rw [sq]
    rw [(white_standard I).parts k _ (hx k)]
    have he (y) : D (e k) (fun y : I → ℝ => y k) y = 1 := by
      unfold D
      have := congrArg (fun L : (I → ℝ) →L[ℝ] ℝ => L (e k))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).hasFDerivAt (x := y)).fderiv
      refine this.trans ?_
      simp [e]
    simp [he]
  have lift {f : (I → ℝ) → ℝ} (hf : Test f) : Integrable (fun x => f (jump B t s x)) (law B V) ∧
      (∫ x, f (jump B t s x) ∂law B V) = ∫ y, f y ∂white I := by
    have h := (white_standard I).moment f hf
    rw [← hl] at h ⊢
    have hm := hf.smooth.continuous.aestronglyMeasurable (μ := (law B V).map (jump B t s))
    exact ⟨(integrable_map_measure hm hj.aemeasurable).mp h,(integral_map hj.aemeasurable hm).symm⟩
  let a : I → ℝ := fun k => Real.sqrt (s-t) * (l k * M.r t k)
  have hW (x k) : B.W s x k - B.W t x k = Real.sqrt (s-t) * jump B t s x k := by
    simp only [jump,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp
  have hk (x) : kick B l t s x = ∑ k, a k * jump B t s x k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hW]; unfold a; ring
  have hsum : Integrable (fun x => (Fintype.card I:ℝ) * ∑ k, a k ^ 2 * jump B t s x k ^ 2) (law B V) :=
    (integrable_finsetSum _ fun k _ => (lift ((hx k).pow 2)).1.const_mul (a k ^ 2)).const_mul _
  have hle (x) : kick B l t s x ^ 2 ≤ (Fintype.card I:ℝ) * ∑ k, a k ^ 2 * jump B t s x k ^ 2 := by
    rw [hk]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => a k * jump B t s x k)
    simpa only [mul_pow,Finset.card_univ] using h
  have hkm : Measurable (kick B l t s) := by
    have : kick B l t s = fun x => ∑ k, a k * jump B t s x k := funext hk
    rw [this]
    exact Finset.measurable_fun_sum _ fun k _ => ((measurable_pi_apply k).comp hj).const_mul _
  have hki : Integrable (fun x => kick B l t s x ^ 2) (law B V) :=
    hsum.mono' (hkm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  refine ⟨hki,(integral_mono hki hsum hle).trans (le_of_eq ?_),fun c k => ?_⟩
  · rw [integral_const_mul,integral_finsetSum _ fun k _ => (lift ((hx k).pow 2)).1.const_mul (a k ^ 2)]
    simp_rw [integral_const_mul,(lift ((hx _).pow 2)).2,h2,mul_one]
    have ha : (∑ k, a k ^ 2) = (s-t) * power M l t := by
      unfold power
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [a,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hs.le)]
    rw [ha]
  · have hT : Measurable (tone B V l c t) := (tone_past hV l c ht).mono (past_le B t) le_rfl
    have hi := (tone_indep (B := B) hV l c ht hs).comp Real.measurable_sin (measurable_pi_apply k)
    have hji := (lift (hx k)).1
    have i₁ : Integrable (fun x => Real.sin (tone B V l c t x) * jump B t s x k) (law B V) :=
      hji.bdd_mul (c := 1) (Real.measurable_sin.comp hT).aestronglyMeasurable
        (ae_of_all _ fun x => Real.abs_sin_le_one _)
    have he (x) : Real.sin (tone B V l c t x) * (B.W s x k - B.W t x k) =
        Real.sqrt (s-t) * (Real.sin (tone B V l c t x) * jump B t s x k) := by rw [hW]; ring
    simp_rw [he]
    refine ⟨i₁.const_mul _,?_⟩
    have hm := hi.integral_fun_mul_eq_mul_integral
      (Real.measurable_sin.comp hT).aestronglyMeasurable
      ((measurable_pi_apply k).comp hj).aestronglyMeasurable
    simp only [Function.comp_def] at hm
    rw [integral_const_mul,hm,(lift (hx k)).2,h1,mul_zero,mul_zero]

theorem wave_step (l : I → ℝ) (c T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t s, 0 ≤ t → t < s → s ≤ T →
    |wave B V l c s - wave B V l c t * Real.exp (-((s-t) * power M l t)/2)| ≤
      C * ((s-t) * Real.sqrt (s-t)) := by
  have hp := probability (B := B) hV
  choose C₁ hC₁ hlag using fun k => lag_bound (B := B) hV k T
  let N : ℝ := Fintype.card I
  let K := N * ∑ k, l k ^ 2 * C₁ k
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hK : 0 ≤ K := mul_nonneg hN (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hC₁ k))
  let Q := N * power M l 0
  have hQ : 0 ≤ Q := mul_nonneg hN (power_pos l 0)
  refine ⟨3 * (K * Real.sqrt |T|) + (K + Q)/2,by positivity,fun t s ht hs hsT => ?_⟩
  have hs' := ht.trans hs.le
  have hd : 0 < s-t := sub_pos.mpr hs
  let q := Real.sqrt (s-t)
  have hq : 0 < q := Real.sqrt_pos.mpr hd
  have hqq : q*q = s-t := Real.mul_self_sqrt hd.le
  have hqT : q ≤ Real.sqrt |T| := Real.sqrt_le_sqrt ((by linarith : s-t ≤ T).trans (le_abs_self _))
  let A := fun x => ∑ k, l k * lag B V k t s x
  let u := fun x => tone B V l c t x + kick B l t s x
  obtain ⟨hki,hkb,hks⟩ := kick_facts (B := B) hV l ht hs
  have hTm : Measurable (tone B V l c t) := (tone_past hV l c ht).mono (past_le B t) le_rfl
  have hkm : Measurable (kick B l t s) := Finset.measurable_fun_sum _ fun k _ =>
    (((measurable_pi_apply k).comp (B.mw s)).sub ((measurable_pi_apply k).comp (B.mw t))).const_mul _
  have hum : Measurable u := hTm.add hkm
  have hAm : Measurable A := Finset.measurable_fun_sum _ fun k _ => (lag_meas hV k ht hs.le).const_mul _
  have hAi : Integrable (fun x => N * ∑ k, l k ^ 2 * lag B V k t s x ^ 2) (law B V) :=
    (integrable_finsetSum _ fun k _ => (hlag k t s ht hs.le hsT).1.const_mul (l k ^ 2)).const_mul _
  have hAle (x) : A x ^ 2 ≤ N * ∑ k, l k ^ 2 * lag B V k t s x ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => l k * lag B V k t s x)
    simpa only [mul_pow,Finset.card_univ] using h
  have hA2 : Integrable (fun x => A x ^ 2) (law B V) :=
    hAi.mono' (hAm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hAle x)
  have hAb : (∫ x, A x ^ 2 ∂law B V) ≤ K * (s-t)^2 := by
    refine (integral_mono hA2 hAi hAle).trans ?_
    rw [integral_const_mul,integral_finsetSum _ fun k _ => (hlag k t s ht hs.le hsT).1.const_mul (l k ^ 2)]
    simp_rw [integral_const_mul]
    change _ ≤ N * (∑ k, l k ^ 2 * C₁ k) * (s-t)^2
    rw [mul_assoc,Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hN
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlag k t s ht hs.le hsT).2 (sq_nonneg _)
  have hA1 : Integrable A (law B V) := ((memLp_two_iff_integrable_sq hAm.aestronglyMeasurable).mpr hA2
    ).integrable one_le_two
  have htone (x) : tone B V l c s x = u x + A x := by
    simp only [tone,u,A,kick,lag,add_assoc]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have bdd {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable f (law B V) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have c₁ : Integrable (fun x => Real.cos (u x + A x)) (law B V) :=
    bdd (Real.measurable_cos.comp (hum.add hAm)) fun _ => Real.abs_cos_le_one _
  have c₂ : Integrable (fun x => Real.cos (u x)) (law B V) :=
    bdd (Real.measurable_cos.comp hum) fun _ => Real.abs_cos_le_one _
  have c₃ : Integrable (fun x => A x * Real.sin (u x)) (law B V) :=
    hA1.mul_bdd (c := 1) (Real.measurable_sin.comp hum).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_sin_le_one _)
  have c₄ : Integrable (fun x => A x * Real.sin (tone B V l c t x)) (law B V) :=
    hA1.mul_bdd (c := 1) (Real.measurable_sin.comp hTm).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_sin_le_one _)
  have hzero : (∫ x, A x * Real.sin (tone B V l c t x) ∂law B V) = 0 := by
    have hh : Measurable[past B t] (fun x => Real.sin (tone B V l c t x)) :=
      Real.measurable_sin.comp (tone_past hV l c ht)
    have d₁ (k) : Integrable (fun x => inn B V s x k - inn B V t x k) (law B V) :=
      (inn_int hV hs' k).sub (inn_int hV ht k)
    have z₁ (k) := past_zero (B := B) hV hh (fun _ => Real.abs_sin_le_one _) (d₁ k)
      (fun A hA => inn_event hV ht hs.le hA k)
    have i₁ (k) : Integrable (fun x => Real.sin (tone B V l c t x) *
        (inn B V s x k - inn B V t x k)) (law B V) :=
      (d₁ k).bdd_mul (c := 1) (Real.measurable_sin.comp hTm).aestronglyMeasurable
        (ae_of_all _ fun _ => Real.abs_sin_le_one _)
    have he (x) : A x * Real.sin (tone B V l c t x) =
        ∑ k, (l k * (Real.sin (tone B V l c t x) * (inn B V s x k - inn B V t x k)) -
          l k * M.r t k * (Real.sin (tone B V l c t x) * (B.W s x k - B.W t x k))) := by
      simp only [A,lag,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have i₂ (k) (_ : k ∈ Finset.univ) : Integrable (fun x =>
        l k * (Real.sin (tone B V l c t x) * (inn B V s x k - inn B V t x k)) -
          l k * M.r t k * (Real.sin (tone B V l c t x) * (B.W s x k - B.W t x k))) (law B V) :=
      ((i₁ k).const_mul _).sub ((hks c k).1.const_mul _)
    simp_rw [he]
    rw [integral_finsetSum _ i₂]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_sub ((i₁ k).const_mul _) ((hks c k).1.const_mul _),integral_const_mul,
      integral_const_mul,z₁ k,(hks c k).2]
    simp
  have hmain : wave B V l c s - wave B V l c t * Real.exp (-((s-t) * power M l t)/2) =
      (∫ x, (Real.cos (u x + A x) - Real.cos (u x) + A x * Real.sin (u x)) ∂law B V) -
        ∫ x, (A x * Real.sin (u x) - A x * Real.sin (tone B V l c t x)) ∂law B V := by
    rw [← kick_average hV l c ht hs,integral_sub c₃ c₄,hzero,
      integral_add (f := fun x => Real.cos (u x + A x) - Real.cos (u x)) (c₁.sub c₂) c₃,
      integral_sub c₁ c₂]
    unfold wave
    simp_rw [htone]
    ring
  have hG : Integrable (fun x => (A x ^ 2 / q + q * kick B l t s x ^ 2)/2) (law B V) :=
    ((hA2.div_const q).add (hki.const_mul q)).div_const 2
  have e₁ : |∫ x, (Real.cos (u x + A x) - Real.cos (u x) + A x * Real.sin (u x)) ∂law B V| ≤
      3 * ∫ x, A x ^ 2 ∂law B V := by
    rw [← integral_const_mul,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hA2.const_mul 3) (ae_of_all _ fun x => cos_error _ _)
  have e₂ : |∫ x, (A x * Real.sin (u x) - A x * Real.sin (tone B V l c t x)) ∂law B V| ≤
      ∫ x, (A x ^ 2 / q + q * kick B l t s x ^ 2)/2 ∂law B V := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hG (ae_of_all _ fun x => ?_)
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    have h₁ : |Real.sin (u x) - Real.sin (tone B V l c t x)| ≤ |kick B l t s x| := by
      refine (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)
      simp [u]
    refine (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans ?_
    have h₂ := sq_nonneg (|A x| - q * |kick B l t s x|)
    have h₃ : |A x|^2 = A x ^ 2 := sq_abs _
    have h₄ : |kick B l t s x|^2 = kick B l t s x ^ 2 := sq_abs _
    rw [← h₃,← h₄]
    rw [div_add' _ _ _ hq.ne',div_div,le_div_iff₀ (by positivity)]
    nlinarith
  have e₃ : (∫ x, (A x ^ 2 / q + q * kick B l t s x ^ 2)/2 ∂law B V) ≤
      (K * (s-t)^2 / q + q * (N * ((s-t) * power M l 0)))/2 := by
    rw [integral_div,integral_add (hA2.div_const q) (hki.const_mul q),integral_div,integral_const_mul]
    refine div_le_div_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hAb hq.le)
      (mul_le_mul_of_nonneg_left (hkb.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (power_le l ht) hd.le) hN)) hq.le)) zero_le_two
  rw [hmain]
  refine (abs_sub _ _).trans ((add_le_add e₁ (e₂.trans e₃)).trans ?_)
  have h₅ : K * (s-t)^2 / q = K * ((s-t) * q) := by
    rw [div_eq_iff hq.ne',← hqq]; ring
  have h₆ : K * (s-t)^2 ≤ K * Real.sqrt |T| * ((s-t) * q) := by
    have : K * (s-t)^2 = K * q * ((s-t)*q) := by rw [← hqq]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqT hK) (by positivity)
  rw [h₅]
  change _ ≤ (3 * (K * Real.sqrt |T|) + (K + N * power M l 0)/2) * ((s-t)*q)
  nlinarith

end Ordered.Profile.Built.FlowPath
end
