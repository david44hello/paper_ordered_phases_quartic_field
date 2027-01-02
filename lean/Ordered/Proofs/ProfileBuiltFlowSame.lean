-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowWave

/-! Solve the linear equation and compare with the case of zero interaction.
The corrected path at time t has the law of the free observation at time t. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

/-- A function with this one-step relation solves the linear equation. -/
theorem linear_solution {U q Q : ℝ → ℝ} {C T b : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hU : ∀ t, |U t| ≤ 1) (hq : ∀ t ∈ Icc 0 T, 0 ≤ q t ∧ q t ≤ b)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (q t / 2) t)
    (h : ∀ t s, 0 ≤ t → t < s → s ≤ T →
      |U s - U t * Real.exp (-((s-t) * q t)/2)| ≤ C * ((s-t) * Real.sqrt (s-t))) :
    U T * Real.exp (Q T) = U 0 * Real.exp (Q 0) := by
  have hb : 0 ≤ b := (hq 0 ⟨le_rfl,hT⟩).1.trans (hq 0 ⟨le_rfl,hT⟩).2
  let L := C * Real.sqrt T + b
  have hstep (t s : ℝ) (ht : 0 ≤ t) (hs : t < s) (hsT : s ≤ T) : |U s - U t| ≤ L * (s-t) := by
    have hd : 0 < s-t := sub_pos.mpr hs
    obtain ⟨q₀,q₁⟩ := hq t ⟨ht,hs.le.trans hsT⟩
    have h₁ := h t s ht hs hsT
    have h₂ : |U t * Real.exp (-((s-t) * q t)/2) - U t| ≤ (s-t) * b := by
      have he : U t * Real.exp (-((s-t) * q t)/2) - U t =
        U t * (Real.exp (-((s-t) * q t)/2) - 1) := by ring
      rw [he,abs_mul]
      have hx : 0 ≤ (s-t) * q t := by positivity
      have e₁ := Real.add_one_le_exp (-((s-t) * q t)/2)
      have e₂ : Real.exp (-((s-t) * q t)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have e₃ : |Real.exp (-((s-t) * q t)/2) - 1| ≤ (s-t) * b := by
        have := mul_le_mul_of_nonneg_left q₁ hd.le
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul (hU t) e₃ (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have h₃ : Real.sqrt (s-t) ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
    have h₄ : C * ((s-t) * Real.sqrt (s-t)) ≤ C * Real.sqrt T * (s-t) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hd.le) hC
      linarith
    have h₅ := abs_add_le (U s - U t * Real.exp (-((s-t) * q t)/2))
      (U t * Real.exp (-((s-t) * q t)/2) - U t)
    rw [sub_add_sub_cancel] at h₅
    unfold L
    linarith
  have hL : 0 ≤ L := by positivity
  have hcU : ContinuousOn U (Icc 0 T) := by
    refine LipschitzOnWith.continuousOn (K := L.toNNReal)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hL]
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · rw [abs_sub_comm,abs_sub_comm x,abs_of_pos (sub_pos.mpr hxy)]
      exact hstep x y hx.1 hxy hy.2
    · simp
    · rw [abs_of_pos (sub_pos.mpr hxy)]
      exact hstep y x hy.1 hxy hx.2
  have hdU (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt U (-(q t/2) * U t) (Ici t) t := by
    let E := fun s => U s - U t * Real.exp (-((s-t) * q t)/2)
    have hE0 : E t = 0 := by simp [E]
    have hE : HasDerivWithinAt E 0 (Ici t) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hset : Ici t \ {t} = Ioi t := Ici_sdiff_left
      rw [hset]
      have hz : Tendsto (fun s => C * Real.sqrt (s-t)) (𝓝[>] t) (𝓝 0) := by
        have hc : Continuous (fun s => C * Real.sqrt (s-t)) := by fun_prop
        have := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
        simpa using this
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      have hd : 0 < s-t := sub_pos.mpr hs.1
      rw [slope_def_field,hE0,sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos hd,div_le_iff₀ hd]
      have := h t s ht.1 hs.1 hs.2.le
      change |E s| ≤ _ at this
      linarith
    have hX : HasDerivAt (fun s => U t * Real.exp (-((s-t) * q t)/2)) (-(q t/2) * U t) t := by
      have h₁ : HasDerivAt (fun s : ℝ => -((s-t) * q t)/2) (-(q t)/2) t := by
        simpa using ((((hasDerivAt_id' t).sub_const t).mul_const (q t)).fun_neg.div_const 2)
      have h₂ := h₁.exp.const_mul (U t)
      convert h₂ using 1
      simp
      ring
    have hsum := hE.add hX.hasDerivWithinAt
    rw [zero_add] at hsum
    refine hsum.congr (fun s _ => ?_) ?_ <;> simp [E]
  have hR := constant_of_has_deriv_right_zero (f := fun t => U t * Real.exp (Q t)) (a := 0) (b := T)
    (hcU.mul fun t ht => (hQ t ht).exp.continuousAt.continuousWithinAt) (fun t ht => ?_) T ⟨hT,le_rfl⟩
  · exact hR
  · have hq' := hQ t ⟨ht.1,ht.2.le⟩
    convert (hdU t ht).mul hq'.exp.hasDerivWithinAt using 1
    ring

variable {I : Type} [Fintype I] {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} {B : Input M μ} {V : (I → ℝ) → ℝ}

omit [IsProbabilityMeasure μ] in
lemma inn_zero (h0 : ∀ x, B.W 0 x = 0) (x : Ω) (k : I) : inn B V 0 x k = 0 := by
  simp [inn,Input.coord,Modes.observe,h0]

theorem wave_eq (hV : Well V) (h0 : ∀ x, B.W 0 x = 0) (l : I → ℝ) (c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    wave B V l c T = Real.cos c * Real.exp (-(∑ k, l k ^ 2 * (M.r 0 k - M.r T k))/2) := by
  have hp := probability (B := B) hV
  obtain ⟨C,hC,h⟩ := wave_step (B := B) hV l c T
  let Q := fun t => (∑ k, l k ^ 2 * (M.r 0 k - M.r t k))/2
  have hs := linear_solution (U := wave B V l c) (q := power M l) (Q := Q) (b := power M l 0) hT hC
    (fun t => by
      have h := norm_integral_le_of_norm_le_const (μ := law B V) (C := 1)
        (f := fun x => Real.cos (tone B V l c t x)) (ae_of_all _ fun x => Real.abs_cos_le_one _)
      simpa [wave] using h) (fun t ht => ⟨power_pos l t,power_le l ht.1⟩) (fun t ht => by
        unfold Q
        refine HasDerivAt.div_const ?_ 2
        unfold power
        refine HasDerivAt.fun_sum fun k _ => ?_
        convert ((M.r_deriv ht.1 k).const_sub (M.r 0 k)).const_mul (l k ^ 2) using 1
        ring) h
  have hw : wave B V l c 0 = Real.cos c := by
    unfold wave tone
    simp_rw [inn_zero h0]
    simp
  rw [hw] at hs
  have hQ0 : Q 0 = 0 := by simp [Q]
  rw [hQ0,Real.exp_zero,mul_one] at hs
  rw [neg_div,Real.exp_neg,← hs]
  change _ = _ * Real.exp (Q T) * (Real.exp (Q T))⁻¹
  rw [mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one]

omit [IsProbabilityMeasure μ] [Fintype I] in
lemma zero_well [Fintype I] : Well (fun _ : I → ℝ => 0) := ⟨Test.const 0,0,by simp⟩

lemma law_zero : law B (fun _ => 0) = μ := by
  have h : ratio B (fun _ => 0) ∘ B.Y = fun _ => 1 := by
    funext x
    simp [ratio,norm]
  unfold law tilt
  rw [h]
  simp

omit [IsProbabilityMeasure μ] in
lemma inn_free {t : ℝ} (ht : 0 ≤ t) : inn B (fun _ => 0) t = B.coord t := by
  funext x k
  have h (s) : vel B (fun _ => 0) k s x = 0 := by
    unfold vel slope meanV avgV
    rw [Test.D_const]
    simp
  unfold inn
  simp [h,max_eq_right ht]

omit [IsProbabilityMeasure μ] in
lemma inn_measurable (hV : Well V) {t : ℝ} (ht : 0 ≤ t) : Measurable (inn B V t) :=
  Measurable.of_eval fun k => ((inn_past hV ht k).mono (past_le B t)).measurable

/-- The corrected path has the free law at each time. -/
theorem inn_law (hV : Well V) (h0 : ∀ x, B.W 0 x = 0) {t : ℝ} (ht : 0 ≤ t) :
    (law B V).map (inn B V t) = μ.map (B.coord t) := by
  have hp := probability (B := B) hV
  have key {V' : (I → ℝ) → ℝ} (hV' : Well V') (L : StrongDual ℝ (I → ℝ)) :
      charFunDual ((law B V').map (inn B V' t)) L =
        ((Real.exp (-(∑ k, L (e k) ^ 2 * (M.r 0 k - M.r t k))/2) : ℝ) : ℂ) := by
    have hp' := probability (B := B) hV'
    have hm := inn_measurable (B := B) hV' ht
    have hL (y : I → ℝ) : L y = ∑ k, L (e k) * y k := by
      have : y = ∑ k, y k • e k := by
        funext i; simp [e,Finset.sum_apply,Pi.single_apply]
      conv_lhs => rw [this]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm]
    have hLm : Measurable (fun x => L (inn B V' t x)) := L.continuous.measurable.comp hm
    rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop)]
    have he (x : Ω) : Complex.exp ((L (inn B V' t x) : ℂ) * Complex.I) =
        ((Real.cos (L (inn B V' t x)) : ℝ) : ℂ) + ((Real.sin (L (inn B V' t x)) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
    simp_rw [he]
    have bdd {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable f (law B V') :=
      (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
    have i₁ := bdd (Real.measurable_cos.comp hLm) fun _ => Real.abs_cos_le_one _
    have i₂ := bdd (Real.measurable_sin.comp hLm) fun _ => Real.abs_sin_le_one _
    simp only [Function.comp_def] at i₁ i₂
    rw [integral_add i₁.ofReal (i₂.ofReal.mul_const _),integral_mul_const,
      integral_complex_ofReal,integral_complex_ofReal]
    have w₁ := wave_eq hV' h0 (fun k => L (e k)) 0 ht
    have w₂ := wave_eq hV' h0 (fun k => L (e k)) (-(Real.pi/2)) ht
    unfold wave tone at w₁ w₂
    have hsin (x : Ω) : Real.cos (-(Real.pi/2) + ∑ k, L (e k) * inn B V' t x k) =
        Real.sin (L (inn B V' t x)) := by
      rw [← hL,neg_add_eq_sub,Real.cos_sub_pi_div_two]
    simp_rw [hsin] at w₂
    simp_rw [zero_add,← hL] at w₁
    rw [w₁,w₂]
    simp
  have hm := inn_measurable (B := B) hV ht
  have : IsProbabilityMeasure ((law B V).map (inn B V t)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp
  have : IsProbabilityMeasure (μ.map (B.coord t)) :=
    (Measure.isProbabilityMeasure_map_iff (B.coord_meas t).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [key hV L]
  have h := key (V' := fun _ => 0) zero_well L
  rw [law_zero,inn_free ht] at h
  exact h.symm

end Ordered.Profile.Built.FlowPath
end
