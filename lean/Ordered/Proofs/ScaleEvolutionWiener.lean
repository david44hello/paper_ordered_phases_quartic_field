-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionBrownian

/-! The observation input on a product of copies of a single Wiener law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Wiener

variable {P : Measure Sample} [IsProbabilityMeasure P] (h : IsBrownianReal eval P)

lemma meas_noise (s : ℝ) : Measurable (noise s) := (meas_rev _).sub (meas_rev 1)

include h in
omit [IsProbabilityMeasure P] in
lemma noise_zero (s : ℝ) : (∫ x, noise s x ∂P) = 0 := by
  have hs := rev_law h
  unfold noise
  rw [integral_sub (hs.integrable_eval _) (hs.integrable_eval _),
    hs.integral_eval, hs.integral_eval, sub_zero]

include h in
lemma rev_pair (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ x, rev s x * rev t x ∂P) = s := by
  have hs := rev_law h
  have hv := hs.covariance_eval s t
  rw [covariance_eq_sub (hs.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    (hs.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
    hs.integral_eval, zero_mul,sub_zero,min_eq_left hst] at hv
  exact hv

include h in
lemma orthogonal (s : ℝ) : (∫ x, rev 1 x * noise s x ∂P) = 0 := by
  have hp := (rev_law h).isGaussianProcess
  have hi (u) : Integrable (fun x => rev 1 x * rev u x) P :=
    (hp.hasGaussianLaw_eval _).memLp_two.integrable_mul (hp.hasGaussianLaw_eval _).memLp_two
  simp only [noise,mul_sub]
  rw [integral_sub (hi _) (hi _),rev_pair h _ _ (le_add_of_nonneg_right (by positivity)),
    rev_pair h _ _ le_rfl,sub_self]

include h in
lemma noise_pair {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ x, noise s x * noise t x ∂P) = s := by
  have hn := noise_law h
  have hv := hn.covariance_eval s.toNNReal t.toNNReal
  rw [covariance_eq_sub (hn.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (hn.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
    hn.integral_eval, zero_mul, sub_zero,min_eq_left (Real.toNNReal_mono ht)] at hv
  simpa only [Pi.mul_apply,Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ (hs.trans ht)] using hv

variable (M : Modes E I)

def sample (x : I → Sample) (i : I) := M.amp 0 i * rev 1 (x i)
def W (t : ℝ) (x : I → Sample) (i : I) := noise t (x i)

def times {J : Type} (t : J → ℝ) (j : Option J) : ℝ≥0 :=
  j.elim 1 (fun i => 1 + (t i).toNNReal)

def pack (J : Type) [Fintype J] :
    (I → Option J → ℝ) →L[ℝ] ((I → ℝ) × (J → I → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (fun i => M.amp 0 i * z i none, fun j i => z i (some j) - z i none)
    map_add' := by intros; ext <;> simp <;> ring
    map_smul' := by intros; ext <;> simp <;> ring
  }

include h in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma normal {J : Type} [Fintype J] (t : J → ℝ) :
    HasGaussianLaw (fun x => (sample M x,fun j => W (t j) x)) (product I P) :=
  (joint h (times t)).map_fun (pack M J)

include h in
lemma W_limit :
    ∀ᵐ x ∂product I P, ∀ i, Tendsto (fun t => W t x i / t) atTop (𝓝 0) := by
  apply ae_all_iff.mpr
  intro i
  have hz : ∀ᵐ x ∂product I P, (x i) 0 = 0 := by
    have hv := h.eval_zero_ae_eq_zero
    exact (Measure.quasiMeasurePreserving_eval (fun _ : I => P) i).ae hv
  exact hz.mono fun _ hx => noise_limit hx

omit [IsProbabilityMeasure P] in
lemma moment_eval {Z : (I → Sample) → I → ℝ} (hz : Integrable Z (product I P))
    (he : ∀ i, (∫ x, Z x i ∂product I P) = 0) : (∫ x, Z x ∂product I P) = 0 := by
  funext i
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  change L (∫ x, Z x ∂product I P) = 0
  rw [← L.integral_comp_comm hz]
  exact he i

/-- Input with no graph-process distribution hypotheses. P need only
be a scalar Wiener law on continuous nonnegative-time paths. -/
def input (h : IsBrownianReal eval P) (M : Modes E I) : Input M (product I P) where
  Y := sample M
  W := W
  my := Measurable.of_eval fun i => measurable_const.mul
    ((meas_rev 1).comp (measurable_pi_apply i))
  mw t := Measurable.of_eval fun i => (meas_noise t).comp (measurable_pi_apply i)
  cw x := (continuous_pi fun i => noise_cont (x i)).continuousOn
  slln := W_limit h
  normal _ _ t _ := normal h M t
  meanY := by
    apply moment_eval (normal h M (fun _ : Unit => 0)).fst.integrable
    intro i
    simp only [sample,integral_const_mul]
    rw [lift_integral (meas_rev 1), (rev_law h).integral_eval, mul_zero]
  meanW t _ := by
    have hj := (normal h M (fun _ : Unit => t)).snd
    have hw : HasGaussianLaw (W (I := I) t) (product I P) :=
      hj.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => I → ℝ) ())
    apply moment_eval hw.integrable
    exact fun i => (lift_integral (meas_noise t) i).trans (noise_zero h t)
  yy i j := by
    have he (x : I → Sample) :
        sample M x i * sample M x j =
        (M.amp 0 i * M.amp 0 j) * (rev 1 (x i) * rev 1 (x j)) := by unfold sample; ring
    simp_rw [he]
    rw [integral_const_mul, lift_pair (meas_rev 1) (meas_rev 1) ((rev_law h).integral_eval _) i j,
      rev_pair h _ _ le_rfl]
    by_cases hij : i = j
    · subst j
      simp [e,← pow_two,Modes.amp,Real.sq_sqrt (M.r_pos le_rfl _).le]
    · simp [e,Ne.symm hij]
  yw t _ i j := by
    simp only [sample, W, mul_assoc]
    rw [integral_const_mul, lift_pair (meas_rev 1) (meas_noise t)
      ((rev_law h).integral_eval _) i j, orthogonal h, zero_mul,mul_zero]
  ww s hs t ht i j := by
    unfold W
    rw [lift_pair (meas_noise s) (meas_noise t) (noise_zero h s),noise_pair h hs ht]

end Wiener
end Ordered.ScaleEvolution
end
