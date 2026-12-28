-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Orthants

@[expose] public section
noncomputable section
namespace Ordered.Extreme

open Filter MeasureTheory QuarticField
open scoped ContDiff NNReal Topology

/-! Section 3, identification of the extremes. For a test `g` with Lipschitz
constant `K`, the function `x ↦ K * (∑ i, x i) - g x` is increasing. We extend
the smooth test criterion by approximating a real value `z` by
`t⁻¹ * arctan (t * z)` as `t` decreases to zero. Comparing the integrals of
the increasing function then cancels the linear term by equality of means. -/

private theorem arctan_lipschitz : LipschitzWith 1 Real.arctan := by
  apply lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖deriv Real.arctan x‖ ≤ (1 : ℝ)
  rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg x))

private theorem tendsto_clip (z : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * Real.arctan (t * z)) (𝓝[>] 0) (𝓝 z) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const z).arctan
  simpa [smul_eq_mul] using hd.tendsto_slope_zero_right

private theorem norm_clip {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ‖t⁻¹ * Real.arctan (t * z)‖ ≤ ‖z‖ := by
  have h : ‖Real.arctan (t * z)‖ ≤ ‖t * z‖ := by
    simpa using lipschitzWith_iff_norm_sub_le.mp arctan_lipschitz (t * z) 0
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  rw [norm_mul, ← mul_assoc, ← norm_mul, inv_mul_cancel₀ ht.ne', norm_one, one_mul]

private theorem tendsto_integral_clip {P : State} {H : QuarticField.Field → ℝ}
    (hH : Integrable H P.toMeasure) :
    Tendsto (fun t : ℝ => ∫ X, t⁻¹ * Real.arctan (t * H X) ∂P.toMeasure)
      (𝓝[>] 0) (𝓝 (∫ X, H X ∂P.toMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun X => ‖H X‖)
    ?_ ?_ hH.norm (ae_of_all _ fun X => tendsto_clip (H X))
  · exact Eventually.of_forall fun t =>
      (Real.continuous_arctan.comp_aestronglyMeasurable
        (hH.aestronglyMeasurable.const_mul t)).const_mul t⁻¹
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun X => norm_clip ht (H X)

variable {P Q : State} {m : ℝ} {n : ℕ} {K : ℝ≥0}

/-- Stochastic order extends to integrable increasing smooth Lipschitz
functions of nonnegative smears, even when the functions are unbounded. -/
theorem integral_le_of_below (hPQ : Below P Q) {f : Fin n → Test}
    (hf : ∀ i x, 0 ≤ f i x) {g : (Fin n → ℝ) → ℝ} (hg : Monotone g)
    (hs : ContDiff ℝ ∞ g) (hK : LipschitzWith K g)
    (hP : Integrable (fun X => g (fun i => X (f i))) P.toMeasure)
    (hQ : Integrable (fun X => g (fun i => X (f i))) Q.toMeasure) :
    (∫ X, g (fun i => X (f i)) ∂P.toMeasure) ≤
      ∫ X, g (fun i => X (f i)) ∂Q.toMeasure := by
  refine le_of_tendsto_of_tendsto (tendsto_integral_clip hP) (tendsto_integral_clip hQ) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [integral_const_mul, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht'.le)
  refine hPQ n f hf (fun x => Real.arctan (t * g x))
    (fun _ _ h => Real.arctan_mono (mul_le_mul_of_nonneg_left (hg h) ht'.le))
    ((contDiff_const.mul hs).arctan) ?_
  have hscale : LipschitzWith ‖t‖₊ (fun z : ℝ => t * z) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [← mul_sub, norm_mul]
    exact le_rfl
  have hclip := arctan_lipschitz.comp (hscale.comp hK)
  rw [one_mul] at hclip
  refine ⟨max (Real.pi / 2) (‖t‖ * K), fun x => ⟨?_, ?_⟩⟩
  · exact le_max_of_le_left (abs_lt.mpr (Real.arctan_mem_Ioo _)).le
  · exact le_max_of_le_right (norm_fderiv_le_of_lipschitz ℝ hclip)

private def linearPart (n : ℕ) (K : ℝ≥0) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (K : ℝ) • ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)

private theorem linearPart_apply (x : Fin n → ℝ) :
    linearPart n K x = (K : ℝ) * ∑ i, x i := by
  simp [linearPart, smul_eq_mul]

/-- For comparable vectors, the sum of the coordinate increments bounds
the sup norm of the increment, including in dimension zero. -/
private theorem monotone_linearPart_sub {g : (Fin n → ℝ) → ℝ} (hK : LipschitzWith K g) :
    Monotone (fun x => linearPart n K x - g x) := by
  intro x y hxy
  have hd (i : Fin n) : 0 ≤ y i - x i := sub_nonneg.mpr (hxy i)
  have hnorm : ‖y - x‖ ≤ ∑ i, (y i - x i) := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hd i)).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_of_nonneg (hd i)]
    exact Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  have hg : g y - g x ≤ linearPart n K y - linearPart n K x := by
    rw [linearPart_apply, linearPart_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (lipschitzWith_iff_norm_sub_le.mp hK y x).trans
      (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
  linarith only [hg]

private theorem mean_linearPart (hm : HasMean P m) (f : Fin n → Test) (K : ℝ≥0) :
    Integrable (fun X => linearPart n K (fun i => X (f i))) P.toMeasure ∧
    (∫ X, linearPart n K (fun i => X (f i)) ∂P.toMeasure) =
      (K : ℝ) * ∑ i, m * ∫ x, f i x := by
  simp only [linearPart_apply]
  have hi : ∀ i ∈ Finset.univ, Integrable (fun X => X (f i)) P.toMeasure :=
    fun i _ => (hm (f i)).1
  refine ⟨(integrable_finsetSum Finset.univ hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ hi]
  exact congrArg ((K : ℝ) * ·) (Finset.sum_congr rfl fun i _ => (hm (f i)).2)

/-- Equal means force equality in every increasing cylinder comparison. -/
theorem expectation_eq_of_below_of_hasMean (hPQ : Below P Q)
    (hPmean : HasMean P m) (hQmean : HasMean Q m)
    {F : QuarticField.Field → ℝ} (hF : IncreasingCylinder F) :
    expectation P F = expectation Q F := by
  refine le_antisymm (Below.iff_expectation.mp hPQ F hF) ?_
  have hFP := hF.integrable P
  have hFQ := hF.integrable Q
  obtain ⟨n, f, g, hf, _, hs, ⟨C, hC⟩, rfl⟩ := hF
  let K := C.toNNReal
  have hK : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by simp))
      fun x => NNReal.coe_le_coe.mp ((hC x).2.trans (Real.le_coe_toNNReal _))
  obtain ⟨hLP, hPm⟩ := mean_linearPart hPmean f K
  obtain ⟨hLQ, hQm⟩ := mean_linearPart hQmean f K
  have h := integral_le_of_below hPQ hf (monotone_linearPart_sub hK)
    ((linearPart n K).contDiff.sub hs) ((linearPart n K).lipschitzWith.sub hK)
    (hLP.sub hFP) (hLQ.sub hFQ)
  rw [integral_sub hLP hFP, integral_sub hLQ hFQ, hPm, hQm, sub_le_sub_iff_left] at h
  exact h

/-- Two stochastically ordered field laws with the same mean coincide. -/
theorem eq_of_below_of_hasMean (hP : FieldLaw P) (hQ : FieldLaw Q) (hPQ : Below P Q)
    (hPmean : HasMean P m) (hQmean : HasMean Q m) : P = Q :=
  Orthants.determines P Q hP hQ fun _ hF =>
    expectation_eq_of_below_of_hasMean hPQ hPmean hQmean hF

end Ordered.Extreme
end
