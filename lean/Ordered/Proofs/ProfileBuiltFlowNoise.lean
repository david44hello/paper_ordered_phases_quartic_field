-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowDrift

/-! The corrected path has the free law at each time. Over a short interval δ
its increment is a Gaussian increment independent of the past plus an error of
size δ which is centered. So every trigonometric average solves a linear
differential equation. No stochastic integral and no change of measure is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

section Elementary

lemma gauss_cos (v : ℝ≥0) (z : ℝ) :
    (∫ x, Real.cos (z+x) ∂gaussianReal 0 v) = Real.cos z * Real.exp (-(v:ℝ)/2) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) 1
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp (z*Complex.I) *
      Complex.exp (((1:ℝ):ℂ)*x*Complex.I)) (gaussianReal 0 v) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,
      one_mul]
  have he (x : ℝ) : Real.cos (z+x) = Complex.reCLM (Complex.exp (z*Complex.I) *
      Complex.exp (((1:ℝ):ℂ)*x*Complex.I)) := by
    rw [← Complex.exp_add,← add_mul,Complex.ofReal_one,one_mul,← Complex.ofReal_add]
    exact (Complex.exp_ofReal_mul_I_re _).symm
  simp_rw [he]
  rw [Complex.reCLM.integral_comp_comm hi,integral_const_mul,h]
  have : Complex.exp (((1:ℝ):ℂ) * ((0:ℝ):ℂ) * Complex.I - (v:ℂ) * ((1:ℝ):ℂ)^2/2) =
      ((Real.exp (-(v:ℝ)/2) : ℝ) : ℂ) := by
    push_cast
    congr 1
    ring
  rw [this]
  change (Complex.exp (z*Complex.I) * ((Real.exp (-(v:ℝ)/2) : ℝ) : ℂ)).re = _
  rw [Complex.re_mul_ofReal,Complex.exp_ofReal_mul_I_re]

variable {I : Type} [Fintype I]

lemma white_cos (a : I → ℝ) (z : ℝ) :
    (∫ y, Real.cos (z + ∑ k, a k * y k) ∂white I) = Real.cos z * Real.exp (-(∑ k, a k ^ 2)/2) := by
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ k, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k
  have hL (y) : L y = ∑ k, a k * y k := by simp [L]
  have hg : IsGaussian (white I) := by rw [white_eq]; infer_instance
  have hG : HasGaussianLaw (fun y : I → ℝ => L y) (white I) := ⟨by fun_prop,inferInstance⟩
  have hx (k : I) : Test (fun y : I → ℝ => y k) :=
    test_of (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) fun _ => rfl
  have h1 (k : I) : (∫ y, y k ∂white I) = 0 := by
    have h := (white_standard I).parts k (fun _ => 1) (Test.const 1)
    simpa [Test.D_const] using h
  have h2 (j k : I) : (∫ y, y j * y k ∂white I) = e j k := by
    rw [(white_standard I).parts j _ (hx k)]
    have he (y) : D (e j) (fun y : I → ℝ => y k) y = e j k := by
      unfold D
      exact congrArg (fun L : (I → ℝ) →L[ℝ] ℝ => L (e j))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).hasFDerivAt (x := y)).fderiv
    simp [he]
  have hm : (∫ y, L y ∂white I) = 0 := by
    simp_rw [hL]
    rw [integral_finsetSum _ fun k _ => ((white_standard I).moment _ (hx k)).const_mul _]
    simp [integral_const_mul,h1]
  have hv : Var[fun y => L y; white I] = ∑ k, a k ^ 2 := by
    rw [variance_eq_integral hG.aemeasurable,hm]
    have hs (y) : (L y - 0)^2 = ∑ j, ∑ k, a j * a k * (y j * y k) := by
      rw [sub_zero,hL,sq,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hi (j k) : Integrable (fun y : I → ℝ => a j * a k * (y j * y k)) (white I) :=
      ((white_standard I).moment _ ((hx j).mul (hx k))).const_mul _
    simp_rw [hs]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi j k]
    simp only [integral_const_mul,h2,e,Pi.single_apply]
    simp [sq]
  have hmap := hG.map_eq_gaussianReal
  rw [hm,hv] at hmap
  have h := gauss_cos (∑ k, a k ^ 2).toNNReal z
  rw [← hmap,integral_map hG.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  simpa only [hL] using h

lemma cos_error (u a : ℝ) : |Real.cos (u+a) - Real.cos u + a * Real.sin u| ≤ 3*a^2 := by
  have h₁ := Real.one_sub_sq_div_two_le_cos (x := a)
  have h₂ := Real.cos_le_one a
  have hs : |Real.sin a| ≤ |a| := by simpa using Real.abs_sin_sub_sin_le a 0
  have h₃ : |Real.sin a - a| ≤ 2*a^2 := by
    have ha := sq_abs a
    rcases le_or_gt |a| 1 with h | h
    · refine (Real.abs_sin_sub_le_abs_sin_pow_three h).trans
        ((pow_le_pow_left₀ (abs_nonneg _) hs 3).trans ?_)
      nlinarith [abs_nonneg a,sq_nonneg |a|]
    · refine (abs_sub _ _).trans ?_
      nlinarith [abs_nonneg a]
  have h₄ : |Real.cos a - 1| ≤ a^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
  have he : Real.cos (u+a) - Real.cos u + a * Real.sin u =
      Real.cos u * (Real.cos a - 1) - Real.sin u * (Real.sin a - a) := by
    rw [Real.cos_add]; ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have e₁ := mul_le_mul (Real.abs_cos_le_one u) h₄ (abs_nonneg _) zero_le_one
  have e₂ := mul_le_mul (Real.abs_sin_le_one u) h₃ (abs_nonneg _) zero_le_one
  linarith

/-- Cauchy–Schwarz on a time interval. -/
lemma interval_square {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Ioc a b, f s)^2 ≤ (b-a) * ∫ s in Ioc a b, f s ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let J := ∫ s in Ioc a b, f s
  have hd : 0 < b-a := sub_pos.mpr hab
  have i₁ : IntegrableOn f (Ioc a b) := hf.integrableOn_Ioc
  have i₂ : IntegrableOn (fun s => f s ^ 2) (Ioc a b) := (hf.pow 2).integrableOn_Ioc
  have h : 0 ≤ ∫ s in Ioc a b, (f s - J/(b-a))^2 := integral_nonneg fun _ => sq_nonneg _
  have he (s : ℝ) : (f s - J/(b-a))^2 = f s ^ 2 - (2*(J/(b-a)) * f s - (J/(b-a))^2) := by ring
  simp_rw [he] at h
  have i₃ : IntegrableOn (fun s => 2*(J/(b-a)) * f s) (Ioc a b) := i₁.const_mul _
  have i₄ : IntegrableOn (fun _ : ℝ => (J/(b-a))^2) (Ioc a b) := integrableOn_const (by simp)
  have i₅ : IntegrableOn (fun s => 2*(J/(b-a)) * f s - (J/(b-a))^2) (Ioc a b) := i₃.sub i₄
  rw [integral_sub i₂ i₅,integral_sub i₃ i₄,integral_const_mul,setIntegral_const] at h
  change 0 ≤ _ - (2*(J/(b-a)) * J - _) at h
  simp only [Real.volume_real_Ioc_of_le hab.le,smul_eq_mul] at h
  have hx : (b-a) * (J/(b-a)) = J := mul_div_cancel₀ _ hd.ne'
  have := mul_nonneg hd.le h
  change J^2 ≤ _
  have h' : (b-a) * ((∫ s in Ioc a b, f s ^ 2) - (2*(J/(b-a)) * J - (b-a) * (J/(b-a))^2)) =
      (b-a) * (∫ s in Ioc a b, f s ^ 2) - (2 * ((b-a) * (J/(b-a))) * J - ((b-a) * (J/(b-a)))^2) := by
    ring
  rw [h',hx] at this
  linarith

end Elementary

end Ordered.Profile.Built.FlowPath
end
