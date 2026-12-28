-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefAlgebra
public import Ordered.Proofs.ScaleEvolutionPropagation
public import Mathlib.Algebra.Order.Star.Real

/-! Averages of the test algebra along a process with an Itô formula. They are differentiable in time, converge at infinity and have integrable derivatives. Only one fixed graph is considered. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
  {Ω : Type} [MeasurableSpace Ω]

theorem growth {f : E → ℝ} (hf : Test f) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ ∀ x, |f x| ≤ c * (1+‖x‖)^n := by
  have one (x : E) : 1 ≤ 1+‖x‖ := by linarith [norm_nonneg x]
  induction hf with
  | const c => exact ⟨|c|,0,abs_nonneg _,fun x => by simp⟩
  | linear l =>
    refine ⟨‖l‖,1,norm_nonneg _,fun x => (l.le_opNorm x).trans ?_⟩
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  | add _ _ ih ik =>
    obtain ⟨c,n,hc,h⟩ := ih
    obtain ⟨d,m,hd,k⟩ := ik
    refine ⟨c+d,n+m,add_nonneg hc hd,fun x => (abs_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one x) (by omega)) hc))
      ((k x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one x) (by omega)) hd))
  | mul _ _ ih ik =>
    obtain ⟨c,n,hc,h⟩ := ih
    obtain ⟨d,m,hd,k⟩ := ik
    refine ⟨c*d,n+m,mul_nonneg hc hd,fun x => ?_⟩
    rw [abs_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul (h x) (k x) (abs_nonneg _) ((abs_nonneg _).trans (h x))

theorem split_params {f : Params E I → ℝ} (hf : Test f) :
    Split (fun (z : E) (σ : I → ℝ) => f (z,σ)) := by
  induction hf with
  | const c => simpa using Split.pure (E := E) (Z := I → ℝ) (Test.const c) (Test.const 1)
  | linear l =>
    have he (z : E) (σ : I → ℝ) : l (z,σ) =
        l.comp (ContinuousLinearMap.inl ℝ E (I → ℝ)) z * 1 +
          1 * l.comp (ContinuousLinearMap.inr ℝ E (I → ℝ)) σ := by
      simp [← map_add]
    simp only [he]
    exact (Split.pure (Test.linear _) (Test.const 1)).add (Split.pure (Test.const 1) (Test.linear _))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

theorem left_test {p : E → ℝ} (hp : Test p) : Test (fun a : Params E I => p a.1) :=
  test_comp hp (ContinuousLinearMap.fst ℝ E (I → ℝ))

theorem right_test {q : (I → ℝ) → ℝ} (hq : Test q) : Test (fun a : Params E I => q a.2) :=
  test_comp hq (ContinuousLinearMap.snd ℝ E (I → ℝ))

theorem join {F : E → (I → ℝ) → ℝ} (hF : Split F) : Test (fun a : Params E I => F a.1 a.2) := by
  induction hF with
  | pure h k => exact (left_test h).mul (right_test k)
  | add _ _ ih ik => exact ih.add ik

theorem D_left {p : E → ℝ} (hp : Test p) (v : Params E I) :
    D v (fun a : Params E I => p a.1) = fun a => D v.1 p a.1 :=
  funext fun a => D_comp hp (ContinuousLinearMap.fst ℝ E (I → ℝ)) v a

theorem D_right {q : (I → ℝ) → ℝ} (hq : Test q) (v : Params E I) :
    D v (fun a : Params E I => q a.2) = fun a => D v.2 q a.2 :=
  funext fun a => D_comp hq (ContinuousLinearMap.snd ℝ E (I → ℝ)) v a

omit [Fintype I] in
theorem D_zero (f : E → ℝ) (x : E) : D (0:E) f x = 0 := map_zero _

variable (M : Modes E I)

theorem term_pure {p : E → ℝ} {q : (I → ℝ) → ℝ} (hp : Test p) (hq : Test q) (a : Params E I)
    (i : I) : driveTerm M (fun a => p a.1 * q a.2) a i =
      (-1/2:ℝ) * (a.2 i^3 * D (e i) q a.2) * p a.1 +
        q a.2 * ((1/2:ℝ) * (a.2 i^4 * D (M.b i) (D (M.b i) p) a.1)) := by
  have h₁ : D (M.v i) (fun a : Params E I => p a.1 * q a.2) =
      fun a => q a.2 * D (M.b i) p a.1 := by
    rw [(left_test hp).D_mul (right_test hq),D_left hp,D_right hq]
    funext a
    change p a.1 * D (0 : I → ℝ) q a.2 + q a.2 * D (M.b i) p a.1 = _
    rw [D_zero]
    ring
  unfold driveTerm
  rw [h₁,(right_test hq).D_mul (left_test (hp.dir _)),(left_test hp).D_mul (right_test hq),
    D_left (hp.dir _),D_right hq,D_left hp,D_right hq]
  change (-1/2:ℝ) * (a.2 i^3 * (p a.1 * D (e i) q a.2 + q a.2 * D (0:E) p a.1)) +
    (1/2:ℝ) * (a.2 i^4 * (q a.2 * D (M.b i) (D (M.b i) p) a.1 +
      D (M.b i) p a.1 * D (0 : I → ℝ) q a.2)) = _
  rw [D_zero,D_zero]
  ring

theorem grad_pure {p : E → ℝ} {q : (I → ℝ) → ℝ} (hp : Test p) (hq : Test q) (a : Params E I)
    (i : I) : D (M.v i) (fun a => p a.1 * q a.2) a = q a.2 * D (M.b i) p a.1 := by
  rw [(left_test hp).D_mul (right_test hq),D_left hp,D_right hq]
  change p a.1 * D (0 : I → ℝ) q a.2 + q a.2 * D (M.b i) p a.1 = _
  rw [D_zero]
  ring

theorem r_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ∀ i, M.r (t-1) i ≤ C * t⁻¹ := by
  have hp (i : I) : 0 < 1 + (M.mass i)⁻¹ := by have := inv_pos.mpr (M.pos i); linarith
  refine ⟨∑ i, (1 + (M.mass i)⁻¹),Finset.sum_nonneg fun i _ => (hp i).le,fun t ht i => ?_⟩
  have ht' : 0 < t := by linarith
  have hm := M.pos i
  have hs : 0 < M.mass i + (t-1) := by linarith
  have h₁ : M.r (t-1) i ≤ (1 + (M.mass i)⁻¹) * t⁻¹ := by
    unfold Modes.r
    rw [← div_eq_mul_inv,le_div_iff₀ ht',inv_mul_le_iff₀ hs]
    have h₂ : (M.mass i + (t-1)) * (1 + (M.mass i)⁻¹) =
        t + M.mass i + (t-1) * (M.mass i)⁻¹ := by
      field_simp
      ring
    rw [h₂]
    have := mul_nonneg (sub_nonneg.mpr ht) (inv_pos.mpr hm).le
    linarith
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr ht').le)
  exact Finset.single_le_sum (f := fun i => 1 + (M.mass i)⁻¹) (fun i _ => (hp i).le)
    (Finset.mem_univ i)

theorem amp_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 1, ∀ i, 0 ≤ M.amp (t-1) i ∧ M.amp (t-1) i ≤ B ∧
    M.amp (t-1) i^3 ≤ B * t^(-3/2:ℝ) ∧ M.amp (t-1) i^4 ≤ B * t^(-3/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := r_bound M
  have hq := Real.sqrt_nonneg C
  refine ⟨C*Real.sqrt C + C^2 + Real.sqrt C,by positivity,fun t ht i => ?_⟩
  have ht' : 0 < t := by linarith
  have hr := h t ht i
  have hp := (M.r_pos (sub_nonneg.mpr ht) i).le
  have hs : M.amp (t-1) i^2 = M.r (t-1) i := Real.sq_sqrt hp
  have ha : 0 ≤ M.amp (t-1) i := Real.sqrt_nonneg _
  have h₁ : M.amp (t-1) i ≤ Real.sqrt C * t^(-1/2:ℝ) := by
    refine (Real.sqrt_le_sqrt hr).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hC,Real.sqrt_eq_rpow t⁻¹,Real.inv_rpow ht'.le,← Real.rpow_neg ht'.le]
    norm_num
  have hone (x : ℝ) (hx : x ≤ 0) : t^x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht hx
  have e₁ : t⁻¹ * t^(-1/2:ℝ) = t^(-3/2:ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add ht']
    norm_num
  have e₂ : t⁻¹ * t⁻¹ ≤ t^(-3/2:ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add ht']
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hpos : 0 ≤ t^(-3/2:ℝ) := Real.rpow_nonneg ht'.le _
  refine ⟨ha,?_,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left (hone (-1/2) (by norm_num)) hq
    nlinarith [mul_nonneg hC hq,sq_nonneg C]
  · have h₂ := mul_le_mul hr h₁ ha (by positivity)
    rw [← hs] at h₂
    calc M.amp (t-1) i^3 = M.amp (t-1) i^2 * M.amp (t-1) i := by ring
      _ ≤ _ := h₂
      _ = (C * Real.sqrt C) * (t⁻¹ * t^(-1/2:ℝ)) := by ring
      _ ≤ _ := by
        rw [e₁]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C]) hpos
  · have h₂ := mul_le_mul hr hr hp (by positivity)
    rw [← hs] at h₂
    calc M.amp (t-1) i^4 = M.amp (t-1) i^2 * M.amp (t-1) i^2 := by ring
      _ ≤ _ := h₂
      _ = C^2 * (t⁻¹ * t⁻¹) := by ring
      _ ≤ C^2 * t^(-3/2:ℝ) := mul_le_mul_of_nonneg_left e₂ (sq_nonneg C)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC hq]) hpos

theorem amp_test_deriv {q : (I → ℝ) → ℝ} (hq : Test q) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun s => q (M.amp (s-1)))
      (∑ i, (-1/2:ℝ) * (M.amp (t-1) i^3 * D (e i) q (M.amp (t-1)))) t := by
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have h₁ : HasDerivAt (fun s => M.amp (s-1)) (M.speed (t-1)) t :=
    (M.amp_deriv hs).comp_sub_const t 1
  have h₂ := (hq.diff (M.amp (t-1))).hasFDerivAt.comp_hasDerivAt t h₁
  refine h₂.congr_deriv ?_
  have he : M.speed (t-1) = ∑ i, M.speed (t-1) i • e i := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  have hp := M.r_pos hs i
  have ha : 0 < M.amp (t-1) i := Real.sqrt_pos.mpr hp
  have hr : M.r (t-1) i = M.amp (t-1) i^2 := (Real.sq_sqrt hp.le).symm
  have hv : M.speed (t-1) i = (-1/2:ℝ) * M.amp (t-1) i^3 := by
    unfold Modes.speed
    rw [hr]
    field_simp
  rw [hv]
  change _ * D (e i) q (M.amp (t-1)) = _
  ring

/-- A function with one-sided derivative at 1, continued linearly. -/
theorem extend_deriv {g d : ℝ → ℝ} (h : ∀ t ≥ 1, HasDerivWithinAt g (d t) (Ici 1) t)
    {t : ℝ} (ht : 1 ≤ t) : HasDerivAt (fun s => g (max s 1) + min (s-1) 0 * d 1) (d t) t := by
  rcases ht.eq_or_lt with h₁ | h₁
  · subst h₁
    have a : HasDerivWithinAt (fun s => g (max s 1) + min (s-1) 0 * d 1) (d 1) (Ici 1) 1 := by
      refine (h 1 le_rfl).congr (fun s hs => ?_) (by simp)
      rw [max_eq_left hs,min_eq_right (sub_nonneg.mpr hs)]
      ring
    have b : HasDerivWithinAt (fun s => g (max s 1) + min (s-1) 0 * d 1) (d 1) (Iic 1) 1 := by
      have hl : HasDerivAt (fun s : ℝ => g 1 + (s-1) * d 1) (d 1) 1 := by
        simpa using ((((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const (d 1)).const_add (g 1))
      refine hl.hasDerivWithinAt.congr (fun s hs => ?_) (by simp)
      rw [max_eq_right hs,min_eq_left (sub_nonpos.mpr hs)]
    have hu := a.union b
    rwa [union_comm,Iic_union_Ici,hasDerivWithinAt_univ] at hu
  · refine ((h t ht).hasDerivAt (Ici_mem_nhds h₁)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h₁] with s hs
    rw [max_eq_left hs.le,min_eq_right (sub_nonneg.mpr hs.le)]
    ring

end Ordered.Profile.Built.Coef
end
