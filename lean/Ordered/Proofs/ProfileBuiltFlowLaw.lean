-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowNoise

/-! The one-time law of the corrected path: it is the free law of the
observation at the same time. Trigonometric averages over a short step satisfy a
linear equation up to an error δ^{3/2}. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I] {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} (B : Input M μ) (V : (I → ℝ) → ℝ)

def tone (l : I → ℝ) (c t : ℝ) (x : Ω) := c + ∑ k, l k * inn B V t x k
def wave (l : I → ℝ) (c t : ℝ) := ∫ x, Real.cos (tone B V l c t x) ∂law B V
def power (M : Modes (I → ℝ) I) (l : I → ℝ) (t : ℝ) := ∑ k, (l k * M.r t k)^2

/-- The Gaussian part of the increment, with the resolvent frozen at the start. -/
def kick (l : I → ℝ) (t s : ℝ) (x : Ω) := ∑ k, l k * M.r t k * (B.W s x k - B.W t x k)

variable {B V} (hV : Well V)
include hV

omit [IsProbabilityMeasure μ] in
lemma tone_past (l : I → ℝ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) : Measurable[past B t] (tone B V l c t) := by
  unfold tone
  refine Measurable.const_add (Finset.measurable_fun_sum _ fun k _ => ?_) c
  exact (inn_past hV ht k).measurable.const_mul _

lemma free_bound : ∃ C, 0 ≤ C ∧ ∀ f : Ω → ℝ, Integrable f μ → (∀ x, 0 ≤ f x) →
    (∫ x, f x ∂law B V) ≤ C * ∫ x, f x ∂μ := by
  obtain ⟨C,hC,hb⟩ := ratio_bound (B := B) hV
  refine ⟨C,hC.le,fun f hf hp => ?_⟩
  rw [law_eq hV,← integral_const_mul]
  exact integral_mono ((law_int hV).mp (int_of_free hV hf)) (hf.const_mul C)
    fun x => mul_le_mul_of_nonneg_right (hb _) (hp x)

/-- The frozen Gaussian increment multiplies trigonometric averages by a constant. -/
lemma kick_average (l : I → ℝ) (c : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) :
    (∫ x, Real.cos (tone B V l c t x + kick B l t s x) ∂law B V) =
      wave B V l c t * Real.exp (-((s-t) * power M l t)/2) := by
  have hp := probability (B := B) hV
  obtain ⟨hl,hi⟩ := jump_indep (B := B) hV ht hs
  let a : I → ℝ := fun k => Real.sqrt (s-t) * (l k * M.r t k)
  have hq : 0 < Real.sqrt (s-t) := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have hk (x) : kick B l t s x = ∑ k, a k * jump B t s x k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a,jump,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp
  have hm : Measurable[full B t] (tone B V l c t) := (tone_past hV l c ht).mono (past_le_full B t) le_rfl
  obtain ⟨T,hT,hTe⟩ := hm.exists_eq_measurable_comp
  have hj := jump_meas B t s
  have hTm : Measurable (tone B V l c t) := hm.mono (full_le B t) le_rfl
  have hind : IndepFun (tone B V l c t) (jump B t s) (law B V) := by
    rw [hTe]
    exact hi.comp hT measurable_id
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hTm.aemeasurable hj.aemeasurable).mp hind
  rw [hl] at hprod
  let F := fun z : ℝ × (I → ℝ) => Real.cos (z.1 + ∑ k, a k * z.2 k)
  have hF : Continuous F := by unfold F; fun_prop
  have hprob : IsProbabilityMeasure ((law B V).map (tone B V l c t)) :=
    (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).mpr hp
  have hFi : Integrable F (((law B V).map (tone B V l c t)).prod (white I)) :=
    (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have h := integral_map (μ := law B V) (hTm.prodMk hj).aemeasurable hF.aestronglyMeasurable
  rw [hprod,integral_prod _ hFi] at h
  simp_rw [hk]
  refine h.symm.trans ?_
  simp only [F]
  simp_rw [white_cos a]
  rw [integral_mul_const,integral_map hTm.aemeasurable (by fun_prop)]
  have ha : (∑ k, a k ^ 2) = (s-t) * power M l t := by
    unfold power
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hs.le)]
  rw [ha]
  rfl

/-- What remains of an increment of the corrected path after the frozen Gaussian part. -/
def lag (B : Input M μ) (V : (I → ℝ) → ℝ) (k : I) (t s : ℝ) (x : Ω) :=
  inn B V s x k - inn B V t x k - M.r t k * (B.W s x k - B.W t x k)

omit [IsProbabilityMeasure μ] in
lemma lag_eq (k : I) {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) (x : Ω) :
    lag B V k t s x = -(s-t) * (M.r s k * M.r t k) * B.W s x k +
      (s-t) * (M.mass k * (M.r s k * M.r t k)) * B.Y x k + ∫ u in Ioc t s, vel B V k u x := by
  have hc := vel_cont (B := B) hV k x
  have hs' := ht.trans hs
  have hm := M.pos k
  have h₁ : M.mass k + s ≠ 0 := by positivity
  have h₂ : M.mass k + t ≠ 0 := by positivity
  unfold lag inn
  rw [max_eq_right hs',max_eq_right ht,← intervalIntegral.integral_of_le hs',
    ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t s)]
  unfold Input.coord Modes.observe Modes.r
  field_simp
  ring

lemma vel_sq_prod (k : I) (a b : ℝ) :
    Integrable (fun p : ℝ × Ω => vel B V k p.1 p.2 ^ 2)
      ((volume.restrict (Ioc a b)).prod (law B V)) := by
  have hp := probability (B := B) hV
  obtain ⟨m,hm⟩ := vel_moments (B := B) hV k 2
  simp only [sq_abs] at hm
  have hj := ((vel_joint (B := B) hV k).pow_const 2).stronglyMeasurable
  refine (integrable_prod_iff hj.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => (hm s).1,?_⟩
  refine (integrable_const m).mono' hj.norm.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (sq_nonneg (vel B V k _ _))]
  exact (hm s).2

omit [IsProbabilityMeasure μ] in
lemma lag_meas (k : I) {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) : Measurable (lag B V k t s) := by
  have h (u) (hu : 0 ≤ u) : Measurable (fun x => inn B V u x k) :=
    ((inn_past hV hu k).mono (past_le B u)).measurable
  exact ((h s (ht.trans hs)).sub (h t ht)).sub ((((measurable_pi_apply k).comp (B.mw s)).sub
    ((measurable_pi_apply k).comp (B.mw t))).const_mul _)

lemma lag_bound (k : I) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t s, 0 ≤ t → t ≤ s → s ≤ T →
    Integrable (fun x => lag B V k t s x ^ 2) (law B V) ∧
      (∫ x, lag B V k t s x ^ 2 ∂law B V) ≤ C * (s-t)^2 := by
  have hp := probability (B := B) hV
  obtain ⟨C₀,hC₀,hfree⟩ := free_bound (B := B) hV
  obtain ⟨m,hm⟩ := vel_moments (B := B) hV k 2
  simp only [sq_abs] at hm
  have hm0 : 0 ≤ m := (integral_nonneg fun _ => sq_nonneg _).trans (hm 0).2
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k
  have hW (u) (hu : 0 ≤ u) : MemLp (fun x => B.W u x k) 2 μ := ((B.joint hu).snd.map_fun L).memLp_two
  have hY : MemLp (fun x => B.Y x k) 2 μ := ((B.joint le_rfl).fst.map_fun L).memLp_two
  have hYi : Integrable (fun x => B.Y x k ^ 2) (law B V) := int_of_free hV hY.integrable_sq
  let Ky := ∫ x, B.Y x k ^ 2 ∂law B V
  have hKy : 0 ≤ Ky := integral_nonneg fun _ => sq_nonneg _
  let r := M.r 0 k
  have hr : 0 < r := M.r_pos le_rfl k
  let C := 3 * ((r*r)^2 * (C₀ * |T|)) + 3 * ((M.mass k * (r*r))^2 * Ky) + 3 * m
  refine ⟨C,by positivity,fun t s ht hs hsT => ?_⟩
  have hs' := ht.trans hs
  have hWi : Integrable (fun x => B.W s x k ^ 2) (law B V) := int_of_free hV (hW s hs').integrable_sq
  have hWb : (∫ x, B.W s x k ^ 2 ∂law B V) ≤ C₀ * |T| := by
    refine (hfree _ (hW s hs').integrable_sq fun _ => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left ?_ hC₀)
    have h := B.ww s hs' s le_rfl k k
    simp only [← sq,e,Pi.single_eq_same,mul_one] at h
    rw [h]
    exact hsT.trans (le_abs_self _)
  have hq := vel_sq_prod (B := B) hV k t s
  have hJi : Integrable (fun x => ∫ u in Ioc t s, vel B V k u x ^ 2) (law B V) :=
    hq.swap.integral_prod_left
  have hJb : (∫ x, (∫ u in Ioc t s, vel B V k u x ^ 2) ∂law B V) ≤ (s-t) * m := by
    rw [← integral_integral_swap hq]
    refine (integral_mono hq.integral_prod_left (integrable_const m) fun u => (hm u).2).trans ?_
    simp [Real.volume_real_Ioc_of_le hs]
  have hrr : 0 ≤ M.r s k * M.r t k ∧ M.r s k * M.r t k ≤ r*r :=
    ⟨mul_nonneg (M.r_pos hs' k).le (M.r_pos ht k).le,mul_le_mul (rate_le M hs' k) (rate_le M ht k)
      (M.r_pos ht k).le hr.le⟩
  have hd : 0 ≤ s-t := sub_nonneg.mpr hs
  let R := fun x => 3 * ((s-t)^2 * (r*r)^2 * B.W s x k ^ 2) +
    3 * ((s-t)^2 * (M.mass k * (r*r))^2 * B.Y x k ^ 2) +
      3 * ((s-t) * ∫ u in Ioc t s, vel B V k u x ^ 2)
  have i₁ := (hWi.const_mul ((s-t)^2 * (r*r)^2)).const_mul 3
  have i₂ := (hYi.const_mul ((s-t)^2 * (M.mass k * (r*r))^2)).const_mul 3
  have i₃ := (hJi.const_mul (s-t)).const_mul 3
  have hR : Integrable R (law B V) := (i₁.add i₂).add i₃
  have hle (x) : lag B V k t s x ^ 2 ≤ R x := by
    rw [lag_eq hV k ht hs]
    let a := -(s-t) * (M.r s k * M.r t k) * B.W s x k
    let b := (s-t) * (M.mass k * (M.r s k * M.r t k)) * B.Y x k
    let j := ∫ u in Ioc t s, vel B V k u x
    have ha : a^2 ≤ (s-t)^2 * (r*r)^2 * B.W s x k ^ 2 := by
      have : a^2 = (s-t)^2 * (M.r s k * M.r t k)^2 * B.W s x k ^ 2 := by unfold a; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hrr.1 hrr.2 2) (sq_nonneg _)) (sq_nonneg _)
    have hb : b^2 ≤ (s-t)^2 * (M.mass k * (r*r))^2 * B.Y x k ^ 2 := by
      have : b^2 = (s-t)^2 * (M.mass k * (M.r s k * M.r t k))^2 * B.Y x k ^ 2 := by unfold b; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (M.pos k).le hrr.1)
          (mul_le_mul_of_nonneg_left hrr.2 (M.pos k).le) 2) (sq_nonneg _)) (sq_nonneg _)
    have hj : j^2 ≤ (s-t) * ∫ u in Ioc t s, vel B V k u x ^ 2 := interval_square (vel_cont hV k x) hs
    change (a+b+j)^2 ≤ _
    unfold R
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-j),sq_nonneg (b-j)]
  have hi : Integrable (fun x => lag B V k t s x ^ 2) (law B V) :=
    hR.mono' ((lag_meas hV k ht hs).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  refine ⟨hi,(integral_mono hi hR hle).trans ?_⟩
  have h₁ := integral_add (i₁.add i₂) i₃
  have h₂ := integral_add i₁ i₂
  simp only [Pi.add_apply] at h₁
  unfold R
  rw [h₁,h₂]
  simp only [integral_const_mul]
  have z₁ := mul_le_mul_of_nonneg_left hWb (show 0 ≤ (s-t)^2 * (r*r)^2 by positivity)
  have z₃ := mul_le_mul_of_nonneg_left hJb hd
  change _ ≤ (3 * ((r*r)^2 * (C₀ * |T|)) + 3 * ((M.mass k * (r*r))^2 * Ky) + 3 * m) * (s-t)^2
  change 3 * _ + 3 * (_ * Ky) + 3 * _ ≤ _
  nlinarith

lemma tone_indep (l : I → ℝ) (c : ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) :
    IndepFun (tone B V l c t) (jump B t s) (law B V) := by
  have hm : Measurable[full B t] (tone B V l c t) := (tone_past hV l c ht).mono (past_le_full B t) le_rfl
  obtain ⟨T,hT,hTe⟩ := hm.exists_eq_measurable_comp
  rw [hTe]
  exact (jump_indep (B := B) hV ht hs).2.comp hT measurable_id

/-- Bounded functions of the past are orthogonal to centered increments. -/
lemma past_zero {t : ℝ} {h D : Ω → ℝ} (hh : Measurable[past B t] h) (hb : ∀ x, |h x| ≤ 1)
    (hD : Integrable D (law B V)) (hz : ∀ A, MeasurableSet[past B t] A → (∫ x in A, D x ∂law B V) = 0) :
    (∫ x, h x * D x ∂law B V) = 0 := by
  have hp := probability (B := B) hV
  have hc : (fun _ => (0:ℝ)) =ᵐ[law B V] (law B V)[D|past B t] :=
    ae_eq_condExp_of_forall_setIntegral_eq (past_le B t) hD (fun _ _ _ => integrableOn_zero)
      (fun A hA _ => by rw [hz A hA]; simp) aestronglyMeasurable_const
  have hm := condExp_stronglyMeasurable_mul_of_bound (past_le B t) hh.stronglyMeasurable hD 1
    (ae_of_all _ hb)
  have he := integral_condExp (μ := law B V) (past_le B t) (f := h * D)
  change (∫ x, (h * D) x ∂law B V) = 0
  rw [← he]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hm,hc] with x h₁ h₂
  rw [h₁,Pi.mul_apply,← h₂,mul_zero]

end Ordered.Profile.Built.FlowPath
end
