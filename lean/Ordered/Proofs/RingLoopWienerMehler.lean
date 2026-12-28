-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerField
public import Ordered.Proofs.FreeIntervalsMehler

/-! Section 22. Averaging over an independent copy of the slice. The
average is an L¹ contraction, so it is determined by its values on the
total family of normalized exponentials. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Wiener
open ProbabilityTheory MeridianApprox.FreeIntervals
open OU (State μ Rate update average decay sd)
open Ordered.RingModes.Noise (law)

/-- Linear substitution of coefficient vectors for the coordinates. -/
def push (T : ℕ → Coef) : Coef →ₗ[ℂ] Coef := Finsupp.linearCombination ℂ T

theorem push_single (T : ℕ → Coef) (i : ℕ) (c : ℂ) :
    push T (Finsupp.single i c) = c • T i := Finsupp.linearCombination_single ℂ c i

def scaling (r : ℕ → ℝ) (i : ℕ) : Coef := Finsupp.single i (r i : ℂ)

theorem scaling_apply (r : ℕ → ℝ) (f : Coef) (i : ℕ) : push (scaling r) f i = r i * f i := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,add_apply,add_apply,hf,hg,mul_add]
  | single j c =>
    rw [push_single,scaling,Finsupp.smul_single,smul_eq_mul]
    by_cases h : j = i
    · subst h
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same,mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h),Finsupp.single_eq_of_ne (Ne.symm h),mul_zero]

theorem scaling_support (r : ℕ → ℝ) (f : Coef) : (push (scaling r) f).support ⊆ f.support := by
  intro i hi
  rw [Finsupp.mem_support_iff,scaling_apply] at hi
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)

theorem scaling_square (r : ℕ → ℝ) (f : Coef) :
    square (push (scaling r) f) = ∑ i ∈ f.support, (r i : ℂ)^2 * f i ^ 2 := by
  rw [square_on _ (scaling_support r f)]
  exact Finset.sum_congr rfl fun i _ => by rw [scaling_apply,mul_pow]

theorem scaling_form (r : ℕ → ℝ) (f : Coef) (s : State) :
    form (push (scaling r) f) s = ∑ i ∈ f.support, r i * f i * (s i : ℂ) := by
  rw [form_on _ (scaling_support r f)]
  exact Finset.sum_congr rfl fun i _ => by rw [scaling_apply]

variable (R : Rate) {d : ℝ}

theorem pair_preserves (hd : 0 < d) :
    MeasurePreserving (fun ω => (OU.x R 0 ω,OU.fresh R 0 d ω)) law (μ.prod μ) := by
  have hi : IndepFun (OU.x R 0) (OU.fresh R 0 d) law := by
    have h := (OU.independent R hd).comp (OU.current_meas 0) measurable_id
    rw [OU.current_history,Function.id_comp] at h
    exact h
  have hx := OU.stationary R 0
  have hy := OU.fresh_law R hd
  refine ⟨hx.measurable.prodMk hy.measurable,?_⟩
  rw [hi.map_prod_eq_prod_map_map hx.measurable.aemeasurable hy.measurable.aemeasurable,
    hx.map_eq,hy.map_eq]

theorem update_preserves (hd : 0 < d) :
    MeasurePreserving (Function.uncurry (update R d)) (μ.prod μ) μ := by
  refine ⟨OU.update_meas R d,?_⟩
  rw [← (pair_preserves R hd).map_eq,
    Measure.map_map (OU.update_meas R d) (pair_preserves R hd).measurable,
    ← (OU.stationary R d).map_eq]
  congr 1
  funext ω
  have h := OU.evolve R hd ω
  rw [sub_zero] at h
  exact h

theorem average_ae (hd : 0 < d) {g : SlabTransfer.H μ} {G : State → ℂ} (h : ⇑g =ᵐ[μ] G) :
    average R d g =ᵐ[μ] fun s => ∫ v, G (update R d s v) ∂μ := by
  have hh := (update_preserves R hd).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with s hs
  exact integral_congr_ae hs

theorem update_integrable (hd : 0 < d) (g : SlabTransfer.H μ) :
    Integrable (⇑g ∘ Function.uncurry (update R d)) (μ.prod μ) :=
  (update_preserves R hd).integrable_comp_of_integrable ((Lp.memLp g).integrable (by norm_num))

theorem average_integrable (hd : 0 < d) (g : SlabTransfer.H μ) :
    ∀ᵐ s ∂μ, Integrable (fun v => g (update R d s v)) μ :=
  (update_integrable R hd g).prod_right_ae

theorem average_measurable (g : SlabTransfer.H μ) : StronglyMeasurable (average R d g) :=
  ((Lp.stronglyMeasurable g).comp_measurable (OU.update_meas R d)).integral_prod_right'

theorem average_bound (hd : 0 < d) (g k : SlabTransfer.H μ) :
    ∫⁻ s, ‖average R d g s - average R d k s‖ₑ ∂μ ≤ ‖g-k‖ₑ := by
  let F := fun s : State => g s - k s
  have hF : Measurable F :=
    (Lp.stronglyMeasurable g).measurable.sub (Lp.stronglyMeasurable k).measurable
  have h₁ : ∀ᵐ s ∂μ, ‖average R d g s - average R d k s‖ₑ ≤
      ∫⁻ v, ‖F (update R d s v)‖ₑ ∂μ := by
    filter_upwards [average_integrable R hd g,average_integrable R hd k] with s hg hk
    change ‖(∫ v, g (update R d s v) ∂μ) - ∫ v, k (update R d s v) ∂μ‖ₑ ≤ _
    rw [← integral_sub hg hk]
    exact eNorm_integral_le_lintegral_eNorm _
  refine (lintegral_mono_ae h₁).trans ?_
  have hm : Measurable (fun p : State × State => ‖F (Function.uncurry (update R d) p)‖ₑ) :=
    (hF.comp (OU.update_meas R d)).eNorm
  have h₂ := lintegral_prod (μ := μ) (ν := μ) _ hm.aemeasurable
  refine (h₂.symm.trans ((update_preserves R hd).lintegral_comp hF.eNorm)).trans_le ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,Lp.eNorm_def]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (q := 2) (by norm_num)).trans_eq ?_
  exact eLpNorm_congr_ae (Lp.coeFn_sub g k).symm

/-- Two operators which agree on normalized exponentials are equal. -/
theorem average_unique (hd : 0 < d) (T : SlabTransfer.H μ →L[ℂ] SlabTransfer.H μ)
    (h : ∀ f, average R d (coherentLp f) =ᵐ[μ] T (coherentLp f)) (g : SlabTransfer.H μ) :
    average R d g =ᵐ[μ] T g := by
  let L := Finsupp.linearCombination ℂ coherentLp
  have hL (c : Coef →₀ ℂ) : average R d (L c) =ᵐ[μ] T (L c) := by
    induction c using Finsupp.induction_linear with
    | zero =>
      rw [map_zero,map_zero]
      refine (average_ae R hd (Lp.coeFn_zero ℂ 2 μ)).trans ?_
      refine EventuallyEq.trans (ae_of_all _ fun s => ?_) (Lp.coeFn_zero ℂ 2 μ).symm
      simp
    | add x y hx hy =>
      rw [map_add,map_add]
      refine (average_ae R hd (Lp.coeFn_add _ _)).trans ?_
      filter_upwards [hx,hy,average_integrable R hd (L x),average_integrable R hd (L y),
        Lp.coeFn_add (T (L x)) (T (L y))] with s h₁ h₂ h₃ h₄ h₅
      rw [h₅,Pi.add_apply,← h₁,← h₂]
      exact integral_add h₃ h₄
    | single f c =>
      rw [Finsupp.linearCombination_single,map_smul]
      refine (average_ae R hd (Lp.coeFn_smul _ _)).trans ?_
      filter_upwards [h f,Lp.coeFn_smul c (T (coherentLp f))] with s h₁ h₂
      rw [h₂,Pi.smul_apply,← h₁]
      exact integral_const_mul c _
  have hd' : DenseRange L := combination_dense coherent_total
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (hd' g)
  choose c hc using hx
  have hb (n : ℕ) : ∫⁻ s, ‖average R d g s - T g s‖ₑ ∂μ ≤ ‖g - x n‖ₑ + ‖T (x n) - T g‖ₑ := by
    have h₁ : ∀ᵐ s ∂μ, ‖average R d g s - T g s‖ₑ ≤
        ‖average R d g s - average R d (x n) s‖ₑ + ‖(T (x n) - T g) s‖ₑ := by
      have hn := hL (c n)
      rw [hc] at hn
      filter_upwards [hn,Lp.coeFn_sub (T (x n)) (T g)] with s h₁ h₂
      rw [h₂,Pi.sub_apply,h₁]
      refine le_trans (le_of_eq ?_) (eNorm_add_le _ _)
      congr 1
      ring
    refine (lintegral_mono_ae h₁).trans ?_
    have hA : Measurable (fun s => ‖average R d g s - average R d (x n) s‖ₑ) :=
      ((average_measurable R g).measurable.sub (average_measurable R (x n)).measurable).eNorm
    rw [lintegral_add_left hA]
    refine add_le_add (average_bound R hd g (x n)) ?_
    have hm := Lp.aestronglyMeasurable (T (x n) - T g)
    rw [← eLpNorm_one_eq_lintegral_eNorm hm,Lp.eNorm_def]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hz : Tendsto (fun n => ‖g - x n‖ₑ + ‖T (x n) - T g‖ₑ) atTop (𝓝 0) := by
    have hc : Continuous (fun y => ‖g - y‖ₑ + ‖T y - T g‖ₑ) :=
      (continuous_const.sub continuous_id).eNorm.add
        ((T.continuous.sub continuous_const).eNorm)
    have := (hc.tendsto g).comp ht
    simpa [Function.comp_def] using this
  have he := le_antisymm (ge_of_tendsto' hz hb) bot_le
  have hB : AEMeasurable (fun s => ‖average R d g s - T g s‖ₑ) μ :=
    ((average_measurable R g).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (T g))).eNorm
  rw [lintegral_eq_zero_iff' hB] at he
  filter_upwards [he] with s hs
  exact sub_eq_zero.mp (eNorm_eq_zero.mp hs)

theorem form_update (f : Coef) (s v : State) : form f (update R d s v) =
    form (push (scaling (decay R d)) f) s + form (push (scaling (sd R d)) f) v := by
  rw [form_on f (Finset.Subset.refl _),scaling_form,scaling_form,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [update]
  push_cast
  ring

/-- The average of a normalized exponential has contracted coefficients. -/
theorem average_coherent (hd : 0 < d) (f : Coef) : average R d (coherentLp f) =ᵐ[μ]
    coherent (push (scaling (decay R d)) f) := by
  refine (average_ae R hd (coherent_ae f)).trans (ae_of_all _ fun s => ?_)
  have hq : square (push (scaling (decay R d)) f) + square (push (scaling (sd R d)) f) =
      square f := by
    rw [scaling_square,scaling_square,square_on f (Finset.Subset.refl _),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (sd R d i : ℂ)^2 = 1 - (decay R d i : ℂ)^2 := by
      exact_mod_cast Real.sq_sqrt (OU.sd_sq_pos R hd i).le
    rw [hs]
    ring
  have he (v : State) : coherent f (update R d s v) =
      Complex.exp (form (push (scaling (decay R d)) f) s - square f / 2) *
        Complex.exp (form (push (scaling (sd R d)) f) v) := by
    rw [coherent,form_update,← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,exp_integral,← Complex.exp_add,coherent,← hq]
  congr 1
  ring

end Ordered.RingLoop.Wiener
end
