-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopPathsPair
public import Ordered.Proofs.SewnPathInsertion

/-! Section 23. Two copies of an interval act on functions of two slices
by the product kernel. A pair vector with real quadratic form ⟨Ku,Kv⟩ is
the nonnegative function obtained by integrating out the far slice. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate TensorProduct
namespace Ordered.RingLoop.Paths
open Pressure SlabTransfer LineOperator UniformSpace SewnPath MeridianApprox.FreeIntervals

section Middle
variable {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Exchange the two inner variables. -/
def middle (p : (α × β) × (γ × δ)) : (α × γ) × (β × δ) := ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem middle_meas : Measurable (middle : (α × β) × (γ × δ) → (α × γ) × (β × δ)) := by
  unfold middle
  fun_prop

theorem middle_mp (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving middle ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  refine ⟨middle_meas,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf middle_meas]
  have h₁ : Measurable (fun p : α × β => ∫⁻ q : γ × δ, f (middle (p,q)) ∂c.prod d) :=
    (hf.comp middle_meas).lintegral_prod_right'
  have h₂ : Measurable (fun p : α × γ => ∫⁻ q : β × δ, f (p,q) ∂b.prod d) :=
    hf.lintegral_prod_right'
  have h₀ : Measurable (fun q : (α × β) × (γ × δ) => f (middle q)) := hf.comp middle_meas
  rw [lintegral_prod _ h₀.aemeasurable,lintegral_prod _ h₁.aemeasurable,
    lintegral_prod _ hf.aemeasurable,lintegral_prod _ h₂.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h₃ (y : β) : Measurable (fun q : γ × δ => f (middle ((x,y),q))) :=
    hf.comp (middle_meas.comp (measurable_const.prodMk measurable_id))
  have h₄ (z : γ) : Measurable (fun q : β × δ => f ((x,z),q)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  refine (lintegral_congr fun y => lintegral_prod _ (h₃ y).aemeasurable).trans
    (Eq.trans ?_ (lintegral_congr fun z => lintegral_prod _ (h₄ z).aemeasurable).symm)
  apply lintegral_lintegral_swap
  have h₅ : Measurable (fun q : (β × γ) × δ => f ((x,q.1.2),(q.1.1,q.2))) := by
    apply hf.comp
    fun_prop
  exact h₅.lintegral_prod_right'.aemeasurable

end Middle

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k l : Ω × Ω → ℝ} {U V K : Op μ}

def twin (k l : Ω × Ω → ℝ) (p : (Ω × Ω) × (Ω × Ω)) : ℝ := k (p.1.1,p.2.1) * l (p.1.2,p.2.2)

theorem twin_meas (hk : Measurable k) (hl : Measurable l) : Measurable (twin k l) :=
  (hk.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hl.comp (measurable_fst.snd.prodMk measurable_snd.snd))

theorem twin_mem (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ)) :
    MemLp (twin k l) 2 ((μ.prod μ).prod (μ.prod μ)) := by
  have h : MemLp (fun q : (Ω × Ω) × (Ω × Ω) => k q.1 * l q.2) 2
      ((μ.prod μ).prod (μ.prod μ)) := by
    have hm : AEStronglyMeasurable (fun q : (Ω × Ω) × (Ω × Ω) => k q.1 * l q.2)
        ((μ.prod μ).prod (μ.prod μ)) :=
      hk.aestronglyMeasurable.comp_fst.mul hl.aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm]
    simpa only [mul_pow] using hk.integrable_sq.mul_prod hl.integrable_sq
  exact h.comp_measurePreserving (middle_mp μ μ μ μ)

def twinOp (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ)) : Op (μ.prod μ) :=
  HS.operator (twin_mem hk hl)

theorem twin_represents (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ))
    (hU : Represents k U) (hV : Represents l V) :
    Represents (twin k l) (twinOp hk hl) :=
  HS.represents _ (twin_meas hU.meas hV.meas) fun _ => mul_nonneg (hU.nonneg _) (hV.nonneg _)

omit [IsProbabilityMeasure μ] in
theorem tensor_tmul (U V : Op μ) (u v : H μ) :
    Pressure.tensor U V (((u ⊗ₜ[ℂ] v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)) =
      (((U u ⊗ₜ[ℂ] V v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)) := by
  rw [Pressure.tensor,ContinuousLinearMap.completion_apply_coe,TensorProduct.mapL_tmul]

theorem twin_simple (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ))
    (hU : Represents k U) (hV : Represents l V) (u v : H μ) :
    twinOp hk hl (simple u v) = simple (U u) (V v) := by
  apply eq_of_simple
  intro a b
  rw [simple_inner,← hU.matrix,← hV.matrix,← integral_prod_mul]
  refine (HS.operator_matrix _ _ _).trans ?_
  have hm := (hU.integrable a u).mul_prod (hV.integrable b v)
  have he := integral_map (μ := (μ.prod μ).prod (μ.prod μ))
    (φ := (middle : (Ω × Ω) × (Ω × Ω) → _)) middle_meas.aemeasurable
    (f := fun q => form k a u q.1 * form l b v q.2) (by
      rw [(middle_mp μ μ μ μ).map_eq]
      exact hm.aestronglyMeasurable)
  rw [(middle_mp μ μ μ μ).map_eq] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (simple_ae a b),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (simple_ae u v)] with p hp hq
  simp only [Function.comp_apply] at hp hq
  simp only [form,twin,middle,hp,hq,map_mul,Complex.ofReal_mul]
  ring

theorem twin_apply (hk : MemLp k 2 (μ.prod μ)) (hl : MemLp l 2 (μ.prod μ))
    (hU : Represents k U) (hV : Represents l V) (x : H (μ.prod μ)) :
    twist (twinOp hk hl x) = Pressure.tensor U V (twist x) := by
  let T := (twist (μ := μ)).toContinuousLinearEquiv.toContinuousLinearMap
  have h : T.comp (twinOp hk hl) = (Pressure.tensor U V).comp T := by
    apply ext_simple
    intro u v
    change twist (twinOp hk hl (simple u v)) = Pressure.tensor U V (twist (simple u v))
    rw [twin_simple hk hl hU hV,twist_simple,twist_simple,tensor_tmul]
  exact DFunLike.congr_fun h x

omit [IsProbabilityMeasure μ] in
theorem tensor_adjoint (U V : Op μ) (u v : H μ) (x : Pair (H μ) (H μ)) :
    ⟪(((u ⊗ₜ[ℂ] v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)),Pressure.tensor U V x⟫_ℂ =
      ⟪(((U.adjoint u ⊗ₜ[ℂ] V.adjoint v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)),x⟫_ℂ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x with
    | add x y hx hy =>
      rw [Completion.coe_add,map_add,inner_add_right,inner_add_right,hx,hy]
    | tmul a b =>
      rw [tensor_tmul,Completion.inner_coe,Completion.inner_coe,TensorProduct.inner_tmul,
        TensorProduct.inner_tmul,ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left]

/-! The two collar vectors. -/

omit [IsProbabilityMeasure μ] in
theorem positive_inner {u v : H μ} (hu : Positive u) (hv : Positive v) :
    ⟪u,v⟫_ℂ = ((∫⁻ x, amp u x * amp v x ∂μ).toReal : ℂ) := by
  have he : ⟪u,v⟫_ℂ = Complex.ofReal (∫ x, ‖u x‖ * ‖v x‖ ∂μ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hu,hv] with x hx hy
    rw [RCLike.inner_apply']
    conv => lhs; rw [hx,hy]
    simp
  rw [← hu.inner hv,he,Complex.ofReal_re,ENNReal.toReal_ofReal
    (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]

def fold (μ : Measure Ω) (k : Ω × Ω → ℝ) (p : Ω × Ω) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (k (z,p.1)) * ENNReal.ofReal (k (z,p.2)) ∂μ

theorem fold_joint (hk : Measurable k) : Measurable (fun q : Ω × (Ω × Ω) =>
    ENNReal.ofReal (k (q.1,q.2.1)) * ENNReal.ofReal (k (q.1,q.2.2))) :=
  (hk.comp (measurable_fst.prodMk measurable_snd.fst)).ennreal_ofReal.mul
    (hk.comp (measurable_fst.prodMk measurable_snd.snd)).ennreal_ofReal

theorem fold_meas (hk : Measurable k) : Measurable (fold μ k) :=
  (fold_joint hk).lintegral_prod_left'

theorem fold_test (hK : Represents k K) {u v : H μ} (hu : Positive u) (hv : Positive v) :
    (∫⁻ x, amp (K u) x * amp (K v) x ∂μ) =
      ∫⁻ p, amp u p.1 * amp v p.2 * fold μ k p ∂μ.prod μ := by
  have hg (w : H μ) (x : Ω) : Measurable (fun z => ENNReal.ofReal (k (x,z)) * amp w z) :=
    (hK.meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul (measurable_amp w)
  have h₁ : (∫⁻ x, amp (K u) x * amp (K v) x ∂μ) =
      ∫⁻ x, ∫⁻ p : Ω × Ω, (ENNReal.ofReal (k (x,p.1)) * amp u p.1) *
        (ENNReal.ofReal (k (x,p.2)) * amp v p.2) ∂μ.prod μ ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [(gap hK hu).2,(gap hK hv).2] with x hx hy
    rw [hx,hy,lintegral_prod_mul (hg u x).aemeasurable (hg v x).aemeasurable]
  have hm : Measurable (fun q : Ω × (Ω × Ω) => (ENNReal.ofReal (k (q.1,q.2.1)) * amp u q.2.1) *
      (ENNReal.ofReal (k (q.1,q.2.2)) * amp v q.2.2)) :=
    ((hK.meas.comp (measurable_fst.prodMk measurable_snd.fst)).ennreal_ofReal.mul
      ((measurable_amp u).comp measurable_snd.fst)).mul
    ((hK.meas.comp (measurable_fst.prodMk measurable_snd.snd)).ennreal_ofReal.mul
      ((measurable_amp v).comp measurable_snd.snd))
  rw [h₁,lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun p => ?_
  have hp : Measurable (fun z => ENNReal.ofReal (k (z,p.1)) * ENNReal.ofReal (k (z,p.2))) :=
    (fold_joint hK.meas).comp (measurable_id.prodMk measurable_const)
  rw [fold,← lintegral_const_mul _ hp]
  refine lintegral_congr fun x => ?_
  ring

theorem ind_positive {s : Set Ω} (hs : MeasurableSet s) :
    Positive (ind μ hs) ∧ amp (ind μ hs) =ᵐ[μ] s.indicator 1 := by
  have h : ⇑(ind μ hs) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  constructor
  · filter_upwards [h] with x hx
    rw [hx]
    by_cases a : x ∈ s <;> simp [a]
  · filter_upwards [h] with x hx
    rw [amp,hx]
    by_cases a : x ∈ s <;> simp [a]

omit [IsProbabilityMeasure μ] in
theorem positive_real {u : H μ} (hu : Positive u) : RealVector u := by
  filter_upwards [hu] with x hx
  conv => lhs; rw [hx]
  rw [Complex.conj_ofReal]
  exact hx.symm

/-- A vector is determined by its values on pairs of real vectors. -/
theorem collar_function (hK : Represents k K) {c : ℝ} (hc : 0 ≤ c) {w : Pair (H μ) (H μ)}
    (h : ∀ u v : H μ, RealVector u → RealVector v →
      ⟪(((u ⊗ₜ[ℂ] v : H μ ⊗[ℂ] H μ)) : Pair (H μ) (H μ)),w⟫_ℂ = c * ⟪K u,K v⟫_ℂ) :
    Positive ((twist (μ := μ)).symm w) ∧
      amp ((twist (μ := μ)).symm w) =ᵐ[μ.prod μ] fun p => ENNReal.ofReal c * fold μ k p := by
  let a := (twist (μ := μ)).symm w
  have hrect {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ⟪K (ind μ hs),K (ind μ ht)⟫_ℂ = ((∫⁻ p in s ×ˢ t, fold μ k p ∂μ.prod μ).toReal : ℂ) ∧
        (∫⁻ p in s ×ˢ t, fold μ k p ∂μ.prod μ) ≠ ∞ := by
    have hp := (gap hK (ind_positive hs).1).1
    have hq := (gap hK (ind_positive ht).1).1
    have he : (∫⁻ p, amp (ind μ hs) p.1 * amp (ind μ ht) p.2 * fold μ k p ∂μ.prod μ) =
        ∫⁻ p in s ×ˢ t, fold μ k p ∂μ.prod μ := by
      rw [← lintegral_indicator (hs.prod ht)]
      apply lintegral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (ind_positive hs).2,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (ind_positive ht).2] with p hx hy
      simp only [Function.comp_apply] at hx hy
      rw [hx,hy]
      by_cases a : p.1 ∈ s <;> by_cases b : p.2 ∈ t <;> simp [a,b,mem_prod,indicator]
    rw [positive_inner hp hq,fold_test hK (ind_positive hs).1 (ind_positive ht).1,he]
    refine ⟨rfl,?_⟩
    rw [← he,← fold_test hK (ind_positive hs).1 (ind_positive ht).1,← hp.inner hq]
    exact ENNReal.ofReal_ne_top
  have hfin : (∫⁻ p, fold μ k p ∂μ.prod μ) ≠ ∞ := by
    simpa only [univ_prod_univ,Measure.restrict_univ] using (hrect .univ .univ).2
  have hae := ae_lt_top (fold_meas hK.meas) hfin
  have hi := integrable_toReal_of_lintegral_ne_top (fold_meas hK.meas).aemeasurable hfin
  let b := fun p : Ω × Ω => ((c * (fold μ k p).toReal : ℝ) : ℂ)
  have hb : Integrable b (μ.prod μ) := (hi.const_mul c).ofReal
  have hab : a =ᵐ[μ.prod μ] b := by
    apply rect_unique ((Lp.memLp a).integrable (by norm_num)) hb
    intro s t hs ht
    have h₁ : ⟪simple (ind μ hs) (ind μ ht),a⟫_ℂ = c * ⟪K (ind μ hs),K (ind μ ht)⟫_ℂ := by
      rw [← h _ _ (positive_real (ind_positive hs).1) (positive_real (ind_positive ht).1),
        ← twist_simple,← (twist (μ := μ)).inner_map_map (simple (ind μ hs) (ind μ ht)) a,
        LinearIsometryEquiv.apply_symm_apply]
    rw [← ind_inner (hs.prod ht),← simple_ind hs ht,h₁,(hrect hs ht).1]
    unfold b
    rw [integral_complex_ofReal,integral_const_mul,integral_toReal
      (fold_meas hK.meas).aemeasurable (ae_restrict_of_ae hae),Complex.ofReal_mul]
  constructor
  · filter_upwards [hab] with p hp
    change a p = (‖a p‖ : ℂ)
    rw [hp]
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hc ENNReal.toReal_nonneg)]
  · filter_upwards [hab,hae] with p hp hf
    change ENNReal.ofReal ‖a p‖ = _
    rw [hp]
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hc ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal hf.ne]

end Ordered.RingLoop.Paths
end
