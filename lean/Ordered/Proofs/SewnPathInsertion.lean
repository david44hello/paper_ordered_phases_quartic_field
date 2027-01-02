-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferBridge

/-! Section 23. Integrating positive slice vectors through a retained
interval with an insertion, and through a gap. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SewnPath
open SlabTransfer

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {σ : Measure Y}

abbrev Op (μ : Measure X) := H μ →L[ℂ] H μ

/-- Positivity in the complex slice space. -/
def Positive (v : H μ) : Prop := ∀ᵐ x ∂μ, v x = (‖v x‖ : ℂ)

/-- A slab operator specified by its weak matrix identity on the path
measure. For insertions by sets this measure will be a restriction. -/
structure Interval (σ : Measure Y) (i j : Y → X) (S : Op μ) : Prop where
  left : QuasiMeasurePreserving i σ μ
  right : QuasiMeasurePreserving j σ μ
  measLeft : Measurable i
  measRight : Measurable j
  integrable : ∀ u v : H μ, Integrable (fun y => conj (u (i y)) * v (j y)) σ
  matrix : ∀ u v : H μ, ⟪u, S v⟫_ℂ = ∫ y, conj (u (i y)) * v (j y) ∂σ

variable [IsProbabilityMeasure μ] {v : H μ} {i j : Y → X} {S : Op μ}

theorem Interval.of_endpoint {K : X × X → ℝ} (d : EndpointLaw σ μ μ K)
    (h : Represents K S) : Interval σ d.i d.j S := by
  refine ⟨⟨d.hi.aemeasurable,d.left_ac⟩,⟨d.hj.aemeasurable,d.right_ac⟩,
    d.hi,d.hj,?_,d.matrix h⟩
  intro u v
  have hm : Measurable (fun y => (d.i y,d.j y)) := d.hi.prodMk d.hj
  let F := fun p : X × X => conj (u p.1) * v p.2
  have hf : Measurable F :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable u).measurable.comp
      measurable_fst)).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  apply (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp
  rw [d.joint, density, integrable_withDensity_iff_integrable_smul'
    h.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (h.integrable u v).congr (ae_of_all _ fun p => ?_)
  simp only [F, form, ENNReal.toReal_ofReal (h.nonneg p), Complex.real_smul]

omit [IsProbabilityMeasure μ] in
/-- Inserting a measurable event only requires the resulting weak
matrix identity. Absolute integrability is inherited by restriction. -/
theorem Interval.restrict (h : Interval σ i j S) {E : Set Y} {T : Op μ}
    (hT : ∀ u v : H μ, ⟪u, T v⟫_ℂ = ∫ y in E, conj (u (i y)) * v (j y) ∂σ) :
    Interval (σ.restrict E) i j T := by
  refine ⟨⟨h.measLeft.aemeasurable, ?_⟩, ⟨h.measRight.aemeasurable, ?_⟩,
    h.measLeft,h.measRight,fun u v => (h.integrable u v).restrict,hT⟩
  · exact ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map h.measLeft).trans
      h.left.absolutelyContinuous
  · exact ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map h.measRight).trans
      h.right.absolutelyContinuous

namespace Interval

theorem test (h : Interval σ i j S) (hv : Positive v) (s : Set X) (hs : MeasurableSet s) :
    (∫ x in s, S v x ∂μ) = Complex.ofReal (∫ y in i ⁻¹' s, ‖v (j y)‖ ∂σ) ∧
      IntegrableOn (fun y => ‖v (j y)‖) (i ⁻¹' s) σ := by
  let u := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)
  have hu : ⇑u =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have ht : (fun y => conj (u (i y)) * v (j y)) =ᵐ[σ]
      (i ⁻¹' s).indicator (fun y => (‖v (j y)‖ : ℂ)) := by
    filter_upwards [h.left.ae_eq_comp hu, h.right.ae hv] with y hy hy'
    simp only [Function.comp_apply] at hy
    by_cases a : i y ∈ s <;> simp [hy, a]
    exact hy'
  constructor
  · rw [← integral_complex_ofReal, ← integral_indicator (h.measLeft hs),
      ← integral_congr_ae ht, ← h.matrix, L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases a : x ∈ s <;> simp [hx,a]
  · have hh := ((h.integrable u v).congr ht).norm
    rw [← integrable_indicator_iff (h.measLeft hs)]
    refine hh.congr (ae_of_all _ fun y => ?_)
    by_cases a : i y ∈ s <;> simp [a]

theorem positive (h : Interval σ i j S) (hv : Positive v) : Positive (S v) := by
  have hi := (Lp.memLp (S v)).integrable (by norm_num)
  have hr : 0 ≤ᵐ[μ] fun x => (S v x).re := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hi.re
    intro s hs _
    rw [integral_re hi.integrableOn, (h.test hv s hs).1]
    exact integral_nonneg fun _ => norm_nonneg _
  have him : (fun x => (S v x).im) =ᵐ[μ] 0 := by
    apply hi.im.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    rw [integral_im hi.integrableOn, (h.test hv s hs).1]
    rfl
  filter_upwards [hr,him] with x hx hy
  change 0 ≤ (S v x).re at hx
  change (S v x).im = 0 at hy
  have e : S v x = ((S v x).re : ℂ) := Complex.ext rfl hy
  conv => lhs; rw [e]
  congr 1
  conv => rhs; rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

end Interval

def amp (u : H μ) (x : X) := ENNReal.ofReal ‖u x‖

omit [IsProbabilityMeasure μ] in
theorem measurable_amp (u : H μ) : Measurable (amp u) :=
  (Lp.stronglyMeasurable u).measurable.norm.ennreal_ofReal

/-- The weak matrix identity implies a measure identity for arbitrary
nonnegative test functions, even unbounded ones. -/
theorem Interval.push (h : Interval σ i j S) (hv : Positive v)
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, w x * amp (S v) x ∂μ) = ∫⁻ y, w (i y) * amp v (j y) ∂σ := by
  have hμ : μ.withDensity (amp (S v)) =
      (σ.withDensity (amp v ∘ j)).map i := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply h.measLeft hs, withDensity_apply _ hs,
      withDensity_apply _ (h.measLeft hs)]
    obtain ⟨ht, hi⟩ := h.test hv s hs
    have he : (∫ x in s, ‖S v x‖ ∂μ) = ∫ y in i ⁻¹' s, ‖v (j y)‖ ∂σ := by
      apply Complex.ofReal_injective
      rw [← ht, ← integral_complex_ofReal]
      exact integral_congr_ae (ae_restrict_of_ae ((h.positive hv).mono fun _ h' => h'.symm))
    have h₀ := ((Lp.memLp (S v)).integrable (by norm_num)).norm.integrableOn (s := s)
    exact (ofReal_integral_eq_lintegral_ofReal h₀ (ae_of_all _ fun _ =>
      norm_nonneg _)).symm.trans ((congrArg ENNReal.ofReal he).trans
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)))
  have he := congrArg (fun m => ∫⁻ x, w x ∂m) hμ
  rw [lintegral_map hw h.measLeft,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_amp _) hw,
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_amp v).comp h.measRight)
      (g := fun y => w (i y))
      (hw.comp h.measLeft)] at he
  simpa only [Pi.mul_apply, Function.comp_apply, mul_comm] using he

omit [IsProbabilityMeasure μ] in
theorem Positive.inner {u : H μ} (hu : Positive u) (hv : Positive v) :
    ENNReal.ofReal (⟪u,v⟫_ℂ).re = ∫⁻ x, amp u x * amp v x ∂μ := by
  have he : ⟪u,v⟫_ℂ = Complex.ofReal (∫ x, ‖u x‖ * ‖v x‖ ∂μ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hu,hv] with x hx hy
    rw [RCLike.inner_apply']
    conv => lhs; rw [hx,hy]
    simp
  have hi : Integrable (fun x => ‖u x‖ * ‖v x‖) μ :=
    (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  rw [he, Complex.ofReal_re, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact lintegral_congr fun _ => ENNReal.ofReal_mul (norm_nonneg _)

/-- The weak form of a nonnegative gap kernel gives the pointwise
propagation formula on almost every entrance slice. -/
theorem gap {K : X × X → ℝ} {G : Op μ} (hk : Represents K G) (hv : Positive v) :
    Positive (G v) ∧ ∀ᵐ x ∂μ,
      amp (G v) x = ∫⁻ z, ENNReal.ofReal (K (x,z)) * amp v z ∂μ := by
  suffices h : ∀ᵐ x ∂μ, G v x = (‖G v x‖ : ℂ) ∧
      amp (G v) x = ∫⁻ z, ENNReal.ofReal (K (x,z)) * amp v z ∂μ from
    ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩
  filter_upwards [hk.rows.formula v] with x hx
  let f := fun z => K (x,z) * ‖v z‖
  have h₀ (z) : 0 ≤ f z := mul_nonneg (hk.nonneg _) (norm_nonneg _)
  have he : row K v x =ᵐ[μ] fun z => (f z : ℂ) := by
    filter_upwards [hv] with z hz
    rw [row, hz, ← Complex.ofReal_mul]
  have hi : Integrable f μ := by
    refine (hx.1.congr he).norm.congr (ae_of_all _ fun z => ?_)
    simp [abs_of_nonneg (h₀ z)]
  have ho : G v x = Complex.ofReal (∫ z, f z ∂μ) := by
    rw [hx.2, integral_congr_ae he, integral_complex_ofReal]
  have hn : ‖G v x‖ = ∫ z, f z ∂μ := by
    rw [ho, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg h₀)]
  refine ⟨by rw [hn,ho], ?_⟩
  rw [amp, hn, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀)]
  exact lintegral_congr fun _ => ENNReal.ofReal_mul (hk.nonneg _)

end Ordered.SewnPath
end
