-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Ordering
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical

abbrev H (P : State) := Lp ℝ 2 P.toMeasure

variable {P : State}

/-- Local second moment input, in square-root form. The norm on Space is
the maximum of the three coordinate norms. -/
def MomentsOn (P : State) (K : Set Space) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test, Function.support f ⊆ K →
    ∀ a : ℝ, 0 ≤ a → (∀ x, |f x| ≤ a) →
      ∃ h : MemLp (fun X : Field => X f) 2 P.toMeasure,
        ‖h.toLp (fun X : Field => X f)‖ ≤ C * a

def CompactMoments (P : State) : Prop := ∀ K, IsCompact K → MomentsOn P K

theorem bounded_test (f : Test) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, |f x| ≤ a := by
  obtain ⟨a,ha⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  exact ⟨a, (norm_nonneg _).trans (ha 0), fun x => by simpa using ha x⟩

theorem memLp (h : CompactMoments P) (f : Test) :
    MemLp (fun X : Field => X f) 2 P.toMeasure := by
  obtain ⟨a,ha,hf⟩ := bounded_test f
  obtain ⟨C,_,hC⟩ := h _ f.hasCompactSupport
  exact (hC f (subset_tsupport _) a ha hf).choose

theorem preserving (hi : Invariant P) (z : Space) :
    MeasurePreserving (translateField z) P.toMeasure P.toMeasure :=
  ⟨measurable_translateField z, by rw [← ProbabilityMeasure.toMeasure_map, hi]⟩

def shift (hi : Invariant P) (z : Space) : H P →ₗᵢ[ℝ] H P :=
  Lp.compMeasurePreservingₗᵢ ℝ (translateField z) (preserving hi z)

theorem shift_ae (hi : Invariant P) (z : Space) (v : H P) :
    shift hi z v =ᵐ[P.toMeasure] v ∘ translateField z :=
  Lp.coeFn_compMeasurePreserving _ _

theorem shift_zero (hi : Invariant P) (v : H P) : shift hi 0 v = v := by
  have e : translateField 0 = id := by
    funext X f
    change X (translateTest 0 f) = X f
    congr 1
    apply TestFunction.ext
    intro x
    change f (x + -(0 : Space)) = f x
    simp
  apply Lp.ext
  simpa [e] using shift_ae hi 0 v

theorem shift_add (hi : Invariant P) (s t : Space) (v : H P) :
    shift hi s (shift hi t v) = shift hi (s+t) v := by
  have e : translateField t ∘ translateField s = translateField (s+t) := by
    funext X f
    change X (translateTest s (translateTest t f)) = X (translateTest (s+t) f)
    congr 1
    apply TestFunction.ext
    intro x
    change f (x + -s + -t) = f (x + -(s+t))
    congr 1
    abel
  apply Lp.ext
  refine (shift_ae hi s _).trans ((EventuallyEq.comp_tendsto (shift_ae hi t v)
    (preserving hi s).quasiMeasurePreserving.tendsto_ae).trans ?_)
  rw [Function.comp_assoc, e]
  exact (shift_ae hi _ _).symm

/-- This is the full translation-group zero-one law. We use a measurable
version of an L² representative before taking inverse images. -/
theorem fixed_const (hi : Invariant P) (he : TranslationErgodic P)
    (v : H P) (hv : ∀ z, shift hi z v = v) :
    ∃ a, v =ᵐ[P.toMeasure] Function.const Field a := by
  have hm := (Lp.aestronglyMeasurable v).aemeasurable
  let g := hm.mk v
  have hg : v =ᵐ[P.toMeasure] g := hm.ae_eq_mk
  suffices ∃ a, g =ᵐ[P.toMeasure] Function.const Field a by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,hg.trans ha⟩
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro B hB
  have hA : MeasurableSet (g ⁻¹' B) := hm.measurable_mk hB
  have h := he _ hA fun z => by
    have h₀ : v =ᵐ[P.toMeasure] v ∘ translateField z := by
      simpa only [hv] using shift_ae hi z v
    have h₁ := hg.comp_tendsto (preserving hi z).quasiMeasurePreserving.tendsto_ae
    exact ((h₁.symm.trans (h₀.symm.trans hg)).mono fun X hX => by
      change (g ∘ translateField z) X ∈ B ↔ g X ∈ B
      rw [hX]).set_eq
  rcases h with h|h
  · right
    rw [ae_iff]
    simp only [not_not]
    exact h
  · left
    exact ae_iff.mpr ((prob_compl_eq_zero_iff hA).mpr h)

/-- Pull back only measurable identities through the Sobolev realization.
The event of simultaneous linearity over uncountably many tests need not
belong to the cylinder σ-algebra. -/
theorem law_identity (hP : FieldLaw P) {f g : Field → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ X : SobolevField, f X.val = g X.val) : f =ᵐ[P.toMeasure] g := by
  obtain ⟨ν,rfl⟩ := hP
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff measurable_subtypeVal.aemeasurable
    (measurableSet_eq_fun hf hg)).mpr (.of_forall h)

theorem ae_add (hP : FieldLaw P) (f g : Test) :
    (fun X : Field => X (f+g)) =ᵐ[P.toMeasure] (fun X => X f + X g) :=
  law_identity hP (measurable_pi_apply _) ((measurable_pi_apply _).add (measurable_pi_apply _))
    (fun X => X.property.1 _ _)

def smear (hP : FieldLaw P) (h : CompactMoments P) : Test →ₗ[ℝ] H P where
  toFun f := (memLp h f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine ((memLp h _).coeFn_toLp.trans (ae_add hP _ _)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact ((memLp h f).coeFn_toLp.add (memLp h g).coeFn_toLp).symm
  map_smul' c f := by
    apply Lp.ext
    have e : (fun X : Field => X (c • f)) =ᵐ[P.toMeasure] (fun X => c * X f) :=
      law_identity hP (measurable_pi_apply _) (measurable_const.mul (measurable_pi_apply _))
        fun X => X.property.2.1 _ _
    refine ((memLp h _).coeFn_toLp.trans e).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(memLp h f).coeFn_toLp] with X hX
    exact congrArg (c * ·) hX.symm

theorem smear_ae (hP : FieldLaw P) (h : CompactMoments P) (f : Test) :
    smear hP h f =ᵐ[P.toMeasure] (fun X => X f) :=
  (memLp h f).coeFn_toLp

theorem smear_shift (hP : FieldLaw P) (h : CompactMoments P) (hi : Invariant P)
    (z : Space) (f : Test) :
    shift hi z (smear hP h f) = smear hP h (translateTest z f) := by
  apply Lp.ext
  refine (shift_ae hi _ _).trans ?_
  exact ((smear_ae hP h f).comp_tendsto
    (preserving hi z).quasiMeasurePreserving.tendsto_ae).trans (smear_ae hP h _).symm

theorem shift_const (hi : Invariant P) (z : Space) (a : ℝ) :
    shift hi z (Lp.const 2 P.toMeasure a) = Lp.const 2 P.toMeasure a := by
  apply Lp.ext
  refine (shift_ae hi _ _).trans ?_
  exact ((Lp.coeFn_const 2 P.toMeasure a).comp_tendsto
    (preserving hi z).quasiMeasurePreserving.tendsto_ae).trans (Lp.coeFn_const _ _ _).symm

theorem inner_smear (hP : FieldLaw P) (h : CompactMoments P) (f : Test)
    {v : H P} {a : ℝ} (hv : v =ᵐ[P.toMeasure] Function.const Field a) :
    ⟪v, smear hP h f⟫_ℝ = a * ∫ X, X f ∂P.toMeasure := by
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv, smear_ae hP h f] with X hv' hf
  simp [hv', hf, mul_comm]

theorem centered_orthogonal (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) (he : TranslationErgodic P) (f : Test)
    (a : ℝ) (ha : (∫ X, X f ∂P.toMeasure) = a)
    (v : H P) (hv : ∀ z, shift hi z v = v) :
    ⟪v, smear hP h f - Lp.const 2 P.toMeasure a⟫_ℝ = 0 := by
  obtain ⟨c,hc⟩ := fixed_const hi he v hv
  rw [inner_sub_right, inner_smear hP h _ hc, ha, sub_eq_zero, L2.inner_def]
  symm
  calc
    _ = ∫ _ : Field, c * a ∂P.toMeasure := by
      apply integral_congr_ae
      filter_upwards [hc, Lp.coeFn_const 2 P.toMeasure a] with X hX hx
      rw [hX, hx]
      simp [mul_comm]
    _ = _ := by simp

theorem norm_sq_error (hP : FieldLaw P) (h : CompactMoments P) (f : Test) (a : ℝ) :
    ‖smear hP h f - Lp.const 2 P.toMeasure a‖ ^ 2 = errorSq P f a := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (smear hP h f) (Lp.const 2 P.toMeasure a),
    smear_ae hP h f, Lp.coeFn_const 2 P.toMeasure a] with X he hf ha
  rw [he, Pi.sub_apply, hf, ha]
  simp [sq]

end Ordered.Mean
end
