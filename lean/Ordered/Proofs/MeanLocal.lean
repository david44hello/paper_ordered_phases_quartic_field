-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeanLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical

variable {P : State}

/-- The cube estimate transports with the very same constant. -/
theorem translate_estimate (hi : Invariant P) {C : ℝ} {r : ℝ}
    (hb : ∀ f : Test, Function.support f ⊆ Metric.ball (0 : Space) r →
      ∀ a : ℝ, 0 ≤ a → (∀ x, |f x| ≤ a) →
        ∃ h : MemLp (fun X : Field => X f) 2 P.toMeasure,
          ‖h.toLp (fun X : Field => X f)‖ ≤ C * a)
    (z : Space) (f : Test) (hf : Function.support f ⊆ Metric.ball z r)
    (a : ℝ) (ha : 0 ≤ a) (hfa : ∀ x, |f x| ≤ a) :
    ∃ h : MemLp (fun X : Field => X f) 2 P.toMeasure,
      ‖h.toLp (fun X : Field => X f)‖ ≤ C * a := by
  let g := translateTest (-z) f
  have e (x : Space) : g x = f (x+z) := by
    change f (x + - -z) = _
    rw [neg_neg]
  have hg : Function.support g ⊆ Metric.ball (0 : Space) r := by
    intro x hx
    have hx' := hf (show f (x+z) ≠ 0 by rw [← e]; exact hx)
    simpa [Metric.mem_ball, dist_eq_norm] using hx'
  obtain ⟨h,hb'⟩ := hb g hg a ha fun x => by rw [e]; exact hfa _
  have he : (fun X : Field => X f) = (fun X : Field => X g) ∘ translateField z := by
    funext X
    change X f = X (translateTest z g)
    congr 1
    apply TestFunction.ext
    intro x
    change f x = g (x + -z)
    rw [e, neg_add_cancel_right]
  rw [he]
  refine ⟨h.comp_measurePreserving (preserving hi z), ?_⟩
  rw [Lp.norm_toLp, eLpNorm_comp_measurePreserving h.aestronglyMeasurable (preserving hi z)]
  rwa [Lp.norm_toLp] at hb'

theorem moments_mono {A B : Set Space} (h : MomentsOn P B) (hab : A ⊆ B) :
    MomentsOn P A := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun f hf => h f (hf.trans hab)⟩

/-- A cutoff and the complementary remainder incur at most the sum
of the two local L² bounds. -/
theorem moments_split (hP : FieldLaw P) {A : Set Space} (hA : MomentsOn P A)
    (z : Space) {r : ℝ} (hr : 0 < r) (hz : MomentsOn P (Metric.ball z r)) :
    MomentsOn P (Metric.ball z (r/2) ∪ A) := by
  let ψ : ContDiffBump z := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨C,hC,hz⟩ := hz
  obtain ⟨D,hD,hA⟩ := hA
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro f hf a ha hfa
  let g : Test := ⟨fun x => f x * ψ x, f.contDiff.mul ψ.contDiff,
    f.hasCompactSupport.mul_right (f' := ψ), fun _ _ => trivial⟩
  have hg : Function.support g ⊆ Metric.ball z r := by
    intro x hx
    have hψ : x ∈ Function.support ψ := by
      intro h0
      exact hx (show f x * ψ x = 0 by rw [h0,mul_zero])
    rwa [ψ.support_eq] at hψ
  have hrest : Function.support (f-g) ⊆ A := by
    intro x hx
    have hx' : f x ≠ 0 := by
      intro h0
      exact hx (show f x - f x * ψ x = 0 by rw [h0,zero_mul,sub_zero])
    rcases hf hx' with h|h
    · have e := ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall h)
      exact (hx (show f x - f x * ψ x = 0 by rw [e,mul_one,sub_self])).elim
    · exact h
  obtain ⟨h₁,b₁⟩ := hz g hg a ha fun x => by
    change |f x * ψ x| ≤ a
    rw [abs_mul, abs_of_nonneg ψ.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) ψ.le_one).trans (hfa x)
  obtain ⟨h₂,b₂⟩ := hA (f-g) hrest a ha fun x => by
    change |f x - f x * ψ x| ≤ a
    rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr ψ.le_one)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ ψ.nonneg)).trans (hfa x)
  have he : (fun X : Field => X f) =ᵐ[P.toMeasure]
      (fun X => X g) + (fun X => X (f-g)) := by
    have h := ae_add hP g (f-g)
    rw [add_sub_cancel] at h
    exact h
  refine ⟨(h₁.add h₂).ae_eq he.symm, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_congr_ae he, ← Lp.norm_toLp _ (h₁.add h₂),
    MemLp.toLp_add h₁ h₂, add_mul]
  exact (norm_add_le _ _).trans (add_le_add b₁ b₂)

/-- Only the estimate on a single fixed open cube centered at zero
is needed. All compact-support bounds used below follow by finite covering. -/
theorem compactMoments (hP : FieldLaw P) (hi : Invariant P)
    {r : ℝ} (hr : 0 < r) (hl : MomentsOn P (Metric.ball 0 r)) :
    CompactMoments P := by
  have ht (z : Space) : MomentsOn P (Metric.ball z r) := by
    obtain ⟨C,hC,hb⟩ := hl
    exact ⟨C,hC,translate_estimate hi hb z⟩
  intro K hK
  obtain ⟨t,ht'⟩ := hK.elim_finite_subcover (fun z => Metric.ball z (r/2))
    (fun _ => Metric.isOpen_ball) fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos hr)⟩
  apply moments_mono _ ht'
  clear ht'
  induction t using Finset.induction_on with
  | empty =>
    apply moments_mono hl
    simp
  | @insert z t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact moments_split hP ih z hr (ht z)

/-- Direct paper-style input on one fixed closed cube, in terms of the
actual second moments. Integrability is explicit to exclude Lean's default
value of a divergent Bochner integral. -/
def CubeSecondMoment (P : State) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test, tsupport f ⊆ Metric.closedBall (0 : Space) r →
    ∀ a : ℝ, 0 ≤ a → (∀ x, |f x| ≤ a) →
      Integrable (fun X : Field => (X f)^2) P.toMeasure ∧
        (∫ X, (X f)^2 ∂P.toMeasure) ≤ C * a^2

theorem momentsOn_of_cube {r : ℝ} (hl : CubeSecondMoment P r) :
    MomentsOn P (Metric.ball 0 r) := by
  obtain ⟨C,hC,h⟩ := hl
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro f hf a ha hfa
  have ht : tsupport f ⊆ Metric.closedBall (0 : Space) r :=
    closure_minimal (hf.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  obtain ⟨hi,hb⟩ := h f ht a ha hfa
  have hx := (memLp_two_iff_integrable_sq
    (show Measurable (fun X : Field => X f) from measurable_pi_apply _).aestronglyMeasurable).mpr hi
  refine ⟨hx,?_⟩
  have eq : ‖hx.toLp _‖^2 = ∫ X, (X f)^2 ∂P.toMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with X he
    rw [he]
    simp [sq]
  apply le_of_sq_le_sq _ (by positivity)
  rwa [eq, mul_pow, Real.sq_sqrt hC]

/-- At a fixed scale only the upper comparison of marginals is needed
to transfer the second moment estimate from a reference law. The chart
may be any set containing the closed cube. -/
theorem cube_of_marginal_le {T : State} {r : ℝ} {U : Set Space}
    (hU : Metric.closedBall (0 : Space) r ⊆ U)
    {c : ENNReal} (hc : c ≠ ⊤) (hdom : marginal P U ≤ c • marginal T U)
    (hT : CubeSecondMoment T r) : CubeSecondMoment P r := by
  obtain ⟨C,hC,hb⟩ := hT
  refine ⟨c.toReal * C, mul_nonneg ENNReal.toReal_nonneg hC, ?_⟩
  intro f hf a ha hfa
  obtain ⟨hint,hbound⟩ := hb f hf a ha hfa
  let i : ↥(regionTests U) := ⟨f,hf.trans hU⟩
  let F := fun X : ↥(regionTests U) → ℝ => (X i)^2
  have hF : Measurable F := (measurable_pi_apply _).pow_const _
  have hmap (Q : State) :
      (∫ X, F X ∂marginal Q U) = ∫ X, (X f)^2 ∂Q.toMeasure :=
    integral_map (measurable_observe U).aemeasurable hF.aestronglyMeasurable
  have hi : Integrable F (marginal T U) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_observe U).aemeasurable).mpr hint
  have hi' := hi.smul_measure hc
  have hiP : Integrable F (marginal P U) := hi'.mono_measure hdom
  refine ⟨hiP.comp_aemeasurable (measurable_observe U).aemeasurable,?_⟩
  have hle := integral_mono_measure hdom (.of_forall fun X => sq_nonneg (X i)) hi'
  rw [hmap P, integral_smul_measure, hmap T, smul_eq_mul] at hle
  rw [mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_left hbound ENNReal.toReal_nonneg)

end Ordered.Mean
end
