-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorConvergence
public import Ordered.Proofs.LineOperatorDensity

/-! Section 22. Strong continuity at the origin for the constant
profile. A uniform norm bound away from zero suffices for the extension
from bounded vectors. Doubling turns weak convergence into strong convergence. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Strong
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : ℝ → E →L[ℂ] E} {M : ℝ}

/-- This is the only semigroup identity needed below. -/
def Doubles (T : ℝ → E →L[ℂ] E) : Prop :=
  ∀ d, 0 < d → T (d+d) = (T d).adjoint * T d

theorem near_bound (hd : Doubles T) (hm : ∀ d ∈ Icc (1:ℝ) 2, ‖T d‖ ≤ M)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) : ‖T t‖ ≤ max 1 M := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : (1:ℝ) < 2)
  have hb : 1 < (2:ℝ)^n * t := (div_lt_iff₀ ht).mp hn
  clear hn
  induction n generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hb
    exact (hm t ⟨hb.le,ht'⟩).trans (le_max_right _ _)
  | succ n ih =>
    rcases le_or_gt 1 t with h|h
    · exact (hm t ⟨h,ht'⟩).trans (le_max_right _ _)
    have h₁ := ih (t := t+t) (by positivity) (by linarith)
      (by rw [pow_succ] at hb; linarith)
    have h₂ : ‖T t‖^2 = ‖T (t+t)‖ := by
      rw [hd t ht]
      exact CStarRing.norm_sq
    nlinarith [le_max_left (1:ℝ) M]

theorem strong_test (hd : Doubles T) {u : E}
    (hw : Tendsto (fun t => (⟪u,T t u⟫_ℂ).re) (𝓝[>] (0:ℝ)) (𝓝 (‖u‖^2))) :
    Tendsto (fun t => T t u) (𝓝[>] (0:ℝ)) (𝓝 u) := by
  have ht : Tendsto (fun t : ℝ => t+t) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_id.mono_left h).add (tendsto_id.mono_left h))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_pos (show 0 < t from ht) ht
  have ha : Tendsto (fun t => ‖u-T t u‖^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := ((hw.comp ht).sub (hw.const_mul 2)).const_add (‖u‖^2)
    rw [show ‖u‖^2+(‖u‖^2-2*‖u‖^2) = 0 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hpos
    change 0 < t at hpos
    change ‖u‖^2+((⟪u,T (t+t) u⟫_ℂ).re - 2*(⟪u,T t u⟫_ℂ).re) = _
    have hsq : (⟪T t u,T t u⟫_ℂ).re = ‖T t u‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hd t hpos,show ((T t).adjoint * T t) u = (T t).adjoint (T t u) from rfl,
      ContinuousLinearMap.adjoint_inner_right,hsq,norm_sub_sq (𝕜 := ℂ)]
    change ‖u‖^2 + (‖T t u‖^2 - 2*(⟪u,T t u⟫_ℂ).re) =
      ‖u‖^2 - 2*(⟪u,T t u⟫_ℂ).re + ‖T t u‖^2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,norm_sub_rev u]
    using ha.sqrt

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Strong continuity from the scalar free-line limit on bounded slice
tests. No uniform-in-profile regularity at the origin is required. -/
theorem at_zero {U : ℝ → H μ →L[ℂ] H μ} (hd : Doubles U)
    (hm : ∀ t ∈ Icc (1:ℝ) 2, ‖U t‖ ≤ M)
    (hw : ∀ u : H μ, (∃ C : ℝ, ∀ᵐ x ∂μ, ‖u x‖ ≤ C) →
      Tendsto (fun t => (⟪u,U t u⟫_ℂ).re) (𝓝[>] (0:ℝ)) (𝓝 (‖u‖^2))) (u : H μ) :
    Tendsto (fun t => U t u) (𝓝[>] (0:ℝ)) (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := max 1 M
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨z,hz⟩ := (Lp.simpleFunc.denseRange (μ := μ) (E := ℂ)
    (p := 2) ENNReal.ofNat_ne_top).exists_dist_lt u (show 0 < ε / 2 / (C+1) by positivity)
  let v : H μ := z
  have hb : ∃ c : ℝ, ∀ᵐ x ∂μ, ‖v x‖ ≤ c := by
    obtain ⟨c,hm⟩ := (Lp.simpleFunc.toSimpleFunc z).exists_forall_norm_le
    exact ⟨c,(Lp.simpleFunc.toSimpleFunc_eq_toFun z).mono fun x hx => hx ▸ hm x⟩
  have h := Metric.tendsto_nhds.mp (strong_test hd (hw v hb)) (ε/2) (half_pos hε)
  filter_upwards [h,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t hv ht ht'
  have he : dist (U t u) (U t v) ≤ C * dist u v := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((U t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (near_bound hd hm ht ht'.le) (norm_nonneg _))
  have hz' : dist u v * (C+1) < ε/2 := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hz
  exact (dist_triangle (U t u) (U t v) u).trans_lt (by
    linarith [dist_triangle (U t v) v u, dist_comm u v])

section Line
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

def corr (x : Ω → X × X) (u : H μ) (ω : Ω) := conj (u (x ω).1) * u (x ω).2

omit [IsProbabilityMeasure μ] in
theorem weak_error (l : Law P μ) (w : Weight P)
    {u : H μ} {C : ℝ} (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ C) :
    ‖(∫ ω, (w.W ω : ℂ) * corr l.x u ω ∂P) - ∫ ω, corr l.x u ω ∂P‖ ≤
      (∫ ω, |w.W ω - 1| ∂P) * C^2 := by
  have hm : Measurable (corr l.x u) :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable u).measurable.comp
      (measurable_fst.comp l.meas))).mul ((Lp.stronglyMeasurable u).measurable.comp
        (measurable_snd.comp l.meas))
  have h₀ : ∀ᵐ ω ∂P, ‖corr l.x u ω‖ ≤ C^2 := by
    have h₁ : ∀ᵐ p ∂μ.prod μ, ‖u p.1‖ ≤ C ∧ ‖u p.2‖ ≤ C :=
      (Measure.quasiMeasurePreserving_fst.ae hu).and (Measure.quasiMeasurePreserving_snd.ae hu)
    filter_upwards [ae_of_ae_map l.meas.aemeasurable (l.ac.ae_le h₁)] with ω h
    rw [corr,norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul h.1 h.2 (norm_nonneg _) ((norm_nonneg _).trans h.1)
  have hi : Integrable (fun ω => (w.W ω : ℂ) * corr l.x u ω) P := by
    refine (w.int.norm.mul_const (C^2)).mono'
      (w.meas.complex_ofReal.mul hm).aestronglyMeasurable ?_
    filter_upwards [h₀] with ω h
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  rw [← integral_sub hi (Integrable.of_bound hm.aestronglyMeasurable (C^2) h₀),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le (((w.int.sub (integrable_const (1:ℝ))).abs).mul_const _)
  filter_upwards [h₀] with ω h
  rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
/-- Only the free weak limit on bounded functions and L¹ convergence
of the weight to one are needed in addition to doubling and a norm
bound away from zero. The line law may depend on the length. -/
theorem from_line {U : ℝ → H μ →L[ℂ] H μ} (hd : Doubles U)
    (hm : ∀ t ∈ Icc (1:ℝ) 2, ‖U t‖ ≤ M)
    (ν : ℝ → Measure Ω) [∀ t, IsProbabilityMeasure (ν t)]
    (l : ∀ t, Law (ν t) μ) (w : ∀ t, Weight (ν t))
    (hU : ∀ t, 0 < t → ∀ u : H μ, ⟪u,U t u⟫_ℂ =
      ∫ ω, ((w t).W ω : ℂ) * corr (l t).x u ω ∂ν t)
    (hfree : ∀ u : H μ, (∃ C : ℝ, ∀ᵐ x ∂μ, ‖u x‖ ≤ C) →
      Tendsto (fun t => ∫ ω, corr (l t).x u ω ∂ν t)
        (𝓝[>] (0:ℝ)) (𝓝 (Complex.ofReal (‖u‖^2))))
    (hw : Tendsto (fun t => ∫ ω, |(w t).W ω - 1| ∂ν t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (u : H μ) : Tendsto (fun t => U t u) (𝓝[>] (0:ℝ)) (𝓝 u) := by
  refine at_zero hd hm (fun v hv => ?_) u
  have hf := hfree v hv
  obtain ⟨C,hC⟩ := hv
  have he : Tendsto (fun t => ⟪v,U t v⟫_ℂ - ∫ ω, corr (l t).x v ω ∂ν t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := hw.mul_const (C^2)
    rw [zero_mul] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hU t ht]
    exact weak_error (l t) (w t) hC
  have h := (he.add hf).re
  simp only [sub_add_cancel, zero_add] at h
  exact h

end Line
end Strong
end Ordered.LineOperator
end
