-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferRectangles
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

/-! Section 22. The line law, its endpoint density, and the conditional
Jensen estimate for squared kernel differences. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {μ : Measure X}

/-- Line endpoint map before interaction. -/
structure Law (P : Measure Ω) (μ : Measure X) where
  x : Ω → X × X
  meas : Measurable x
  ac : P.map x ≪ μ.prod μ

/-- A path multiplier, allowed to vanish. -/
structure Weight (P : Measure Ω) where
  W : Ω → ℝ
  meas : Measurable W
  nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω
  int : Integrable W P

namespace Weight

def weighted (w : Weight P) := P.withDensity (fun ω => ENNReal.ofReal (w.W ω))

instance finite (w : Weight P) : IsFiniteMeasure w.weighted := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal w.int w.nonneg]
  exact ENNReal.ofReal_ne_top

theorem ac (w : Weight P) : w.weighted ≪ P := withDensity_absolutelyContinuous _ _

def zero (P : Measure Ω) : Weight P :=
  ⟨fun _ => 0,measurable_const,ae_of_all _ fun _ => le_rfl,integrable_zero _ _ _⟩

end Weight

namespace Law

variable (l : Law P μ) (w v : Weight P)

def free := jointKernel μ μ (P.map l.x)
abbrev endpoints := w.weighted.map l.x
def kernel := jointKernel μ μ (l.endpoints w)
def average (p : X × X) := ((l.endpoints w).rnDeriv (P.map l.x) p).toReal

theorem free_meas : Measurable l.free := (Measure.measurable_rnDeriv _ _).ennreal_toReal
theorem kernel_meas : Measurable (l.kernel w) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
theorem avg_meas : Measurable (l.average w) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
theorem free_nn (p) : 0 ≤ l.free p := ENNReal.toReal_nonneg
theorem kernel_nn (p) : 0 ≤ l.kernel w p := ENNReal.toReal_nonneg

abbrev field := MeasurableSpace.comap l.x inferInstance

theorem field_le : l.field ≤ ‹MeasurableSpace Ω› := l.meas.comap_le

theorem ac_weighted : l.endpoints w ≪ μ.prod μ := (w.ac.map l.meas).trans l.ac

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem free_law : P.map l.x = density (μ.prod μ) l.free := jointKernel_law l.ac

omit [IsProbabilityMeasure P] in
theorem law : l.endpoints w = density (μ.prod μ) (l.kernel w) :=
  jointKernel_law (l.ac_weighted w)

theorem kernel_eq : l.kernel w =ᵐ[μ.prod μ] fun p => l.free p * l.average w p := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ.prod μ) (w.ac.map l.meas)] with p hp
  unfold kernel free average endpoints jointKernel
  rw [← hp, Pi.mul_apply, ENNReal.toReal_mul, mul_comm]

omit [IsProbabilityMeasure μ] in
theorem average_cond : (l.average w ∘ l.x) =ᵐ[P] P[w.W | l.field] := by
  refine (toReal_rnDeriv_map w.ac l.meas).trans (condExp_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_withDensity P w.meas.ennreal_ofReal, w.nonneg] with ω h₁ h₂
  rw [Weight.weighted, h₁, ENNReal.toReal_ofReal h₂]

theorem lint_change {f : X × X → ℝ} (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (l.free p * f p) ∂μ.prod μ) =
      ∫⁻ ω, ENNReal.ofReal (f (l.x ω)) ∂P := by
  rw [← lintegral_map hf.ennreal_ofReal l.meas, l.free_law, density,
    lintegral_withDensity_eq_lintegral_mul _ l.free_meas.ennreal_ofReal hf.ennreal_ofReal]
  exact lintegral_congr fun p => ENNReal.ofReal_mul (l.free_nn p)

theorem square_identity :
    (∫⁻ p, ENNReal.ofReal ((l.kernel w p - l.kernel v p)^2) ∂μ.prod μ) =
      ∫⁻ ω, ENNReal.ofReal (l.free (l.x ω) *
        (P[w.W - v.W | l.field] ω)^2) ∂P := by
  let f := fun p => l.free p * (l.average w p - l.average v p)^2
  have hf : Measurable f := l.free_meas.mul (((l.avg_meas w).sub (l.avg_meas v)).pow_const _)
  refine Eq.trans ?_ ((l.lint_change hf).trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [l.kernel_eq w, l.kernel_eq v] with p hp hq
    rw [hp,hq,← mul_sub,mul_pow,pow_two (l.free p),mul_assoc]
  · refine lintegral_congr_ae ?_
    filter_upwards [l.average_cond w,l.average_cond v,condExp_sub w.int v.int l.field]
      with ω hw hv he
    simp only [Function.comp_apply] at hw hv
    simp only [f,hw,hv,he,Pi.sub_apply]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
private theorem jensen {g : Ω → ℝ} (hg : Integrable (fun ω => g ω ^ 2) P)
    (hi : Integrable (fun ω => l.free (l.x ω) * g ω ^ 2) P) :
    (fun ω => l.free (l.x ω) * (P[g | l.field] ω)^2) ≤ᵐ[P]
      P[(fun ω => l.free (l.x ω) * g ω ^ 2) | l.field] := by
  have hm : StronglyMeasurable[l.field] (fun ω => l.free (l.x ω)) :=
    (l.free_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hj : (fun ω => (P[g | l.field] ω)^2) ≤ᵐ[P] P[(fun ω => g ω ^ 2) | l.field] := by
    have h₂ : Integrable (fun ω => ‖g ω‖ ^ (2:ℝ)) P := by
      simpa [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hg
    simpa only [Real.rpow_two, Real.norm_eq_abs,sq_abs] using
      (Integrable.norm_condExp_rpow_le (m := l.field) (by norm_num : (1:ℝ) ≤ 2) h₂)
  filter_upwards [hj,condExp_mul_of_stronglyMeasurable_left hm hi hg] with ω hω he
  exact (mul_le_mul_of_nonneg_left hω (l.free_nn _)).trans_eq he.symm

/-- Conditional Jensen, weighted by one remaining copy of the free
endpoint density. This is the squared Hilbert–Schmidt estimate. -/
theorem square_le (hg : Integrable (fun ω => (w.W ω - v.W ω)^2) P)
    (hi : Integrable (fun ω => l.free (l.x ω) * (w.W ω - v.W ω)^2) P) :
    (∫⁻ p, ENNReal.ofReal ((l.kernel w p - l.kernel v p)^2) ∂μ.prod μ) ≤
      ENNReal.ofReal (∫ ω, l.free (l.x ω) * (w.W ω - v.W ω)^2 ∂P) := by
  rw [l.square_identity w v]
  have h := l.jensen (g := w.W - v.W) hg hi
  let k := fun ω => l.free (l.x ω) * (w.W ω - v.W ω)^2
  have hn : 0 ≤ᵐ[P] P[k | l.field] :=
    condExp_nonneg (ae_of_all _ fun ω => mul_nonneg (l.free_nn _) (sq_nonneg _))
  refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (P[k | l.field] ω))
    (h.mono fun _ he => ENNReal.ofReal_le_ofReal he)).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp hn, integral_condExp l.field_le]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem kernel_zero : l.kernel (Weight.zero P) =ᵐ[μ.prod μ] 0 := by
  have h : l.endpoints (Weight.zero P) = 0 := by
    simp [endpoints,Weight.weighted,Weight.zero]
  unfold kernel jointKernel
  rw [h]
  filter_upwards [Measure.rnDeriv_zero (μ.prod μ)] with p hp
  simp [hp]

theorem mem_two (hg : Integrable (fun ω => w.W ω ^ 2) P)
    (hi : Integrable (fun ω => l.free (l.x ω) * w.W ω ^ 2) P) :
    MemLp (l.kernel w) 2 (μ.prod μ) := by
  have hs := l.square_le w (Weight.zero P) (by simpa [Weight.zero] using hg)
    (by simpa [Weight.zero] using hi)
  rw [memLp_two_iff_integrable_sq (l.kernel_meas w).aestronglyMeasurable]
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((l.kernel_meas w).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp ?_
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr_ae ?_) (hs.trans_lt ENNReal.ofReal_lt_top))
  filter_upwards [l.kernel_zero] with p hp
  simp [hp]

end Law
end Ordered.LineOperator
end
