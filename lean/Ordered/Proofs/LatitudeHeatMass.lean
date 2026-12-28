-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatCells
public import Mathlib.Algebra.Order.Star.Real

/-!
# Actual coordinate measures and density ratios
Compute spherical
cell masses exactly. The only change of density is in the time variable.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Ordered.Charts

namespace AxisCells

def weighted (T : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.withDensity (fun x => ENNReal.ofReal (f x))).restrict (Ico 0 T)

variable {T : ℝ} {f : ℝ → ℝ}

lemma int_on (hf : Continuous f) (S : Set ℝ) (T : ℝ) :
    IntegrableOn f (S ∩ Ico 0 T) :=
  hf.integrableOn_Icc.mono_set (inter_subset_right.trans Ico_subset_Icc_self)

lemma weighted_finite (hf : Continuous f) (T : ℝ) : IsFiniteMeasure (weighted T f) := by
  constructor
  rw [weighted, Measure.restrict_apply_univ, withDensity_apply _ measurableSet_Ico]
  have hi : IntegrableOn f (Ico 0 T) := hf.integrableOn_Icc.mono_set Ico_subset_Icc_self
  exact (lintegral_ofReal_le_lintegral_eNorm f).trans_lt hi.2

lemma weighted_mass (hf : Continuous f) (hn : ∀ x ∈ Ico 0 T, 0 ≤ f x)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (weighted T f).real S = ∫ x in S ∩ Ico 0 T, f x := by
  have hp : 0 ≤ᵐ[volume.restrict (S ∩ Ico 0 T)] f :=
    (ae_restrict_mem (hS.inter measurableSet_Ico)).mono fun x hx => hn x hx.2
  rw [measureReal_def, weighted, Measure.restrict_apply hS,
    withDensity_apply _ (hS.inter measurableSet_Ico),
    ← ofReal_integral_eq_lintegral_ofReal (int_on hf S T) hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

theorem uniform_mass (hT : 0 < T) {N : ℕ} [NeZero N] (j : ZMod N) :
    (weighted T (fun _ => 1)).real {x | tick T N x = j} = T/N := by
  rw [weighted_mass continuous_const (fun _ _ => zero_le_one) (tick_measurable _ _ _),
    setIntegral_const, smul_eq_mul, mul_one, tick_length hT j]

def mass (T : ℝ) (f : ℝ → ℝ) {N : ℕ} [NeZero N] (j : ZMod N) :=
  (weighted T f).real {x | tick T N x = j}

def ratio (T : ℝ) (f : ℝ → ℝ) {N : ℕ} [NeZero N] (j : ZMod N) :=
  (T/N * f (j.val * (T/N))) / mass T f j

variable {N : ℕ} [NeZero N]

theorem mass_bounds {B : ℝ} (hT : 0 < T) (hf : Continuous f) (hb : ∀ x, 1 ≤ f x ∧ f x ≤ B)
    (j : ZMod N) : T/N ≤ mass T f j ∧ mass T f j ≤ T/N * B := by
  let S := {x | tick T N x = j}
  have hS := tick_measurable T N j
  have hm : MeasurableSet (S ∩ Ico 0 T) := hS.inter measurableSet_Ico
  have he (a : ℝ) : (∫ _ in S ∩ Ico 0 T, a) = T/N * a := by
    rw [setIntegral_const, smul_eq_mul, show volume.real (S ∩ Ico 0 T) = T/N from tick_length hT j]
  rw [mass, weighted_mass hf (fun x _ => zero_le_one.trans (hb x).1) hS]
  constructor
  · calc
      _ = ∫ _ in S ∩ Ico 0 T, (1 : ℝ) := by rw [he, mul_one]
      _ ≤ _ := setIntegral_mono_on (int_on continuous_const S T) (int_on hf S T)
        hm (fun x _ => (hb x).1)
  · rw [← he B]
    exact setIntegral_mono_on (int_on hf S T) (int_on continuous_const S T)
      hm (fun x _ => (hb x).2)

theorem ratio_bounds {B : ℝ} (hT : 0 < T) (hf : Continuous f) (hb : ∀ x, 1 ≤ f x ∧ f x ≤ B)
    (j : ZMod N) : 1 ≤ B * ratio T f j ∧ ratio T f j ≤ B := by
  obtain ⟨h1,h2⟩ := mass_bounds hT hf hb j
  have hp := (step hT N).1
  have hpos := hp.trans_le h1
  have hB := zero_le_one.trans ((hb 0).1.trans (hb 0).2)
  obtain ⟨h₁,h₂⟩ := hb (j.val * (T/N))
  have hv := le_mul_of_one_le_right hp.le h₁
  constructor
  · rw [ratio, ← mul_div_assoc, one_le_div hpos]
    exact h2.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hv hB))
  · rw [ratio, div_le_iff₀ hpos, mul_comm B]
    exact mul_le_mul h1 h₂ (zero_le_one.trans h₁) hpos.le

theorem ratio_mass {B : ℝ} (hT : 0 < T) (hf : Continuous f) (hb : ∀ x, 1 ≤ f x ∧ f x ≤ B)
    (j : ZMod N) : ratio T f j * mass T f j = T/N * f (j.val * (T/N)) :=
  div_mul_cancel₀ _ (((step hT N).1.trans_le (mass_bounds hT hf hb j).1).ne')

/-- Uniform convergence across all the centers, including the cell
containing the time seam. -/
theorem ratio_limit {B : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hb : ∀ x, 1 ≤ f x ∧ f x ≤ B) (hp : Function.Periodic f T)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (_ : NeZero n) (j : ZMod n), |ratio T f j - 1| < η := by
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.continuousOn)
    (η/2) (half_pos hη)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hδ)]
    with n hn
  intro hn' j
  let a := f (j.val * (T/n))
  let S := {x | tick T n x = j}
  have hs : MeasurableSet S := tick_measurable _ _ _
  have hm := mass_bounds hT hf hb j
  have h0 := (step hT n).1
  have h1 := h0.trans_le hm.1
  have he : ‖∫ x in S ∩ Ico 0 T, a - f x‖ ≤ (η/2) * volume.real (S ∩ Ico 0 T) := by
    apply norm_setIntegral_le_of_norm_le_const
      ((measure_mono inter_subset_right).trans_lt (measure_Ico_lt_top (μ := volume)))
    intro x hx
    obtain ⟨t,ht,hxt,he⟩ := nearest hT n hx.2 f hp
    have hj : tick T n x = j := hx.1
    rw [hj] at he
    change ‖f (j.val * (T/n)) - f x‖ ≤ _
    rw [← he, ← dist_eq_norm]
    exact (hc t ht x ⟨hx.2.1,hx.2.2.le⟩ (by rw [Real.dist_eq, abs_sub_comm]; linarith)).le
  have hmass : mass T f j = ∫ x in S ∩ Ico 0 T, f x :=
    weighted_mass hf (fun x _ => zero_le_one.trans (hb x).1) hs
  rw [integral_sub (int_on (f := fun _ => a) continuous_const S T) (int_on hf S T),
    setIntegral_const, smul_eq_mul, ← hmass, show volume.real (S ∩ Ico 0 T) = T/n from
      tick_length hT j, Real.norm_eq_abs] at he
  change |T/n * a / mass T f j - 1| < η
  rw [div_sub_one h1.ne', abs_div, abs_of_pos h1, div_lt_iff₀ h1]
  exact he.trans_lt ((mul_le_mul_of_nonneg_left hm.1 (half_pos hη).le).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hη) h1))

end AxisCells

end Ordered.Charts
