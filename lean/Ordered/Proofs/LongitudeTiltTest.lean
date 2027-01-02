-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Longitude
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Insert a bounded observable in the Gibbs integral at fixed ring count.
The same summable majorant works with the observable norm as a factor. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real
open scoped Topology ENNReal
namespace Ordered.Longitude.Interaction

variable {X : Interaction} {C A : ℝ}

def tilted (X : Interaction) (h : 0 < X.weight) : ProbabilityMeasure X.Ω :=
  ⟨X.μ.withDensity (fun z => ENNReal.ofReal (exp (-X.V z) / X.weight)),by
    have hi : Integrable (fun z => exp (-X.V z)) X.μ := by
      by_contra hn
      exact h.ne' (integral_undef hn)
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (ae_of_all _ fun z => div_nonneg (exp_pos _).le h.le),integral_div]
    exact (congrArg ENNReal.ofReal (div_self h.ne')).trans ENNReal.ofReal_one⟩

theorem tilt_mean (h : 0 < X.weight) (f : X.Ω → ℝ) :
    (∫ z, f z ∂(X.tilted h).toMeasure) =
      (∫ z, exp (-X.V z) * f z ∂X.μ) / X.weight := by
  change (∫ z, f z ∂X.μ.withDensity (fun z => ENNReal.ofReal (exp (-X.V z) / X.weight))) = _
  have hm : Measurable (fun z => ENNReal.ofReal (exp (-X.V z) / X.weight)) :=
    ((X.measurable.neg.exp.div_const _).ennreal_ofReal)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_div]
  exact integral_congr_ae (ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le h.le),smul_eq_mul,div_mul_eq_mul_div])

theorem layer_cont (C : ℝ) (n : ℕ) : Continuous (layer C n) := by
  cases n
  · exact clip_continuous _
  · exact (clip_continuous _).sub (clip_continuous _)

theorem layer_le (C : ℝ) (n : ℕ) (x : ℝ) : layer C n x ≤ exp (level C n) := by
  cases n with
  | zero => simpa [layer,level] using clip_le 0 x
  | succ n =>
    exact (sub_le_self _ (show 0 ≤ clip (level C n) x from (exp_pos _).le)).trans (clip_le _ _)

variable (h : X.Control C) {f : X.Ω → ℝ} (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ A)
include h hm hb

theorem weighted_layer (n : ℕ) :
    Integrable (fun z => layer C n (X.V z) * f z) X.μ ∧
      (∫ z, ‖layer C n (X.V z) * f z‖ ∂X.μ) ≤ A * majorant C n := by
  obtain ⟨z,hz⟩ := (ae_of_all X.μ hb).exists
  have hx : 0 ≤ A := (norm_nonneg _).trans hz
  have he := (X.layer_integrable C n).const_mul A
  have hp (z) : ‖layer C n (X.V z) * f z‖ ≤ A * layer C n (X.V z) := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (layer_nonneg h.pos _ _),mul_comm A]
    exact mul_le_mul_of_nonneg_left (hb z) (layer_nonneg h.pos _ _)
  have hi := he.mono' (((layer_cont C n).measurable.comp X.measurable).mul hm).aestronglyMeasurable
    (ae_of_all _ hp)
  refine ⟨hi,(integral_mono hi.norm he hp).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.layer_bound n) hx

theorem weighted_sum :
    HasSum (fun n => ∫ z, layer C n (X.V z) * f z ∂X.μ) (∫ z, exp (-X.V z) * f z ∂X.μ) := by
  have hs : Summable (fun n => ∫ z, ‖layer C n (X.V z) * f z‖ ∂X.μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (weighted_layer h hm hb n).2) ((majorant_summable h.pos).mul_left A)
  have ht := hasSum_integral_of_summable_integral_norm
    (fun n => (weighted_layer h hm hb n).1) hs
  have he (z) : (∑' n, layer C n (X.V z) * f z) = exp (-X.V z) * f z :=
    ((layer_sum h.pos _).mul_right (f z)).tsum_eq
  simp_rw [he] at ht
  exact ht

end Ordered.Longitude.Interaction
end
