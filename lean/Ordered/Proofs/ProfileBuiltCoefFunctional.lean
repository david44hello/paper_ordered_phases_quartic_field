-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefDriven

/-! The averages along a driven process as linear functionals for all times, with their limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
  {Ω : Type} [MeasurableSpace Ω]

structure Functional (M : Modes E I) (P : Measure Ω) (Z : ℝ → Ω → E) (γ : ℝ → Ω → I → ℝ) where
  X : ℝ → Alg E I →ₗ[ℝ] ℝ
  force : ℝ → Alg E I →ₗ[ℝ] ℝ
  last : Alg E I →ₗ[ℝ] ℝ
  value : ∀ t ≥ 1, ∀ f, X t f = Driven.mean₀ M P Z t f.1
  velocity : ∀ t ≥ 1, ∀ f, force t f = Driven.force₀ M P Z γ t f.1
  deriv : ∀ f t, 1 ≤ t → HasDerivAt (fun s => X s f) (X t (drive M f) - force t f) t
  limit : ∀ f, Tendsto (fun t => X t f) atTop (𝓝 (last (terminal f)))
  integrable : ∀ f, IntegrableOn (fun t => X t (drive M f) - force t f) (Ioi 1)

namespace Driven
variable {M : Modes E I} {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ → Ω → E}
  {γ : ℝ → Ω → I → ℝ} (h : Driven M P Z γ)

omit [IsProbabilityMeasure P] in
theorem slope_smul (c : ℝ) {f : Params E I → ℝ} (hf : Test f) (t : ℝ) :
    slope M P Z γ t (fun a => c * f a) = c * slope M P Z γ t f := by
  unfold slope
  have he : (fun a => ∑ i, driveTerm M (fun a => c * f a) a i) =
      fun a => c * ∑ i, driveTerm M f a i := by
    funext a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => driveTerm_smul M hf c a i
  rw [he,force_smul c hf,mean_smul]
  ring

include h in
/-- The average at time t, continued linearly to t < 1. -/
def average (t : ℝ) : Alg E I →ₗ[ℝ] ℝ where
  toFun f := mean₀ M P Z (max t 1) f.1 + min (t-1) 0 * slope M P Z γ 1 f.1
  map_add' f g := by
    change mean₀ M P Z (max t 1) (fun a => f.1 a + g.1 a) +
      min (t-1) 0 * slope M P Z γ 1 (fun a => f.1 a + g.1 a) = _
    rw [h.mean_add f.2 g.2 (le_max_right _ _),h.slope_add f.2 g.2 le_rfl]
    ring
  map_smul' c f := by
    change mean₀ M P Z (max t 1) (fun a => c * f.1 a) +
      min (t-1) 0 * slope M P Z γ 1 (fun a => c * f.1 a) = c * _
    rw [mean_smul,slope_smul c f.2]
    ring

include h in
def drift (t : ℝ) : Alg E I →ₗ[ℝ] ℝ where
  toFun f := force₀ M P Z γ (max t 1) f.1
  map_add' f g := h.force_add f.2 g.2 (le_max_right _ _)
  map_smul' c f := force_smul c f.2 _

theorem average_eq {t : ℝ} (ht : 1 ≤ t) (f : Alg E I) :
    h.average t f = mean₀ M P Z t f.1 := by
  change mean₀ M P Z (max t 1) f.1 + min (t-1) 0 * slope M P Z γ 1 f.1 = _
  rw [max_eq_left ht,min_eq_right (sub_nonneg.mpr ht)]
  ring

theorem drift_eq {t : ℝ} (ht : 1 ≤ t) (f : Alg E I) :
    h.drift t f = force₀ M P Z γ t f.1 := by
  change force₀ M P Z γ (max t 1) f.1 = _
  rw [max_eq_left ht]

theorem slope_eq {t : ℝ} (ht : 1 ≤ t) (f : Alg E I) :
    h.average t (drive M f) - h.drift t f = slope M P Z γ t f.1 := by
  rw [h.average_eq ht,h.drift_eq ht]
  rfl

theorem average_deriv (f : Alg E I) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun s => h.average s f) (h.average t (drive M f) - h.drift t f) t := by
  rw [h.slope_eq ht]
  exact extend_deriv (g := fun s => mean₀ M P Z s f.1) (d := fun t => slope M P Z γ t f.1)
    (fun s hs => h.slope_deriv f.2 hs) ht

theorem average_int (f : Alg E I) :
    IntegrableOn (fun t => h.average t (drive M f) - h.drift t f) (Ioi 1) := by
  obtain ⟨c,hc⟩ := h.slope_bound f.2
  have hi : IntegrableOn (fun t : ℝ => c * t^(-3/2:ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul c
  have hm : AEStronglyMeasurable (fun t => h.average t (drive M f) - h.drift t f)
      (volume.restrict (Ioi 1)) := by
    refine (aestronglyMeasurable_deriv (fun s => h.average s f) _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h.average_deriv f (le_of_lt ht)).deriv
  refine hi.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [h.slope_eq (le_of_lt ht)]
  exact hc t (le_of_lt ht)

theorem average_limit (f : Alg E I) : ∃ l, Tendsto (fun t => h.average t f) atTop (𝓝 l) :=
  ⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun _ ht => h.average_deriv f (le_of_lt ht)) (h.average_int f)⟩

def last : Alg E I →ₗ[ℝ] ℝ where
  toFun f := (h.average_limit f).choose
  map_add' f g := by
    refine tendsto_nhds_unique (h.average_limit (f+g)).choose_spec ?_
    simp only [map_add]
    exact (h.average_limit f).choose_spec.add (h.average_limit g).choose_spec
  map_smul' c f := by
    refine tendsto_nhds_unique (h.average_limit (c • f)).choose_spec ?_
    simp only [map_smul]
    exact (h.average_limit f).choose_spec.const_smul c

theorem last_limit (f : Alg E I) :
    Tendsto (fun t => h.average t f) atTop (𝓝 (h.last (terminal f))) := by
  have h₁ : Tendsto (fun t => h.average t (terminal f)) atTop (𝓝 (h.last (terminal f))) :=
    (h.average_limit (terminal f)).choose_spec
  have h₂ := (h.last_split (split_params f.2)).add h₁
  rw [zero_add] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [h.average_eq ht,h.average_eq ht]
  exact sub_add_cancel _ _

def functional : Functional M P Z γ where
  X := h.average
  force := h.drift
  last := h.last
  value _ ht f := h.average_eq ht f
  velocity _ ht f := h.drift_eq ht f
  deriv f _ ht := h.average_deriv f ht
  limit := h.last_limit
  integrable := h.average_int

end Driven
end Ordered.Profile.Built.Coef
end
