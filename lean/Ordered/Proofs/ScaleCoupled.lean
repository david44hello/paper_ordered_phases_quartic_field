-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMatching
public import Ordered.Proofs.Scale

/-! The normalized trial law of a finite vector of smears at a fixed
smoothing scale. The two discretizations can share a Gaussian realization
without sharing any of the underlying stopped path spaces. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ScaleMatching
open Scale

variable {X Ω : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {γ : Measure Ω} {q : ℝ}

structure Sample (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] where
  M : Ω → ℝ
  V : Ω → ℝ
  Y : Ω → X
  mM : Measurable M
  mV : Measurable V
  mY : Measurable Y

namespace Sample
variable (p : Sample Ω X)

def D (q : ℝ) (ω : Ω) := density q (p.M ω) (p.V ω)
def Z (γ : Measure Ω) (q : ℝ) := partition γ q p.M p.V

omit [BorelSpace X] [NormedAddCommGroup X] in
theorem meas (q : ℝ) : Measurable (p.D q) :=
  (continuous_density q).measurable.comp (p.mM.prodMk p.mV)

omit [BorelSpace X] [NormedAddCommGroup X] in
theorem nonneg (q : ℝ) (ω : Ω) : 0 ≤ p.D q ω :=
  mul_nonneg (cutoff_range _ _).1 (Real.exp_pos _).le

omit [BorelSpace X] [NormedAddCommGroup X] in
theorem integrable (hz : 0 < p.Z γ q) : Integrable (p.D q) γ := by
  by_contra h
  exact hz.ne' (integral_undef h)

def tilt (hz : 0 < p.Z γ q) : ProbabilityMeasure Ω :=
  ⟨γ.withDensity (fun ω => ENNReal.ofReal (p.D q ω / p.Z γ q)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((p.integrable hz).div_const _)
        (ae_of_all _ fun ω => div_nonneg (p.nonneg q ω) hz.le),integral_div]
    exact (congrArg ENNReal.ofReal (div_self hz.ne')).trans ENNReal.ofReal_one⟩

def law (hz : 0 < p.Z γ q) := (p.tilt hz).map p.Y

theorem mean (hz : 0 < p.Z γ q) {f : X → ℝ} (hf : UnitTest f) :
    avg (p.law hz) f = numerator γ q p.M p.V (f ∘ p.Y) / partition γ q p.M p.V := by
  rw [avg,law,ProbabilityMeasure.toMeasure_map,integral_map p.mY.aemeasurable
    hf.lip.continuous.measurable.aestronglyMeasurable]
  change (∫ ω, f (p.Y ω) ∂γ.withDensity
    (fun ω => ENNReal.ofReal (p.D q ω / p.Z γ q))) = _
  rw [integral_withDensity_eq_integral_toReal_smul ((p.meas q).div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), numerator, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (p.nonneg q ω) hz.le), smul_eq_mul, div_mul_eq_mul_div]
    rfl)

end Sample

/-- The only convergence in this input is for the unweighted Gaussian
realization of the norm, centered polynomial and vector of smears. -/
structure Coupling (γ : Measure Ω) (q : ℝ) (w : Sample Ω X) where
  b : ℝ
  c : ℝ
  small : 16 ^ 128 * c / q < 1
  sample : ℕ → Sample Ω X
  input : ∀ j, CoupledInput γ q b c (sample j).M (sample j).V
  norm : TendstoInMeasure γ (fun j => (sample j).M) atTop w.M
  centered : TendstoInMeasure γ (fun j => (sample j).V) atTop w.V
  smears : TendstoInMeasure γ (fun j => (sample j).Y) atTop w.Y

namespace Coupling
variable [IsProbabilityMeasure γ] {w : Sample Ω X}
  (u : Coupling γ q w)

omit [BorelSpace X] [IsProbabilityMeasure γ] in
theorem test {f : X → ℝ} (hf : UnitTest f) :
    TendstoInMeasure γ (fun j => f ∘ (u.sample j).Y) atTop (f ∘ w.Y) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendstoInMeasure_iff_dist.mp u.smears) ε hε) (fun _ => bot_le) ?_
  intro j
  apply measure_mono
  intro ω h
  change ε ≤ dist (f ((u.sample j).Y ω)) (f (w.Y ω)) at h
  rw [Real.dist_eq] at h
  exact h.trans (hf.2 _ _)

omit [BorelSpace X] in
theorem positive (hq : 1 ≤ q) (j : ℕ) : 0 < (u.sample j).Z γ q :=
  (mul_pos (Real.exp_pos _) (sub_pos.mpr u.small)).trans_le ((u.input j).partition_lower hq)

include u in
omit [BorelSpace X] in
theorem limit_pos (hq : 1 ≤ q) : 0 < w.Z γ q :=
  (centered_log_tendsto hq u.small u.input u.norm u.centered).1

theorem law_limit (hq : 1 ≤ q) :
    Tendsto (fun j => (u.sample j).law (u.positive hq j)) atTop (𝓝 (w.law (u.limit_pos hq))) := by
  apply weak_of_tests
  intro f hf
  simp_rw [Sample.mean _ _ hf]
  exact normalized_test_tendsto hq u.small u.input u.norm u.centered (u.test hf)
    (fun j => hf.lip.continuous.measurable.comp (u.sample j).mY)
    (fun j ω => by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hf.1 _).1]
      exact (hf.1 _).2)

end Coupling

end Ordered.ScaleMatching
end
