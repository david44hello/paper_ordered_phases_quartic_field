-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesNoise
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Ordered.Proofs.LongitudeGaussian
public import Ordered.Proofs.RingModesOscillator

/-!
# A concrete source for the scalar oscillators
Start with Mathlib's
Gaussian projective family. The evaluation map in the product sigma
algebra needs a jointly measurable version. Use dyadic lower samples,
with summable squared errors at every fixed time.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Longitude Real MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Finset Filter
open scoped NNReal ENNReal Topology

namespace Noise

abbrev Path := ℝ≥0 → ℝ

def law : Measure Path :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem original : IsPreBrownianReal (fun t (x : Path) => x t) law where
  hasLaw I := ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

def tick (n j : ℕ) : ℝ≥0 := ⟨(j : ℝ) / 2^n, by positivity⟩
def lower (n : ℕ) (t : ℝ) := tick n ⌊t*2^n⌋₊

theorem lower_error (n : ℕ) (t : ℝ≥0) :
    (nnDist (lower n t) t : ℝ) ≤ (1/2:ℝ)^n := by
  change dist ((⌊(t:ℝ)*2^n⌋₊:ℝ) / 2^n) (t:ℝ) ≤ _
  rw [Real.dist_eq, div_pow, one_pow, abs_le]
  have hp : 0 < (2:ℝ)^n := by positivity
  have hn := Nat.floor_le (show 0 ≤ (t:ℝ)*2^n by positivity)
  have hh := Nat.lt_floor_add_one ((t:ℝ)*2^n)
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    field_simp
    rw [mul_comm (t:ℝ)] at hh
    linarith
  · have he := (div_le_iff₀ hp).mpr hn
    exact (sub_nonpos.mpr he).trans (by positivity)

def approx (n : ℕ) (p : Path × ℝ) := p.1 (lower n p.2)

theorem measurable_approx (n : ℕ) : Measurable (approx n) := by
  let f := fun p : Path × ℕ => p.1 (tick n p.2)
  have h : Measurable f := measurable_from_prod_countable_left fun j => measurable_pi_apply (tick n j)
  have hm : Measurable (fun p : Path × ℝ => (p.1,⌊p.2*2^n⌋₊)) := by fun_prop
  exact h.comp hm

def version (x : Path) (t : ℝ) := limUnder atTop (fun n => approx n (x,t))

theorem joint : Measurable (Function.uncurry version) :=
  (StronglyMeasurable.limUnder (f := approx) (l := atTop)
    (fun i => (measurable_approx i).stronglyMeasurable)).measurable

theorem at_time (t : ℝ≥0) : (fun x : Path => x t) =ᵐ[law] (fun x => version x t) := by
  let D (n : ℕ) (x : Path) := (x (lower n t) - x t)^2
  have hi (n : ℕ) : Integrable (D n) law ∧ (∫ x, D n x ∂law) ≤ (1/2:ℝ)^n := by
    have h := gaussian_moment (original.hasLaw_sub (lower n t) t) 2
    refine ⟨h.integrable,h.value.trans_le ?_⟩
    simpa [gaussMoment] using! lower_error n t
  have hd (n : ℕ) : Measurable (D n) := by unfold D; fun_prop
  have hlim : (∫⁻ x, ∑' n, ENNReal.ofReal (D n x) ∂law) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hd n).ennreal_ofReal.aemeasurable)]
    refine ne_top_of_le_ne_top summable_geometric_two.tsum_ofReal_ne_top
      (tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hi n).2
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    (fun n => (hd n).ennreal_ofReal.aemeasurable)) hlim] with x hx
  have hs : Summable (fun n => D n x) := by
    have h := ENNReal.summable_toReal hx.ne
    simpa only [D, ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have h : Tendsto (fun n => approx n (x,t)) atTop (𝓝 (x t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [D, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.dist_eq] using!
      hs.tendsto_atTop_zero.sqrt
  exact h.limUnder_eq.symm

theorem pre : IsPreBrownianReal (fun t : ℝ≥0 => fun x => version x t) law :=
  original.congr at_time

def brownian : Oscillator.Brownian where
  Ω := Path
  μ := law
  W := version
  joint := joint
  law := by
    intro I inst s hs a
    let t (i : I) : ℝ≥0 := ⟨s i,hs i⟩
    let Y (i : I) (x : Path) := a i * version x (s i)
    have hY : IsGaussianProcess Y law := (pre.isGaussianProcess.comp_right t).smul a
    have hsum : HasGaussianLaw (∑ i, Y i) law := hY.hasGaussianLaw_sum
    have he : ∫ x, (∑ i, Y i) x ∂law = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => (hY.hasGaussianLaw_eval i).integrable)]
      apply Finset.sum_eq_zero
      intro i _
      change ∫ x, a i * version x (t i) ∂law = _
      rw [integral_const_mul, pre.integral_eval (t i),mul_zero]
    refine ⟨(ProbabilityTheory.variance (∑ i, Y i) law).toNNReal, ?_, ?_⟩
    · rw [Real.coe_toNNReal _ (variance_nonneg _ _), ← covariance_self hsum.aemeasurable,
        covariance_sum_sum (fun i => (hY.hasGaussianLaw_eval i).memLp_two)
          (fun i => (hY.hasGaussianLaw_eval i).memLp_two)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      change covariance (fun x => a i * version x (t i))
        (fun x => a j * version x (t j)) law = _
      rw [covariance_const_mul_left,covariance_const_mul_right,pre.covariance_fun_eval,
        ← mul_assoc]
      rfl
    · have hl : HasLaw (∑ i, Y i) (gaussianReal 0 (ProbabilityTheory.variance (∑ i, Y i) law).toNNReal) law :=
        ⟨hsum.aemeasurable, by rw [hsum.map_eq_gaussianReal,he]⟩
      have eq : (fun z => ∑ i, a i * version z (s i)) = (∑ i, Y i) := by
        funext z; simp only [Y,Finset.sum_apply]
      rw [eq]
      exact hl

end Noise

end Ordered.RingModes
