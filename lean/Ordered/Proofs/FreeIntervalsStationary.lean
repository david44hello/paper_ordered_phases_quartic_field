-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsBrownian
public import Mathlib.Probability.Independence.InfinitePi

/-! §22. The free slice is a countable product of standard normals.
Identify the actual Gaussian pair of slices by pulling back to the Brownian law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

/-- Push a Gaussian process down through a measurable realization. -/
theorem gaussian_map {Z T : Type} [MeasurableSpace Z] {Y : T → Z → ℝ}
    (hY : ∀ i, Measurable (Y i)) {f : Path → Z} (hf : Measurable f)
    (hg : IsGaussianProcess (fun i => Y i ∘ f) law) :
    IsGaussianProcess Y (law.map f) := by
  constructor
  intro I
  have hm : Measurable (fun z => I.restrict (Y · z)) :=
    Measurable.of_eval fun _ => hY _
  refine ⟨hm.aemeasurable,?_⟩
  rw [Measure.map_map hm hf]
  exact (hg.hasGaussianLaw I).isGaussian_map

theorem standard {Z : Type} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q]
    {Y : ℕ → Z → ℝ} (hY : ∀ i, Measurable (Y i))
    (hg : IsGaussianProcess Y Q) (he : ∀ i, (∫ x, Y i x ∂Q) = 0)
    (hc : ∀ i j, covariance (Y i) (Y j) Q = if i = j then 1 else 0) :
    MeasurePreserving (fun x i => Y i x) Q μ := by
  have hind : iIndepFun Y Q := by
    refine iIndepFun_iff_finset.mpr fun I => ?_
    have hh : HasGaussianLaw (fun z i => I.restrict Y i z) Q := hg.hasGaussianLaw I
    apply hh.iIndepFun_of_covariance_eq_zero
    intro i j hij
    change covariance (Y i.val) (Y j.val) Q = 0
    rw [hc,ite_eq_right (fun h => hij (Subtype.ext h))]
  have hmap (i : ℕ) : Q.map (Y i) = gaussianReal 0 1 := by
    have hi := hg.hasGaussianLaw_eval i
    rw [hi.map_eq_gaussianReal,he,← covariance_self hi.aemeasurable,hc]
    simp
  refine ⟨Measurable.of_eval hY,?_⟩
  rw [hind.map_fun_eq_infinitePi_map hY]
  simp only [hmap,μ]

variable (R : Rate)

theorem stationary (t : ℝ) : MeasurePreserving (x R t) law μ := by
  refine standard (meas R t) ((gaussian R).comp_right (fun i => (t,i))) (mean R t) ?_
  intro i j
  simpa using! cov R t t i j

def eval (i : ℕ) (s : State) := s i
theorem eval_meas (i : ℕ) : Measurable (eval i) := measurable_pi_apply i

theorem eval_generates :
    (⨆ i, MeasurableSpace.comap (eval i) inferInstance) =
      (inferInstance : MeasurableSpace State) := rfl

def pair (d : ℝ) (ω : Path) := (x R 0 ω,x R d ω)
theorem pair_meas (d : ℝ) : Measurable (pair R d) :=
  (x_meas R 0).prodMk (x_meas R d)

theorem pair_gaussian (d : ℝ) :
    IsGaussianProcess (Sum.elim (fun i => eval i ∘ Prod.fst) (fun i => eval i ∘ Prod.snd))
      (law.map (pair R d)) := by
  refine gaussian_map ?_ (pair_meas R d) ?_
  · rintro (i|i)
    · exact (eval_meas i).comp measurable_fst
    · exact (eval_meas i).comp measurable_snd
  let f : ℕ ⊕ ℕ → ℝ × ℕ := Sum.elim (fun i => (0,i)) (fun i => (d,i))
  exact ((gaussian R).comp_right f).congr (by rintro (i|i) <;> exact EventuallyEq.rfl)

theorem modes {d : ℝ} (hd : 0 < d) :
    LineOperator.Oscillator.Modes (law.map (pair R d))
      (fun i => eval i ∘ Prod.fst) (fun i => eval i ∘ Prod.snd)
      (fun i => Real.exp (-d * R.ω i)) := by
  have hm₁ (i : ℕ) : AEStronglyMeasurable (eval i ∘ Prod.fst) (law.map (pair R d)) :=
    ((eval_meas i).comp measurable_fst).aestronglyMeasurable
  have hm₂ (i : ℕ) : AEStronglyMeasurable (eval i ∘ Prod.snd) (law.map (pair R d)) :=
    ((eval_meas i).comp measurable_snd).aestronglyMeasurable
  have hm := (pair_meas R d).aemeasurable (μ := law)
  refine ⟨pair_gaussian R _,fun i => ?_,fun i => ?_,fun i j => ?_,fun i j => ?_,
    fun i j => ?_⟩
  · rw [integral_map hm (hm₁ i)]
    exact mean R _ _
  · rw [integral_map hm (hm₂ i)]
    exact mean R _ _
  · rw [covariance_map (hm₁ i) (hm₁ j) hm]
    simpa using! cov R 0 0 i j
  · rw [covariance_map (hm₂ i) (hm₂ j) hm]
    simpa using! cov R d d i j
  · rw [covariance_map (hm₁ i) (hm₂ j) hm]
    simpa only [sub_zero,abs_of_pos hd] using! cov R 0 d i j

end OU

end Ordered.MeridianApprox.FreeIntervals
end
