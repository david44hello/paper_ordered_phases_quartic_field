-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceBounds
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Ordered.Proofs.ThermalTraceEntropy

/-! The finite mutual information is the KL divergence of the
actual antipodal law relative to the product of its marginals. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

open InformationTheory
variable {I : Type} [Fintype I] {N m : ℕ}

/-- Mutual information of a pair law, in nats. -/
def information (ρ : Measure (Pair I)) := klDiv ρ (ρ.fst.prod ρ.snd)

namespace Action
variable (D : Action I) (m : ℕ)

def pairLaw : ProbabilityMeasure (Pair I) :=
  ⟨volume.withDensity (fun q => ENNReal.ofReal (D.p m q)),by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (D.p_int m) (ae_of_all _ fun q => (D.p_pos m q).le),
      D.p_prob,ENNReal.ofReal_one]⟩

theorem pairLaw_eq : (D.pairLaw m).toMeasure = (ENNReal.ofReal (D.trace m))⁻¹ • D.raw m := by
  rw [raw,← withDensity_smul _ (D.square_meas m).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun q => ?_)
  simp only [p,ENNReal.ofReal_div_of_pos (D.trace_pos m),Pi.smul_apply,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

def marginalLaw : Measure (Slice I) :=
  volume.withDensity (fun x => ENNReal.ofReal (D.marginal m x))

theorem fst : (D.pairLaw m).toMeasure.fst = D.marginalLaw m := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.fst_apply hs,marginalLaw,withDensity_apply _ hs]
  change ((volume.prod volume).withDensity (fun q => ENNReal.ofReal (D.p m q)))
    (Prod.fst ⁻¹' s) = _
  rw [withDensity_apply _ (measurable_fst hs), ← prod_univ,
    setLIntegral_prod _ (D.p_meas m).ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  apply lintegral_congr
  intro x
  exact (ofReal_integral_eq_lintegral_ofReal (D.p_row m x)
    (ae_of_all _ fun y => (D.p_pos m (x,y)).le)).symm

theorem snd : (D.pairLaw m).toMeasure.snd = D.marginalLaw m := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.snd_apply hs,marginalLaw,withDensity_apply _ hs]
  change ((volume.prod volume).withDensity (fun q => ENNReal.ofReal (D.p m q)))
    (Prod.snd ⁻¹' s) = _
  rw [withDensity_apply _ (measurable_snd hs), ← univ_prod,
    setLIntegral_prod_symm _ (D.p_meas m).ennreal_ofReal.aemeasurable,Measure.restrict_univ]
  apply lintegral_congr
  intro y
  simp_rw [D.p_symm m _ y]
  exact (ofReal_integral_eq_lintegral_ofReal (D.p_row m y)
    (ae_of_all _ fun x => (D.p_pos m (y,x)).le)).symm

def ratio (q : Pair I) := D.p m q / (D.marginal m q.1 * D.marginal m q.2)

theorem ratio_pos (q) : 0 < D.ratio m q :=
  div_pos (D.p_pos _ _) (mul_pos (D.marginal_pos _ _) (D.marginal_pos _ _))

theorem ratio_meas : Measurable (D.ratio m) :=
  (D.p_meas m).div (((D.marginal_meas m).comp measurable_fst).mul
    ((D.marginal_meas m).comp measurable_snd))

def independent := (D.pairLaw m).toMeasure.fst.prod (D.pairLaw m).toMeasure.snd

instance : IsProbabilityMeasure (D.independent m) := by unfold independent; infer_instance

theorem likelihood : (D.pairLaw m).toMeasure =
    (D.independent m).withDensity (fun q => ENNReal.ofReal (D.ratio m q)) := by
  have hm : Measurable (fun q : Pair I =>
      ENNReal.ofReal (D.marginal m q.1) * ENNReal.ofReal (D.marginal m q.2)) :=
    ((D.marginal_meas m).ennreal_ofReal.comp measurable_fst).mul
      ((D.marginal_meas m).ennreal_ofReal.comp measurable_snd)
  rw [independent,D.fst,D.snd,marginalLaw,
    prod_withDensity (D.marginal_meas m).ennreal_ofReal (D.marginal_meas m).ennreal_ofReal,
    ← withDensity_mul _ hm (D.ratio_meas m).ennreal_ofReal]
  change (volume.prod volume).withDensity (fun q => ENNReal.ofReal (D.p m q)) = _
  refine withDensity_congr_ae (ae_of_all _ fun q => ?_)
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (D.marginal_pos m q.1).le,
    ← ENNReal.ofReal_mul (mul_pos (D.marginal_pos m q.1) (D.marginal_pos m q.2)).le,ratio,
    mul_div_cancel₀ _ (mul_pos (D.marginal_pos m q.1) (D.marginal_pos m q.2)).ne']

theorem log_likelihood :
    llr (D.pairLaw m).toMeasure (D.independent m) =ᵐ[(D.pairLaw m).toMeasure] D.logRatio m := by
  have ha : (D.pairLaw m).toMeasure ≪ D.independent m := by
    rw [D.likelihood]
    exact withDensity_absolutelyContinuous _ _
  apply ha.ae_le
  have hr : (D.pairLaw m).toMeasure.rnDeriv (D.independent m) =ᵐ[D.independent m]
      fun q => ENNReal.ofReal (D.ratio m q) := by
    rw [D.likelihood]
    exact Measure.rnDeriv_withDensity _ (D.ratio_meas m).ennreal_ofReal
  filter_upwards [hr] with q hq
  rw [llr,hq,ENNReal.toReal_ofReal (D.ratio_pos _ _).le]
  rfl

theorem information_eq :
    information (D.pairLaw m).toMeasure ≠ ∞ ∧
      (information (D.pairLaw m).toMeasure).toReal = D.info m := by
  change klDiv (D.pairLaw m).toMeasure (D.independent m) ≠ ∞ ∧
    (klDiv (D.pairLaw m).toMeasure (D.independent m)).toReal = _
  have ha : (D.pairLaw m).toMeasure ≪ D.independent m := by
    rw [D.likelihood]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨klDiv_ne_top ha ?_,?_⟩
  · rw [integrable_congr (D.log_likelihood m)]
    change Integrable _ (volume.withDensity (fun q => ENNReal.ofReal (D.p m q)))
    rw [integrable_withDensity_iff_integrable_smul' (D.p_meas m).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (D.p_pos _ _).le,smul_eq_mul]
    exact D.info_int m
  · rw [toReal_klDiv_of_measure_eq ha (by simp),integral_congr_ae (D.log_likelihood m)]
    change (∫ q, D.logRatio m q ∂volume.withDensity (fun q => ENNReal.ofReal (D.p m q))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (D.p_meas m).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (D.p_pos _ _).le,smul_eq_mul,info]

end Action
end Ordered.ThermalTrace
end
