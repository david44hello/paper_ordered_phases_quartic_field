-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleResponseLimit
public import Ordered.Proofs.ScaleResponseBound
public import Ordered.Proofs.ScaleMeanSections

/-! The centered third polynomial converges in mean on the same sample as the lower polynomials and the cutoff norm. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

open Along

def responseCost (d q : ℝ) := Site.slopeCost d q * (1+IncGaussian.K d*q^32)

lemma response_majorant (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : q < t) :
    (∫ z, ‖responseGap G hq n (z,t)‖ ∂F.prob.toMeasure) ≤
      responseCost (Physical.allowance a d) q * TailLog.f t := by
  let B := (G n).mesh.concrete hq
  let c := Physical.allowance a d
  have he := ((G n).mesh.actual hq).equation
  have hs := Site.slope_nonneg B.a.heat.sizes.nonneg hq
  have ht' := Site.tail_nonneg (hq.trans ht.le)
  have hl := B.low_moment he
  have hm : Measurable (fun y => B.heat.size q y ^ 128) := by
    simp_rw [B.heat.size_pow (zero_lt_one.trans_le hq)]
    exact (B.heat.cost_cont q).measurable
  rw [← low_law G F n hq,integral_map (noise_meas G n 0 q).aemeasurable
    hm.aestronglyMeasurable,integrable_map_measure hm.aestronglyMeasurable
      (noise_meas G n 0 q).aemeasurable] at hl
  have h1 : Integrable (fun _ : Sample G => (1:ℝ)) F.prob.toMeasure := integrable_const _
  have hu := (h1.add hl.1).const_mul (Site.slopeCost c q * TailLog.f t)
  have hb (z : Sample G) := Site.response_bound B he ht (noise G n 0 q z)
  have hj : Integrable (fun z => responseGap G hq n (z,t)) F.prob.toMeasure :=
    hu.mono' ((responseGap_meas G hq n).comp measurable_prodMk_right).aestronglyMeasurable
      (ae_of_all _ hb)
  refine (integral_mono hj.norm hu hb).trans ?_
  simp only [Pi.add_apply,integral_const_mul]
  erw [integral_add h1 hl.1,integral_const,probReal_univ,one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hl.2)
    (mul_nonneg hs ht')).trans_eq ?_
  unfold responseCost
  ring

theorem s_limit {P : ℝ → X × X → ℝ} (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q) :
    Mean F.prob.toMeasure (sValue G hq) := by
  have hi : Integrable TailLog.f (volume.restrict (Ioi q)) := (TailLog.bound hq).1
  have hj : Mean (F.prob.toMeasure.prod (volume.restrict (Ioi q))) (responseGap G hq) :=
    joint_mean (responseGap_meas G hq) (hi.const_mul (responseCost (Physical.allowance a d) q))
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => responseGap_mean G F hp hc hq ht)
      (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
        response_majorant G F hq n ht)
  obtain ⟨f,hf,h⟩ := hj
  have hh : Mean F.prob.toMeasure (fun n z => ∫ t in Ioi q, responseGap G hq n (z,t)) :=
    ⟨_,hf.stronglyMeasurable.integral_prod_right'.measurable,h.rows⟩
  exact hh.congr (s_integral G hq)

end Grid

end Ordered.ScaleEvolution
end
