-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeProbe

/-! The normalized labels give the original first-arc integral. Reassociate
before using Fubini so that the latitude sum is inside the time integral. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter Real
open scoped Topology
namespace Ordered.Latitude
open Pressure RingModes

variable {n : ℕ} {R b : ℝ}

theorem uniform_integral (hb : 0 < b) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ s, g s.val ∂uniform b) = (1/b) * ∫ s in Icc 0 b, g s := by
  rw [← integral_map measurable_subtypeVal.aemeasurable hg.aestronglyMeasurable,
    uniform_map,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]

theorem unroll (P : Model n R b) (F : Labels n b → ℝ) (hf : Integrable F P.labels) :
    (∫ x, F x ∂P.labels) =
      ∫ t, ∑ i, P.ringProb.real {i} * ∫ s, F (i,t,s) ∂uniform (2*π) ∂uniform b := by
  let _ := uniform_prob P.period
  let _ := uniform_prob (by positivity : 0 < 2*π)
  let e := measurePreserving_prodAssoc P.ringProb (uniform b) (uniform (2*π))
  have h := e.integrable_comp_of_integrable hf
  unfold Model.labels
  rw [← e.integral_comp' F]
  erw [integral_prod _ h,integral_prod_symm _ h.integral_prod_left]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  rfl

namespace Regular
variable (D : Regular n) {v : E} (a : Motion.Axes v) (c : E) (f : Test)
    (P : Model n R (Collars.period R)) (Z : Cells.Values n)

def weighted (z : Labels n (Collars.period R)) :=
  D.sample a c f P z * Z z.1 z.2.1 z.2.2

def integralAt (i : Fin n) (t : ℝ) :=
  ∫ θ in (0:ℝ)..2*π, D.ringTest a c R f i t θ * Z i t θ

variable (hm : ∀ i, Measurable (Function.uncurry (Z i)))
include hm

theorem longitude (t : Ico (0:ℝ) (Collars.period R)) (i : Fin n) (ht : t.val ∈ Ioo 0 (halfTime R)) :
    P.ringProb.real {i} * (∫ s, D.weighted a c f P Z (i,t,s) ∂uniform (2*π)) =
      Collars.period R * D.integralAt (R := R) a c f Z i t := by
  have hπ : 0 < 2*π := by positivity
  have hi : 0 < P.ringProb.real {i} := by
    rw [P.ring_value]
    have hr := P.pos
    exact div_pos (Charts.Latitude.weight_pos hr i) (by positivity)
  let g := fun θ => D.ringTest a c R f i t θ * Z i t θ
  have hg : Measurable g :=
    ((D.test_meas a c f R i).comp (measurable_const.prodMk measurable_id)).mul
      ((hm i).comp (measurable_const.prodMk measurable_id))
  have he (s : Ico (0:ℝ) (2*π)) : D.weighted a c f P Z (i,t,s) = scale P i * g s.val := by
    unfold weighted sample localValue
    dsimp only
    rw [indicator_of_mem ht,mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,uniform_integral hπ g hg,integralAt,
    intervalIntegral.integral_of_le hπ.le,restrict_Ioc_eq_restrict_Icc]
  unfold scale g
  field_simp

theorem level (hi : Integrable (D.weighted a c f P Z) P.labels) :
    (∫ z, D.weighted a c f P Z z ∂P.labels) = D.toCells.level a c R f Z := by
  let A := Ioo (0:ℝ) (halfTime R)
  let g := A.indicator (fun t => ∑ i, D.integralAt (R := R) a c f Z i t)
  have hg : Measurable g := by
    refine Measurable.indicator (Finset.measurable_fun_sum _ fun i _ => ?_) measurableSet_Ioo
    have ht := ((D.test_meas a c f R i).mul (hm i)).stronglyMeasurable
    unfold integralAt
    simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π by positivity)]
    exact ht.integral_prod_right'.measurable
  have he (t : Ico (0:ℝ) (Collars.period R)) :
      (∑ i, P.ringProb.real {i} * ∫ s, D.weighted a c f P Z (i,t,s) ∂uniform (2*π)) =
      Collars.period R * g t.val := by
    by_cases h : t.val ∈ A
    · unfold g
      rw [indicator_of_mem h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => D.longitude a c f P Z hm t i h
    unfold A at h
    simp [g,A,h,weighted,sample,localValue]
  have hr := P.period
  have hs : A ⊆ Icc (0:ℝ) (Collars.period R) :=
    fun _ hx => ⟨hx.1.le,hx.2.le.trans (by unfold Collars.period; linarith [halfTime_pos P.pos])⟩
  rw [unroll P _ hi]
  simp_rw [he]
  rw [integral_const_mul,uniform_integral hr g hg,← mul_assoc,mul_one_div_cancel hr.ne',one_mul]
  unfold g
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hs]
  rfl

end Regular
end Ordered.Latitude
end
