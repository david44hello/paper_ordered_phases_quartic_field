-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Latitude
public import Ordered.Proofs.RingModesObservations
public import Ordered.Proofs.ProfileRingPeriod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! The first-copy physical smear on a fixed ring model. The latitude
measure enters inside the smear. Time, longitude and the ring probability
are undone in the multiplicative factor. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter Real
open scoped Topology
namespace Ordered.Latitude
open Pressure RingModes

variable {n : ℕ} {v : E} {R : ℝ}

structure Regular (n : ℕ) extends Cells n where
  measurable : Measurable meridian
  finite : ∀ i, IsFiniteMeasure (cell i)

namespace Regular
variable (D : Regular n) (a : Motion.Axes v) (c : E) (f : Test)
    (P : Model n R (Collars.period R))

theorem point_meas (R : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => D.point a c R z.1.1 z.1.2 z.2) := by
  have ht : Measurable (fun z : (ℝ × ℝ) × ℝ => D.meridian z.2) := D.measurable.comp measurable_snd
  simp only [Cells.point,Motion.Axes.rotation_apply,Motion.Axes.matrix_apply,rise]
  refine coord.continuous.measurable.comp ?_
  fun_prop

theorem test_meas (R : ℝ) (i : Fin n) :
    Measurable (fun z : ℝ × ℝ => D.ringTest a c R f i z.1 z.2) := by
  let _ := D.finite i
  have he := (f.contDiff.continuous.measurable.comp (D.point_meas a c R))
  exact (show Measurable (fun z : ℝ × ℝ => rise R z.1 ^ ((5:ℝ)/2)) by
    unfold rise; fun_prop).mul he.stronglyMeasurable.integral_prod_right'.measurable

def scale (i : Fin n) := (2*π * Collars.period R) / P.ringProb.real {i}

def localValue (i : Fin n) (z : ℝ × ℝ) :=
  (Ioo (0:ℝ) (halfTime R)).indicator
    (fun t => scale P i * D.ringTest a c R f i t z.2) z.1

theorem local_meas (i : Fin n) : Measurable (D.localValue a c f P i) := by
  have he : D.localValue a c f P i =
      (Prod.fst ⁻¹' Ioo (0:ℝ) (halfTime R)).indicator
        (fun z : ℝ × ℝ => scale P i * D.ringTest a c R f i z.1 z.2) := rfl
  rw [he]
  exact (measurable_const.mul (D.test_meas a c f R i)).indicator
    (measurableSet_Ioo.preimage measurable_fst)

def sample (x : Labels n (Collars.period R)) :=
  D.localValue a c f P x.1 (x.2.1.val,x.2.2.val)

theorem sample_meas : Measurable (D.sample a c f P) := by
  have he : Measurable (fun z : Fin n × ℝ × ℝ => D.localValue a c f P z.1 z.2) :=
    measurable_from_prod_countable_right (D.local_meas a c f P)
  exact he.comp (measurable_fst.prodMk
    ((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))))

theorem bounded : ∃ B, ∀ x, |D.sample a c f P x| ≤ B := by
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  let w := fun i => |scale P i| * (5 ^ ((5:ℝ)/2) * (C * (D.cell i).real univ))
  obtain ⟨B,hB⟩ := (finite_range w).bddAbove
  refine ⟨max 0 B,fun x => ?_⟩
  let i := x.1
  let _ := D.finite i
  unfold sample localValue
  by_cases ht : x.2.1.val ∈ Ioo 0 (halfTime R)
  · rw [indicator_of_mem ht,abs_mul,Cells.ringTest,abs_mul]
    refine le_trans ?_ ((hB (mem_range_self i)).trans (le_max_right _ _))
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hv := rise_mem P.pos (Ioo_subset_Icc_self ht)
    have hp := zero_le_one.trans hv.1
    rw [abs_of_nonneg (Real.rpow_nonneg hp _),← Real.norm_eq_abs]
    refine mul_le_mul (Real.rpow_le_rpow hp hv.2 (by norm_num)) ?_ (norm_nonneg _) (by positivity)
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun s => hC _)
  rw [indicator_of_notMem ht,abs_zero]
  exact le_max_left _ _

def probe : Longitude.Probe (Labels n (Collars.period R)) :=
  ⟨D.sample a c f P,D.sample_meas a c f P,(D.bounded a c f P).choose,
    (D.bounded a c f P).choose_spec⟩

end Regular
end Ordered.Latitude
end
