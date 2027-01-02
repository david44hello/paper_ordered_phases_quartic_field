-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffAngular
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Section 22. The normalized measure on ring labels and angles in the
open half circle, and its angular rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal
namespace Ordered.RingLoop
open Longitude

abbrev Place (n : ℕ) := Fin n × ℝ

def arc : Measure ℝ := (ENNReal.ofReal π)⁻¹ • volume.restrict (Ioc 0 π)

def places (n : ℕ) : Measure (Place n) := (n:ℝ≥0∞)⁻¹ • ∑ i : Fin n, arc.map (Prod.mk i)

instance : IsProbabilityMeasure arc := ⟨by
  rw [arc, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using pi_pos) ENNReal.ofReal_ne_top⟩

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (places n) := ⟨by
  have h (i : Fin n) : arc.map (Prod.mk i) univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
  rw [places, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)⟩

variable {n : ℕ} {f : Place n → ℝ}

def Sectional (f : Place n → ℝ) : Prop := ∀ i, IntegrableOn (fun θ => f (i,θ)) (Ioc 0 π)

theorem Sectional.of_continuous (h : ∀ i, Continuous (fun θ => f (i,θ))) : Sectional f :=
  fun i => ((h i).continuousOn.integrableOn_Icc (a := 0) (b := π)).mono_set Ioc_subset_Icc_self

theorem Sectional.map (h : Sectional f) (i : Fin n) : Integrable f (arc.map (Prod.mk i)) := by
  rw [(measurableEmbedding_prodMk_left i).integrable_map_iff]
  exact (h i).smul_measure (ENNReal.inv_ne_top.mpr (by simpa using pi_pos))

theorem Sectional.integrable [NeZero n] (h : Sectional f) : Integrable f (places n) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne n))
  exact integrable_finsetSum_measure.mpr fun i _ => h.map i

theorem Sectional.integral (h : Sectional f) :
    (∫ x, f x ∂places n) = (n*π)⁻¹ * ∑ i, ∫ θ in (0:ℝ)..π, f (i,θ) := by
  rw [places, integral_smul_measure, integral_finsetSum_measure fun i _ => h.map i]
  have hi (i : Fin n) : (∫ x, f x ∂arc.map (Prod.mk i)) = π⁻¹ * ∫ θ in (0:ℝ)..π, f (i,θ) := by
    rw [(measurableEmbedding_prodMk_left i).integral_map, arc, integral_smul_measure,
      intervalIntegral.integral_of_le pi_pos.le, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]
  simp only [hi, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_inv, mul_assoc]

/-- A family of continuous periodic angular rows is uniformly bounded. -/
theorem row_bound [NeZero n] {g : Fin n → Fin n → ℝ → ℝ} (hc : ∀ i j, Continuous (g i j))
    (hp : ∀ i j, Function.Periodic (g i j) (2*π)) (h : ∀ i j x, 0 ≤ g i j x) {C : ℝ}
    (hC : ∀ i j, (∫ x in (0:ℝ)..2*π, g i j x) ≤ C) (x : Place n) :
    Integrable (fun y : Place n => g x.1 y.1 (x.2-y.2)) (places n) ∧
      (∫ y : Place n, g x.1 y.1 (x.2-y.2) ∂places n) ≤ C := by
  have hs : Sectional (fun y : Place n => g x.1 y.1 (x.2-y.2)) :=
    Sectional.of_continuous fun j => (hc _ _).comp (by fun_prop)
  refine ⟨hs.integrable,?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hC0 : 0 ≤ C := (intervalIntegral.integral_nonneg (by positivity)
    (fun y _ => h x.1 x.1 y)).trans (hC x.1 x.1)
  rw [hs.integral, inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (g := fun _ => C) fun j _ =>
    (half_row_period (hc x.1 j) (hp x.1 j) (h x.1 j) x.2).trans (hC x.1 j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hC0 (by linarith [pi_gt_three])) hn.le

end Ordered.RingLoop
end
