-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileVacuumSelection
public import Ordered.Proofs.RingModesSampling

/-! The actual time marks of the latitude grids have converging power
moments. No fourth or triangle row occurs in the limit here. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.Profile.Vacuum
open Pressure Collars RingModes
open Longitude hiding profile

variable {R b : ℝ}

def mark (g : Grid b R) (s : Ico (0:ℝ) b) :=
  (Sample.bin g.N g.hN s).val * g.e

theorem mark_range (g : Grid b R) (s : Ico (0:ℝ) b) : mark g s ∈ Icc 0 b := by
  have h : ((Sample.bin g.N g.hN s).val:ℝ) ≤ g.N := by
    exact_mod_cast (Sample.bin g.N g.hN s).isLt.le
  exact ⟨mul_nonneg (Nat.cast_nonneg _) g.he.le,
    (mul_le_mul_of_nonneg_right h g.he.le).trans_eq g.period⟩

theorem mark_cell (g : Grid b R) (s : Ico (0:ℝ) b) :
    mark g s = Cube.cell g.e s.val := by
  simpa only [mark,one_mul] using
    (Sample.time_cell g.hN one_pos g.he (g.period.trans (one_mul b).symm) s).symm

theorem measurable_mark (g : Grid b R) : Measurable (mark g) := by
  have hm : Measurable (Sample.bin (b := b) g.N g.hN) :=
    measurable_to_countable' (Sample.measurable_bin g.b_pos g.hN)
  exact (measurable_of_countable fun j : Fin g.N => j.val*g.e).comp hm

def moment (g : Grid (period R) R) (k : ℕ) :=
  ∑ j : Fin g.N, g.e * profile R (j.val*g.e)^k

theorem exact_sum (g : Grid (period R) R) (k : ℕ) :
    moment g k = period R * ∫ s, profile R (mark g s)^k ∂uniform (period R) := by
  classical
  let _ := uniform_prob g.b_pos
  let S (i : Fin g.N) := {s : Ico (0:ℝ) (period R) | Sample.bin g.N g.hN s = i}
  let F (i : Fin g.N) := profile R (i.val*g.e)^k
  have hm (i) : MeasurableSet (S i) := Sample.measurable_bin g.b_pos _ i
  have he : (fun s => profile R (mark g s)^k) = fun s =>
      ∑ i, (S i).indicator (fun _ => F i) s := by
    funext s
    rw [Finset.sum_eq_single_of_mem (Sample.bin g.N g.hN s) (Finset.mem_univ _)]
    · rw [Set.indicator_of_mem (show s ∈ S (Sample.bin g.N g.hN s) from rfl)]
      rfl
    · exact fun j _ hne => Set.indicator_of_notMem (show s ∉ S j from Ne.symm hne) _
  rw [he,integral_finsetSum _ (fun i _ => (integrable_const (F i)).indicator (hm i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul,← mul_assoc]
  have hz : (g.N:ℝ) ≠ 0 := (Nat.cast_pos.mpr g.hN).ne'
  have hi : period R * (uniform (period R)).real (S i) = g.e := by
    rw [Sample.bin_mass g.b_pos,mul_one_div,div_eq_iff hz,mul_comm]
    exact g.period.symm
  rw [hi]

theorem moment_limit (hr : 0 < R) {g : ℕ → Grid (period R) R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℕ) :
    Tendsto (fun i => moment (g i) k) atTop (𝓝 (integralPower R k)) := by
  let P := period R
  have ht : 0 < P := period_pos hr
  let _ := uniform_prob ht
  let f := fun t => profile R t ^ k
  have hf : Continuous f := (continuous_profile R).pow k
  have hi : Tendsto (fun i => ∫ s, f (mark (g i) s) ∂uniform P) atTop
      (𝓝 (∫ s : Ico (0:ℝ) P, f s.val ∂uniform P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (5:ℝ)^k)
      (fun i => (hf.measurable.comp (measurable_mark _)).aestronglyMeasurable)
      (integrable_const _) (fun i => ae_of_all _ fun s => ?_) (ae_of_all _ fun s => ?_)
    · have h := profile_mem hr (mark_range (g i) s)
      unfold f
      rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h.1)]
      exact pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 _
    · apply (hf.tendsto s.val).comp
      simp only [mark_cell]
      exact Cube.tendsto_cell (fun i => (g i).he) (Grid.tendsto_e hm) s.val
  have he : P * (∫ s : Ico (0:ℝ) P, f s.val ∂uniform P) = integralPower R k := by
    rw [← integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable,
      uniform_map,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
      ← mul_assoc,mul_one_div_cancel ht.ne',one_mul,integralPower,intervalIntegral.integral_of_le ht.le,
      restrict_Ioc_eq_restrict_Icc]
  rw [← he]
  exact (hi.const_mul P).congr fun i => (exact_sum (g i) k).symm

end Ordered.Profile.Vacuum
end
