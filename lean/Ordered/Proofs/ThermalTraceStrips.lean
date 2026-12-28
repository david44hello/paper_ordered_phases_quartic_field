-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceLaw
public import Mathlib.Probability.Kernel.WithDensity

/-! Section 8. Conditional on the antipodes, the two open
strips have independent bridge laws with opposite boundary order. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

open ProbabilityTheory
variable {I : Type} [Fintype I] {N m : ℕ} [NeZero N]

namespace Action
variable (D : Action I) (m : ℕ)

def conditional (p : Pair I) (u : Fin m → Slice I) : ℝ≥0∞ :=
  ENNReal.ofReal (D.arc m p.1 p.2 u / D.B m p.1 p.2)

theorem conditional_meas : Measurable (Function.uncurry (D.conditional m)) := by
  have hm : Measurable (fun q : Pair I × (Fin m → Slice I) => D.arc m q.1.1 q.1.2 q.2) :=
    (D.arc_cont (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd).measurable
  exact (hm.div ((D.B_meas m).comp measurable_fst)).ennreal_ofReal

def bridge : Kernel (Pair I) (Fin m → Slice I) :=
  (Kernel.const _ volume).withDensity (D.conditional m)

theorem bridge_apply (p : Pair I) :
    D.bridge m p = volume.withDensity (D.conditional m p) := by
  rw [bridge,Kernel.withDensity_apply _ (D.conditional_meas m),Kernel.const_apply]

instance : IsMarkovKernel (D.bridge m) := by
  refine ⟨fun p => ⟨?_⟩⟩
  rw [D.bridge_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [conditional, ENNReal.ofReal_div_of_pos (D.B_pos m p.1 p.2), div_eq_mul_inv]
  rw [lintegral_mul_const _ (D.arc_meas m p.1 p.2).ennreal_ofReal,D.arc_integral]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (D.B_pos _ _ _)).ne' ENNReal.ofReal_ne_top

def strips := D.bridge m ×ₖ (D.bridge m).comap Prod.swap measurable_swap

instance : IsMarkovKernel (D.strips m) := by unfold strips; infer_instance

def both (p : Pair I) (t : Interiors I m) := D.conditional m p t.1 * D.conditional m p.swap t.2

theorem fiber_meas (p : Pair I) : Measurable (D.conditional m p) :=
  (D.conditional_meas m).comp measurable_prodMk_left

theorem both_meas (p : Pair I) : Measurable (D.both m p) :=
  ((D.fiber_meas m p).comp measurable_fst).mul ((D.fiber_meas m p.swap).comp measurable_snd)

theorem strips_apply (p : Pair I) :
    D.strips m p = volume.withDensity (D.both m p) := by
  rw [strips, Kernel.prod_apply,Kernel.comap_apply,D.bridge_apply,D.bridge_apply]
  exact prod_withDensity (D.fiber_meas m p) (D.fiber_meas m p.swap)

theorem joint_factor (p : Pair I) (t : Interiors I m) :
    ENNReal.ofReal (D.square m p) * D.both m p t = ENNReal.ofReal (D.joined m (p,t)) := by
  have hp := D.B_pos m p.1 p.2
  have hq := D.B_pos m p.2 p.1
  simp only [both,conditional,Prod.fst_swap,Prod.snd_swap,joined,square]
  rw [← ENNReal.ofReal_mul (div_pos (D.arc_pos _ _ _ _) hp).le,
    ← ENNReal.ofReal_mul (sq_nonneg _),D.B_symm m p.2 p.1]
  congr 1
  field_simp

instance : IsFiniteMeasure (D.raw m) := by
  constructor
  rw [raw_mass]
  exact ENNReal.ofReal_lt_top

theorem strips_joint : D.raw m ⊗ₘ D.strips m =
    volume.withDensity (fun q => ENNReal.ofReal (D.joined m q)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_compProd hf,raw,lintegral_withDensity_eq_lintegral_mul _
    (D.square_meas m).ennreal_ofReal (hf.lintegral_kernel_prod_right' (κ := D.strips m)),
    lintegral_withDensity_eq_lintegral_mul _ (D.joined_meas m).ennreal_ofReal hf]
  refine Eq.trans ?_ (lintegral_prod _
    (((D.joined_meas m).ennreal_ofReal.mul hf).aemeasurable (μ := volume.prod volume))).symm
  apply lintegral_congr
  intro p
  have hm : Measurable (fun t => f (p,t)) := hf.comp measurable_prodMk_left
  rw [Pi.mul_apply,D.strips_apply,
    lintegral_withDensity_eq_lintegral_mul _ (D.both_meas m p) hm,
    ← lintegral_const_mul _ ((D.both_meas m p).mul hm)]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply,← mul_assoc,D.joint_factor]

end Action

theorem split_law [DecidableEq I] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}
    (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ) (hN : N = (m+1)+(m+1)) :
    (gibbs a d r s).map (split m) =
      (ofTime a d r s).raw m ⊗ₘ (ofTime a d r s).strips m := by
  have h := split_volume (I := I) hN
  let D := ofTime a d r s
  rw [Action.strips_joint]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply h.measurable hE,gibbs,withDensity_apply _ (h.measurable hE),
    withDensity_apply _ hE]
  have he := setLIntegral_map (μ := volume) hE (D.joined_meas m).ennreal_ofReal h.measurable
  rw [h.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro X
  rw [factor,arc_split _ hN]
  rfl

end Ordered.ThermalTrace
end
