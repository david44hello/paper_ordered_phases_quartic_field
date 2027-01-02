-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceEntropy

/-! Application of the measure-space transfer estimate.
All integrability and Fubini conditions are derived from the action. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

variable {I : Type} [Fintype I] {N m : ℕ}

namespace Action
variable (D : Action I) (m : ℕ)

def flipped (z : Slice I) := ∫ y, D.p m (y,z)

theorem flipped_eq : D.flipped m = D.marginal m := funext (D.second m)

theorem transfer :
    0 ≤ 2 * Real.log (D.trace m) - Real.log (D.trace (m+m+1)) ∧
    2 * Real.log (D.trace m) - Real.log (D.trace (m+m+1)) ≤ 2 * D.info m := by
  have hi : Integrable (fun q => D.p m q * Real.log
      (D.p m q / (D.marginal m q.1 * D.flipped m q.2))) volume := by
    rw [D.flipped_eq]
    exact D.info_int m
  have hv : Integrable (fun q : Pair I =>
      D.amp m q.1 * D.B m q.1 q.2 * Real.sqrt (D.flipped m q.2)) volume := by
    rw [D.flipped_eq]
    exact D.amplitude_integrable m
  let a := fun q : Pair I => D.amp m q.1 * Real.sqrt (D.flipped m q.2)
  have heq : a = D.amps m := by unfold a; rw [D.flipped_eq]; rfl
  have ha : MemLp a 2 volume := heq.symm ▸ D.amps_mem m
  have hf : (∫ x, D.vec m x ^ 2) = ∫ q, a q * D.comp m q := by
    rw [heq,D.vec_fubini]
  have hu : (∫ q, a q ^ 2) = 1 := by rw [heq,D.amps_unit]
  have h := transfer_trace_thermal_bounds (volume : Measure (Slice I))
    (B := D.B m) (D.B_symm m) (D.B_pos m) (D.B_sq m) (D.B_row m)
    (D.B_comp_int m m) (D.comp_mem m).integrable_sq (D.trace_pos m)
    hi hv (D.B_amp_int m) (D.vec_sq m)
    (ha.integrable_mul (D.comp_mem m)) (D.marginal_pos m)
    hf (D.rows_total m) ((D.rows_int m).mul_prod (D.rows_int m))
    (D.marginal_int m) (D.marginal_prob m) ha.integrable_sq hu
  let Z := ∫ p, D.comp m p ^ 2
  have he : Z = D.trace (m+m+1) := by unfold Z; rw [D.comp_eq]; rfl
  have hh : 0 ≤ 2 * Real.log (D.trace m) - Real.log Z ∧
      2 * Real.log (D.trace m) - Real.log Z ≤
        2 * ∫ q, D.p m q * Real.log (D.p m q / (D.marginal m q.1 * D.flipped m q.2)) :=
    h.2
  rw [he,D.flipped_eq] at hh
  exact hh

end Action

variable [DecidableEq I] [NeZero N] [NeZero (2*N)] {ε : ℝ}
    {w lam : I → ℝ} {L : I → I → ℝ}
    (a : TimeAction N ε w lam L) (a' : TimeAction (2*N) ε w lam L)

/-- For every common mass, the exact finite graph bounds follow
from the actual two-slice density. -/
theorem finite_bounds (d r : I → ℝ) (s : ℝ) (hN : N = (m+1)+(m+1)) :
    0 ≤ 2 * Real.log (a.Z d r s) - Real.log (a'.Z d r s) ∧
    2 * Real.log (a.Z d r s) - Real.log (a'.Z d r s) ≤
      2 * (ofTime a d r s).info m := by
  rw [trace_eq a d r s hN,trace_eq a' d r s (m := m+m+1) (by omega)]
  exact (ofTime a d r s).transfer m

end Ordered.ThermalTrace
end
