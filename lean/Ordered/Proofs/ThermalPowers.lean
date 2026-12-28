-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTrace
public import Ordered.Proofs.ThermalTraceBounds

/-! Section 9. The log trace of each even transfer power is discretely
convex. Consequently the two-period difference decreases. Only kernel
composition, symmetry and the Cauchy–Schwarz inequality are needed. -/
@[expose] public section
noncomputable section
open MeasureTheory Real
namespace Ordered.ThermalTrace.Action
open Thermal

variable {I : Type} [Fintype I] (D : Action I)

theorem cross_int (m n : ℕ) :
    Integrable (fun q : Pair I => D.B m q.1 q.2 * D.B n q.1 q.2) volume :=
  ((memLp_two_iff_integrable_sq (D.B_meas m).aestronglyMeasurable).mpr
    (D.B_sq m)).integrable_mul
    ((memLp_two_iff_integrable_sq (D.B_meas n).aestronglyMeasurable).mpr (D.B_sq n))

theorem cross_value (m n : ℕ) :
    (∫ q : Pair I, D.B m q.1 q.2 * D.B n q.1 q.2) = ∫ x, D.B (m+n+1) x x := by
  refine (integral_prod _ (D.cross_int m n)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [D.B_add]
  exact integral_congr_ae (ae_of_all _ fun y => congrArg (D.B m x y * ·) (D.B_symm n x y))

theorem diagonal (m : ℕ) : D.trace m = ∫ x, D.B (m+m+1) x x := by
  simpa only [trace,square,sq] using D.cross_value m m

theorem midpoint (m : ℕ) :
    D.trace (m+1) ^ 2 ≤ D.trace m * D.trace (m+2) := by
  have h := integral_mul_sq_le_sq_mul_sq volume (D.B_sq m) (D.B_sq (m+2))
    (D.cross_int m (m+2))
  rw [D.cross_value,show m+(m+2)+1 = m+1+(m+1)+1 by omega,← D.diagonal] at h
  exact h

def slope (m : ℕ) := log (D.trace (m+1)) - log (D.trace m)

theorem slope_mono : Monotone D.slope := by
  apply monotone_nat_of_le_succ
  intro m
  have h := Real.log_le_log (pow_pos (D.trace_pos _) 2) (D.midpoint m)
  rw [log_pow,log_mul (D.trace_pos _).ne' (D.trace_pos _).ne'] at h
  norm_num at h
  unfold slope
  linarith

def difference (m : ℕ) := 2 * log (D.trace m) - log (D.trace (m+m+1))

theorem decreasing : Antitone D.difference := by
  apply antitone_nat_of_succ_le
  intro m
  have h := D.slope_mono (show m ≤ m+m+1 by omega)
  have h' := D.slope_mono (show m ≤ m+m+1+1 by omega)
  unfold slope at h h'
  unfold difference
  rw [show m+1+(m+1)+1 = m+m+1+1+1 by omega]
  linarith

theorem comparison {m k : ℕ} (h : m ≤ k) :
    D.difference k ∈ Set.Icc 0 (D.difference m) :=
  ⟨(D.transfer k).1,D.decreasing h⟩

end Ordered.ThermalTrace.Action
end
