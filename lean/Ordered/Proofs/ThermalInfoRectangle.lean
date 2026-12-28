-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoMixed
public import Ordered.Proofs.ThermalInfoComparison

/-! From the strip covariance to the rectangle bound and
the exact finite-volume information inequality. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

namespace Strip
open ProbabilityTheory Real

variable {I : Type} [Fintype I] (D : Action I) (m : ℕ)

def coefficient (i j : I) :=
  2 * D.ε⁻¹ ^ 2 * (D.w i * D.w j * zeroPair D m i j)

theorem log_density (x y : Slice I) :
    log (D.p (m+1) (x,y)) =
      2 * (edge D x + edge D y + log (mass D m x y)) - log (D.trace (m+1)) := by
  simp only [Action.p, Action.square]
  rw [log_div (pow_pos (D.B_pos _ _ _) _).ne' (D.trace_pos _).ne',Real.log_pow,
    bridge_factor,log_mul (exp_pos _).ne' (mass_pos _ _ _ _).ne',log_exp]
  norm_num

variable {D m} (h : DSS D m)
include h

theorem cov_le (x y dx dy : Slice I) (hx : ∀ i, 0 ≤ dx i) (hy : ∀ j, 0 ≤ dy j) :
    covariance (left D dx) (right D dy) (D.bridge (m+1) (x,y)) ≤
      (∑ i, ∑ j, coefficient D m i j * dx i * dy j) / 2 := by
  rw [expansion,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := mul_nonneg (div_nonneg (D.vol i).le D.step.le) (hx i)
  have h₂ := mul_nonneg (div_nonneg (D.vol j).le D.step.le) (hy j)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h x y i j) h₂) h₁).trans_eq ?_
  unfold coefficient
  ring

/-- Both boundary lists vary along line segments. The exterior terms
cancel and the mixed derivative of the remaining logarithm is controlled
by the two facing rows. The factor two is from the two identical arcs. -/
theorem rectangle : Rect D (m+1) (coefficient D m) := by
  intro x x' y y' hx hy
  let dx := x' - x
  let dy := y' - y
  let X := move x dx
  let Y := move y dy
  let f := fun s t => log (mass D m (X s) (Y t))
  let g := fun s t => ∫ u, left D dx u ∂D.bridge (m+1) (X s,Y t)
  let k := fun s t => covariance (left D dx) (right D dy) (D.bridge (m+1) (X s,Y t))
  have h₁ (s t) : HasDerivAt (fun z => f z t) (g s t) s :=
    first_deriv D m x (Y t) dx s
  have h₂ (s t) : HasDerivAt (g s) (k s t) t :=
    mixed_deriv D m (X s) y dx dy t
  have h₃ (s t) : k s t ≤ (∑ i, ∑ j, coefficient D m i j * dx i * dy j) / 2 :=
    cov_le h (X s) (Y t) dx dy (fun i => sub_nonneg.mpr (hx i)) (fun j => sub_nonneg.mpr (hy j))
  have he := rectangle_of_derivatives (f := f) (g := g) (h := k) h₁ h₂ h₃
  have hx₁ : X 1 = x' := by ext; simp [X,move,dx]
  have hy₁ : Y 1 = y' := by ext; simp [Y,move,dy]
  have hx₀ : X 0 = x := move_zero x dx
  have hy₀ : Y 0 = y := move_zero y dy
  simp only [f,hx₁,hy₁,hx₀,hy₀,dx,dy,Pi.sub_apply] at he
  simp only [log_density]
  linarith only [he]

end Strip

variable {I : Type} [Fintype I] [DecidableEq I]
    {N m : ℕ} [NeZero N] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

/-- At any common mass, with the true zero-boundary pair in the strip
and the true two-point function in the circle. -/
theorem finite (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)
    (hn : N = (m+2)+(m+2)) (hd : Strip.DSS (ofTime a d r s) m) :
    (ofTime a d r s).info (m+1) ≤
      2 * ε⁻¹ ^ 2 * ∑ i, ∑ j, w i * w j * Strip.zeroPair (ofTime a d r s) m i j *
        a.G d r s (0,i) (((m+2:ℕ):ZMod N),j) := by
  refine (comparison a d r s hn (Strip.rectangle hd)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Strip.coefficient,ofTime]
  ring

end Ordered.ThermalInfo
end
