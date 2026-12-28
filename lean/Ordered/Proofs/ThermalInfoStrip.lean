-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoDerivative
public import Ordered.Proofs.ThermalTraceStrips

/-! Separate the endpoint-only factors from the strip integral.
The zero-boundary weight keeps the quadratic parts of both boundary bonds. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

namespace Strip
open Real

variable {I : Type} [Fintype I] (D : Action I) {m : ℕ}

abbrev Path (I : Type) (m : ℕ) := Fin (m+1) → Slice I

def field (x t : Slice I) := ∑ i, D.w i / D.ε * x i * t i

def edge (x : Slice I) := -D.localEnergy x / 2 - D.bond x 0 + D.localEnergy 0 / 2

theorem bond_split (x t : Slice I) :
    D.bond x t = D.bond x 0 + D.bond 0 t - field D x t := by
  unfold Action.bond field
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply]
  ring

theorem step_left (x z : Slice I) :
    D.kernel x z = exp (edge D x + field D x z) * D.kernel 0 z := by
  unfold Action.kernel Action.stepEnergy edge
  rw [← exp_add,bond_split D x z]
  congr 1
  ring

theorem arc_left (x y : Slice I) (u : Path I m) :
    D.arc (m+1) x y u = exp (edge D x + field D x (u 0)) * D.arc (m+1) 0 y u := by
  simp only [Action.arc,step_left D x (u 0),mul_assoc]

theorem arc_right (x y : Slice I) (u : Path I m) :
    D.arc (m+1) x y u = exp (edge D y + field D y (u (Fin.last m))) * D.arc (m+1) x 0 u := by
  induction m generalizing x with
  | zero =>
    change D.kernel x (u 0) * D.kernel (u 0) y =
      exp (edge D y + field D y (u 0)) * (D.kernel x (u 0) * D.kernel (u 0) 0)
    rw [D.kernel_symm (u 0) y, step_left D y, D.kernel_symm 0 (u 0),mul_left_comm]
  | succ m ih =>
    change D.kernel x (u 0) * D.arc (m+1) (u 0) y (fun j => u j.succ) =
      _ * (D.kernel x (u 0) * D.arc (m+1) (u 0) 0 (fun j => u j.succ))
    rw [ih (u 0) (fun j => u j.succ),mul_left_comm]
    rfl

def left (x : Slice I) (u : Path I m) := field D x (u 0)
def right (y : Slice I) (u : Path I m) := field D y (u (Fin.last m))

def tilt (x y : Slice I) (u : Path I m) :=
  exp (left D x u + right D y u) * D.arc (m+1) 0 0 u

theorem arc_factor (x y : Slice I) (u : Path I m) :
    D.arc (m+1) x y u = exp (edge D x + edge D y) * tilt D x y u := by
  rw [arc_left D x y,arc_right D 0 y]
  unfold tilt left right
  rw [← mul_assoc,← exp_add,← mul_assoc,← exp_add]
  congr 2
  ring

theorem left_meas (x : Slice I) : Measurable (left (m := m) D x) := by
  unfold left field
  fun_prop

theorem right_meas (y : Slice I) : Measurable (right (m := m) D y) := by
  unfold right field
  fun_prop

theorem tilt_meas (x y : Slice I) : Measurable (tilt (m := m) D x y) :=
  ((left_meas D x).add (right_meas D y)).exp.mul (D.arc_meas _ _ _)

theorem tilt_pos (x y : Slice I) (u : Path I m) : 0 < tilt D x y u :=
  mul_pos (exp_pos _) (D.arc_pos _ _ _ _)

theorem arc_int (m : ℕ) (x y : Slice I) : Integrable (D.arc m x y) volume :=
  (lintegral_ofReal_ne_top_iff_integrable (D.arc_meas m x y).aestronglyMeasurable
    (ae_of_all _ fun u => (D.arc_pos m x y u).le)).mp
    ((D.arc_integral m x y).trans_ne ENNReal.ofReal_ne_top)

theorem integral_arc (m : ℕ) (x y : Slice I) : (∫ u, D.arc m x y u) = D.B m x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (D.arc_pos m x y u).le)
    (D.arc_meas _ _ _).aestronglyMeasurable,D.arc_integral,ENNReal.toReal_ofReal (D.B_pos _ _ _).le]

theorem tilt_int (x y : Slice I) : Integrable (tilt (m := m) D x y) volume := by
  refine ((arc_int D (m+1) x y).const_mul (exp (edge D x+edge D y))⁻¹).congr
    (ae_of_all _ fun u => ?_)
  simp only [arc_factor, inv_mul_cancel_left₀ (exp_pos _).ne']

def mass (m : ℕ) (x y : Slice I) := ∫ u : Path I m, tilt D x y u

theorem bridge_factor (m : ℕ) (x y : Slice I) :
    D.B (m+1) x y = exp (edge D x+edge D y) * mass D m x y := by
  rw [← integral_arc,mass,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (arc_factor D x y))

theorem mass_pos (m : ℕ) (x y : Slice I) : 0 < mass D m x y := by
  have h := D.B_pos (m+1) x y
  rw [bridge_factor] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem conditional (x y : Slice I) (u : Path I m) :
    D.conditional (m+1) (x,y) u = ENNReal.ofReal (tilt D x y u / mass D m x y) := by
  simp only [Action.conditional,arc_factor,bridge_factor,
    mul_div_mul_left _ _ (exp_pos _).ne']

theorem mean (x y : Slice I) (f : Path I m → ℝ) :
    (∫ u, f u ∂D.bridge (m+1) (x,y)) =
      (∫ u, tilt D x y u * f u) / mass D m x y := by
  rw [D.bridge_apply,integral_withDensity_eq_integral_toReal_smul (D.fiber_meas _ _)
    (ae_of_all _ fun u => by rw [conditional]; exact ENNReal.ofReal_lt_top),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [conditional,ENNReal.toReal_ofReal (div_pos (tilt_pos _ _ _ _) (mass_pos _ _ _ _)).le,
    smul_eq_mul,div_mul_eq_mul_div]

def move (x dx : Slice I) (t : ℝ) : Slice I := fun i => x i + t * dx i

theorem field_move (x dx u : Slice I) (t : ℝ) :
    field D (move x dx t) u = field D x u + t * field D dx u := by
  unfold field move
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vary_left (x y dx : Slice I) :
    Exponential (fun t => tilt (m := m) D (move x dx t) y) (left D dx) := by
  intro t s u
  simp only [tilt,left,field_move]
  rw [mul_right_comm,← exp_add]
  congr 2
  ring

theorem vary_right (x y dy : Slice I) :
    Exponential (fun t => tilt (m := m) D x (move y dy t)) (right D dy) := by
  intro t s u
  simp only [tilt,right,field_move]
  rw [mul_right_comm,← exp_add]
  congr 2
  ring

end Strip
end Ordered.ThermalInfo
end
