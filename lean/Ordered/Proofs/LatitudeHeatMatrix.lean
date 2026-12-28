-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatNash
public import Ordered.Proofs.Thermal.Foundations
public import Ordered.Proofs.ChartsFlow

/-!
# Translating finite meshes into the matrix and kernel conventions of Thermal
Matrix rows have
already been normalized. Heat kernel rows are densities in graph volume.
-/

@[expose] public section
noncomputable section

open Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] (G : Mesh ι)

section Matrix

variable [DecidableEq ι]

def matrix (i j : ι) :=
  ((if i = j then ∑ k, G.c i k else 0) - G.c i j) / G.w i

theorem matrix_action (f : ι → ℝ) (i : ι) :
    matAct G.matrix f i = G.lap f i := by
  simp only [matAct, matrix, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    lap, mul_sub, Finset.sum_mul]

theorem Valid.graph {G : Mesh ι} (h : G.Valid) : GraphLaplacian G.w G.matrix := by
  constructor
  · intro i j
    by_cases he : i = j
    · rw [he]
    · simp only [matrix, ite_eq_right he, ite_eq_right (Ne.symm he), h.symm i j]
      have hi := h.pos i
      have hj := h.pos j
      field_simp
  · intro i j hn
    rw [matrix, ite_eq_right hn]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.nonneg i j)) (h.pos i).le
  · intro i
    simp only [matrix, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sub_self, zero_div]

end Matrix

def kernel (t : ℝ) (i j : ι) := G.flow t (G.delta i) j

theorem kernel_zero [DecidableEq ι] (i j : ι) :
    G.kernel 0 i j = if i = j then (G.w i)⁻¹ else 0 := by
  rw [kernel, flow_zero, delta]
  by_cases he : i = j
  · simp [he]
  · simp [he, Ne.symm he]

theorem pair_comm (f g : ι → ℝ) : G.pair f g = G.pair g f := by
  exact Finset.sum_congr rfl fun i _ => by ring

variable {G}

namespace Valid

variable (h : G.Valid)
include h

theorem kernel_nn {t : ℝ} (ht : 0 ≤ t) (i j : ι) : 0 ≤ G.kernel t i j := by
  rcases ht.eq_or_lt with e | hp
  · classical
    rw [← e, kernel_zero]
    split
    · exact inv_nonneg.mpr (h.pos _).le
    · exact le_rfl
  · exact h.heat.nonneg t hp i j

theorem kernel_mass (t : ℝ) (i : ι) : ∑ j, G.w j * G.kernel t i j = 1 := by
  classical
  change G.mass (G.flow t (G.delta i)) = 1
  rw [h.mass_flow]
  simp [mass, delta, mul_ite, (h.pos i).ne']

/-- Intentionally valid for all real t so that the derivative formula
can be transported to the first variable at t = 0 as well. -/
theorem kernel_action (t : ℝ) (f : ι → ℝ) (i : ι) :
    kAct G.w (G.kernel t) f i = G.flow t f i := by
  change G.pair (G.flow t (G.delta i)) f = _
  rw [G.pair_comm, h.duality f (G.delta i) t t, sub_self, flow_zero, h.delta_pair]

theorem kernel_symm (t : ℝ) (i j : ι) : G.kernel t i j = G.kernel t j i := by
  have he := h.duality (G.delta j) (G.delta i) t t
  rw [G.pair_comm (G.delta j), sub_self, flow_zero, h.delta_pair, h.delta_pair] at he
  exact he

theorem kernel_semi (s t : ℝ) (i j : ι) :
    ∑ k, G.w k * G.kernel s i k * G.kernel t k j = G.kernel (s+t) i j := by
  have he := h.duality (G.delta i) (G.delta j) (s+t) s
  rw [add_sub_cancel_left, G.pair_comm (G.delta i), h.delta_pair] at he
  rw [h.kernel_symm (s+t) i j]
  change _ = G.flow (s+t) (G.delta j) i
  rw [he]
  exact Finset.sum_congr rfl fun k _ => by rw [h.kernel_symm t k j]; rfl

theorem kernel_deriv [DecidableEq ι] (i j : ι) (s : ℝ) :
    HasDerivAt (fun t => G.kernel t i j)
      (-matAct G.matrix (fun k => G.kernel s k j) i) s := by
  simp only [G.matrix_action]
  rw [show (fun t => G.kernel t i j) = (fun t => G.kernel t j i) by
    funext t; rw [h.kernel_symm],
    show (fun k => G.kernel s k j) = G.flow s (G.delta j) by
      funext k; rw [h.kernel_symm s k j]; rfl]
  exact G.flow_deriv (G.delta j) s i

theorem flow_L1_le (f : ι → ℝ) {t : ℝ} (ht : 0 < t) : G.L1 (G.flow t f) ≤ G.L1 f := by
  let a := fun i => |f i|
  have hup : ∀ i, |G.flow t f i| ≤ G.flow t a i := by
    intro i
    have h1 := h.nonnegative (a-f) (fun k => sub_nonneg.mpr (le_abs_self _)) ht i
    have h2 := h.nonnegative (a+f) (fun k => by
      change 0 ≤ |f k| + f k
      linarith [neg_le_abs (f k)]) ht i
    rw [map_sub, Pi.sub_apply] at h1
    rw [map_add, Pi.add_apply] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change _ ≤ G.mass a
  rw [← h.mass_flow a t]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hup i) (h.pos _).le

end Valid

end Mesh

namespace Latitude

variable {n m : ℕ} [NeZero m] {R : ℝ}

omit [NeZero m] in
theorem thermal_weight (hR : 0 < R) (x : Sites n m) :
    (sphere R n m).w x = 2 * Real.pi / m * latitudeCellWeight R n x.1 := by
  change longitude m * weight R x.1 = _
  rw [← weight_integral hR x.1]
  rfl

end Latitude

end Ordered.Charts
