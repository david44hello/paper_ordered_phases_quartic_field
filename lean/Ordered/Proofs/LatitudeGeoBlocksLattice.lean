-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoChart

/-! The six lattice steps, and bounds for the conductances of the folded mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical
namespace Ordered.Charts.Physical

theorem lattice_apply (n : ℕ) (z : Site) (k : Fin 3) : lattice n z k = mesh n * z k := rfl

theorem lattice_add (n : ℕ) (z w : Site) : lattice n (z+w) = lattice n z + lattice n w := by
  ext k
  rw [PiLp.add_apply, lattice_apply, lattice_apply, lattice_apply, Pi.add_apply]
  push_cast
  ring

theorem lattice_sub (n : ℕ) (z w : Site) : lattice n (z-w) = lattice n z - lattice n w := by
  ext k
  rw [PiLp.sub_apply, lattice_apply, lattice_apply, lattice_apply, Pi.sub_apply]
  push_cast
  ring

theorem norm_sq (z : E) : ‖z‖^2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A displacement with smaller coordinates is shorter. -/
theorem lattice_mono (n : ℕ) {s t : Site} (h : ∀ k, |t k| ≤ |s k|) : ‖lattice n t‖ ≤ ‖lattice n s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq, norm_sq]
  have hk : ∀ k, lattice n t k ^ 2 ≤ lattice n s k ^ 2 := by
    intro k
    rw [lattice_apply, lattice_apply, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact_mod_cast sq_le_sq.mpr (h k)
  linarith [hk 0, hk 1, hk 2]

def step (p : Fin 3 × Bool) : Site := Pi.single p.1 (if p.2 then 1 else -1)
def signedAxis (p : Fin 3 × Bool) : E := EuclideanSpace.single p.1 (if p.2 then 1 else -1)

theorem signedAxis_norm (p : Fin 3 × Bool) : ‖signedAxis p‖ = 1 := by
  rw [signedAxis, PiLp.norm_single]
  split_ifs <;> simp

theorem lattice_steps (n m : ℕ) (p : Fin 3 × Bool) :
    lattice n (m • step p) = (m * mesh n) • signedAxis p := by
  ext k
  rw [lattice_apply, PiLp.smul_apply, signedAxis, step, PiLp.single_apply, Pi.smul_apply,
    Pi.single_apply]
  rcases p with ⟨i,s⟩
  by_cases h : k = i <;> cases s <;> simp [h] <;> ring

theorem lattice_step (n : ℕ) (p : Fin 3 × Bool) : ‖lattice n (step p)‖ = mesh n := by
  have h := lattice_steps n 1 p
  rw [one_smul, Nat.cast_one, one_mul] at h
  rw [h, norm_smul, signedAxis_norm, mul_one, Real.norm_of_nonneg (mesh_pos n).le]

theorem adj_iff (x y : Site) : adj x y ↔ ∃ p, y = x + step p := by
  constructor
  · rintro ⟨i,h,h'⟩
    rcases h with h | h
    · refine ⟨(i,true),funext fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp [step, h]
      · simp [step, h' k hk, hk]
    · refine ⟨(i,false),funext fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp [step, h, sub_eq_add_neg]
      · simp [step, h' k hk, hk]
  · rintro ⟨⟨i,s⟩,rfl⟩
    refine ⟨i,?_,fun j hj => by simp [step, hj]⟩
    cases s
    · right; simp [step, sub_eq_add_neg]
    · left; simp [step]

theorem adj_dist (n : ℕ) {x y : Site} (h : adj x y) : ‖lattice n y - lattice n x‖ = mesh n := by
  obtain ⟨p,rfl⟩ := (adj_iff x y).mp h
  rw [lattice_add, add_sub_cancel_left, lattice_step]

variable (P : Physical) {v : E} {a : Motion.Axes v} {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem conformal_bounds (b : Bool) {z : E} (hz : z ∈ P.shell) :
    1/5 ≤ P.conformal (P.smoothFactor ℓ hℓ hT) b z ∧
      P.conformal (P.smoothFactor ℓ hℓ hT) b z ≤ 25 := by
  have hr := P.radius_pos
  have hf := P.smooth_bounds hℓ hT (P.heightTime b ‖z‖)
  have hn : 0 < ‖z‖ := hr.trans_le hz.1
  unfold conformal
  constructor
  · rw [le_div_iff₀ hn]
    nlinarith [hz.2, mul_le_mul_of_nonneg_right hf.1 hr.le]
  · rw [div_le_iff₀ hn]
    exact mul_le_mul hf.2 hz.1 hr.le (by norm_num)

namespace Folded
variable {P hℓ hT} {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)

theorem in_shell (i : Y.I) : lattice n (Y.site i) ∈ P.shell := (Y.member _ _).mp ⟨i,rfl,rfl⟩

theorem edge_lower {i j : Y.I} (hc : Y.copy i = Y.copy j) (h : adj (Y.site i) (Y.site j)) :
    mesh n / 5 ≤ Y.G.c i j := by
  rw [Y.same i j hc, ite_eq_left h, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (mesh_pos n).le
  rw [sq]
  exact mul_le_mul (P.conformal_bounds hℓ hT _ (Y.in_shell i)).1
    (P.conformal_bounds hℓ hT _ (Y.in_shell j)).1 (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 1/5).trans (P.conformal_bounds hℓ hT _ (Y.in_shell i)).1)

theorem edge_upper (i j : Y.I) : Y.G.c i j ≤ 25 * mesh n := by
  have hm := mesh_pos n
  by_cases hc : Y.copy i = Y.copy j
  · rw [Y.same i j hc]
    split_ifs
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩) hm.le
      rw [sq]
      have hj := P.conformal_bounds hℓ hT (Y.copy j) (Y.in_shell j)
      exact mul_le_mul (P.conformal_bounds hℓ hT _ (Y.in_shell i)).2 hj.2
        ((by norm_num : (0:ℝ) ≤ 1/5).trans hj.1) (by norm_num)
    · positivity
  · rw [Y.cross i j hc]
    split_ifs
    · linarith
    · positivity

theorem unit (i : Y.I) : Y.cells.density i = 1 := Y.exact i

/-- The number of labels is at most a constant over the mesh volume. -/
theorem count : (Fintype.card Y.I : ℝ) * mesh n ^ 3 ≤
    C * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real univ := by
  have h : (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real univ = ∑ i, Y.G.w i := by
    have hs := Y.cells.sum_eq (fun _ => 1)
    simp only [Y.exact, mul_one, integral_const, smul_eq_mul] at hs
    exact hs
  rw [h, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => Y.lower i

include Y in
theorem nonneg_const (x : Coordinates) : 0 ≤ C := by
  by_contra! h
  have h3 : 0 < mesh n ^ 3 := pow_pos (mesh_pos n) 3
  nlinarith [Y.lower (Y.vertex x), Y.valid.pos (Y.vertex x)]

end Folded
end Ordered.Charts.Physical
end
