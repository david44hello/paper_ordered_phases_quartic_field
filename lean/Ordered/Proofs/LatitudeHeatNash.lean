-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatEdges
public import Ordered.Proofs.ChartsFlow

/-!
# A uniform discrete Nash inequality on latitude meshes
Apply the slice
inequality to the square, then interpolate by an elementary polynomial.
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

/-- The convention in (rh:heat), with a lower order square norm. -/
def NashTwo (G : Mesh ι) (C : ℝ) : Prop :=
  ∀ x, G.L2sq x ^ 2 ≤ C * G.L1 x ^ 2 * (G.energy x + G.L2sq x)

theorem Valid.interpolate_four (h : G.Valid) (x : ι → ℝ) :
    G.L2sq x ^ 3 ≤ G.L1 x ^ 2 * G.L2sq (fun i => x i ^ 2) := by
  have hA : 0 ≤ G.L1 x := h.mass_nn fun _ => abs_nonneg _
  have hQ : 0 ≤ G.L2sq x := h.mass_nn fun _ => sq_nonneg _
  rcases hA.eq_or_lt with h0 | hp
  · have he : ∀ i, x i = 0 := by
      intro i
      have hle : G.w i * |x i| ≤ G.L1 x :=
        Finset.single_le_sum (f := fun j => G.w j * |x j|)
          (fun j _ => mul_nonneg (h.pos j).le (abs_nonneg _)) (Finset.mem_univ i)
      by_contra hn
      linarith [mul_pos (h.pos i) (abs_pos.mpr hn)]
    simp [L2sq, L1, mass, he]
  let b := G.L2sq x / G.L1 x
  have hb : 0 ≤ b := div_nonneg hQ hp.le
  have he : 3 * b^2 * G.L2sq x ≤ G.L2sq (fun i => x i ^ 2) + 2 * b^3 * G.L1 x := by
    simp only [L2sq, L1, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hs : 3 * b^2 * |x i|^2 ≤ (|x i|^2)^2 + 2*b^3*|x i| := by
      linarith [show 0 ≤ |x i| * (|x i|-b)^2 * (|x i|+2*b) by positivity]
    rw [sq_abs] at hs
    linarith [mul_le_mul_of_nonneg_left hs (h.pos i).le]
  unfold b at he
  field_simp at he
  linarith

theorem Valid.nash_two_of_four (h : G.Valid) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x, G.L2sq (fun i => x i ^ 2) ≤ C * G.L2sq x * (G.energy x + G.L2sq x)) :
    G.NashTwo C := by
  intro x
  have hQ : 0 ≤ G.L2sq x := h.mass_nn fun _ => sq_nonneg _
  have he := h.energy_nn x
  rcases hQ.eq_or_lt with hz | hp
  · rw [← hz]; norm_num; positivity
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ]
  exact (h.interpolate_four x).trans
    ((mul_le_mul_of_nonneg_left (hf x) (sq_nonneg _)).trans_eq (by ring))

end Mesh

namespace Latitude

variable {n m : ℕ} [NeZero m] {R : ℝ}

/-- L⁴ control by the actual forward longitude and meridian form. -/
theorem fourth_power (hR : 1 ≤ R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    (sphere R n m).L2sq (fun i => x i ^ 2) ≤
      3456 * (sphere R n m).L2sq x * ((sphere R n m).energy x + (sphere R n m).L2sq x) := by
  have hp := zero_lt_one.trans_le hR
  let q := (sphere R n m).L2sq x
  let a := merTV R (fun i => x i ^ 2)
  let b := lonTV R (fun i => x i ^ 2)
  let e := edgeEnergy (merC R) (down n m) x
  let f := edgeEnergy (lonC R) (right n m) x
  have hq : 0 ≤ q := (sphere_valid hp n m).mass_nn fun i => sq_nonneg _
  have h₁ : a^2 ≤ 4 * 6 * q * e := merTV_square hp hn x
  have h₂ : b^2 ≤ 4 * 1 * q * f := lonTV_square hp hn x
  have hf : 0 ≤ f := edge_energy_nn (lonC_nn hp) _ _
  rw [energy_eq R hn]
  apply (sobolev hR hn (u := fun i => x i^2) (fun i => sq_nonneg _)).trans
  change 48 * (q+a+b)^2 ≤ 3456 * q * (e+f+q)
  linarith [sq_nonneg (q-a), sq_nonneg (q-b), sq_nonneg (a-b), sq_nonneg q,
    mul_nonneg hq hf]

/-- Uniform in radius and both mesh counts. No relative mesh size restriction. -/
theorem nash (hR : 1 ≤ R) (hn : 2 ≤ n) (m : ℕ) [NeZero m] :
    (sphere R n m).NashTwo 3456 :=
  (sphere_valid (zero_lt_one.trans_le hR) n m).nash_two_of_four
    (by norm_num) (fourth_power hR hn)

end Latitude

end Ordered.Charts
