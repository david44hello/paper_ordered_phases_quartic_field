-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar
public import Ordered.Proofs.LatitudeGeoBlocksAverage
public import Ordered.Proofs.LatitudeGeoBlocksNet
public import Ordered.Proofs.LatitudeGeoBlocksSum

/-! A Poincaré inequality on blocks of diameter 2r which do not depend on the mesh. Two labels of one block are moved inward along a common axis, joined there by a box path, and moved back. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The scale r is at least the mesh. The blocks are fixed subsets of the coordinate box. -/
theorem folded_blocks (C : ℝ) : ∃ Q r₀ : ℝ, 1 ≤ Q ∧ 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
    ∃ (m : ℕ) (b : Coordinates → Fin m), Measurable b ∧
      (∀ j, r^3 ≤ Q * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real {x | b x = j}) ∧
      ∀ n, mesh n ≤ r → ∀ (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (u : Y.I → ℝ),
        ∫ x, (u (Y.vertex x) - ⨍ y in {y | b y = b x}, u (Y.vertex y)
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) ^ 2
            ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT) ≤ Q * r^2 * Y.G.energy u := by
  have hR := P.radius_pos
  let A := 16000 * C^2 * 1790115600
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨16000 + A,P.R/300,by linarith,by positivity,fun r hr hr' => ?_⟩
  obtain ⟨m,b,hb,hv,hd⟩ := P.exists_blocks a hℓ hT hr (by linarith : r ≤ P.R)
  refine ⟨m,b,hb,fun j => (hv j).trans
    (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg),fun n hn Y u => ?_⟩
  have hm := mesh_pos n
  have hC := Y.nonneg_const (0,0,0)
  have hE := Y.valid.energy_nn u
  have hrel : ∀ x y, b x = b y → Y.close r (Y.cells.site x) (Y.cells.site y) := by
    intro x y h
    obtain ⟨h1,h2⟩ := hd x y h
    refine ⟨(Y.side x).trans (h1.trans (Y.side y).symm),?_⟩
    have n1 := Y.near x
    have n2 := Y.near y
    rw [← dist_eq_norm] at n1 n2 h2 ⊢
    have t1 := dist_triangle4 (lattice n (Y.site (Y.cells.site x))) (P.place a x) (P.place a y)
      (lattice n (Y.site (Y.cells.site y)))
    rw [dist_comm (lattice n (Y.site (Y.cells.site x))) (P.place a x)] at t1
    change dist (P.place a x) (lattice n (Y.site (Y.cells.site x))) ≤ _ at n1
    change dist (P.place a y) (lattice n (Y.site (Y.cells.site y))) ≤ _ at n2
    linarith
  have hf : ∀ i j, 0 ≤ if Y.close r i j then (u i - u j)^2 else 0 := fun i j => by
    split_ifs <;> positivity
  have hsum : ∑ i, Y.G.w i * ∑ j, Y.G.w j * (if Y.close r i j then (u i - u j)^2 else 0) ≤
      (C * mesh n ^ 3)^2 * ∑ i, ∑ j, if Y.close r i j then (u i - u j)^2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, mul_assoc]
    refine mul_le_mul (Y.upper i) ?_ (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Y.valid.pos j).le (hf i j)) (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Y.upper j) (hf i j)
  have h1 := Y.cells.block_pairs hb hr hv Y.exact (by norm_num) u (Y.close r) hrel
  calc
    _ ≤ 16000 / r^3 * ((C * mesh n ^ 3)^2 * (1790115600 * r^5 / mesh n ^ 6 * Y.G.energy u)) :=
      h1.trans (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
        (Y.close_sum hn hr' u) (by positivity))) (by positivity))
    _ = A * r^2 * Y.G.energy u := by unfold A; field_simp
    _ ≤ _ := by gcongr; linarith

end Ordered.Charts.Physical
end
