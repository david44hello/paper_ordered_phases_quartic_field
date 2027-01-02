-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsInput

/-! Consequences of the hypotheses of the row lemma: the mass of one heat slice near a site and the square row of the difference of the two kernels. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

namespace RowInput
open ScaleEvolution

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ}
  {A V M r₁ η₀ η : ℝ} {K ρ : I → I → ℝ}
variable (h : RowInput w L T A V M r₁ η₀ K ρ)
include h

lemma weight (i : I) : 0 ≤ w i := (h.heat.hω i).le
lemma volume_nonneg : 0 ≤ V := (Finset.sum_nonneg fun i _ => h.weight i).trans h.volume

lemma nonneg (hr : 0 ≤ r₁) (i : I) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bounded i i ((h.dist_self i).trans_le hr))

/-- All mass of a slice, for radii below the distance. -/
lemma slice_small (η : ℝ) (n : ℕ) (i : I) :
    ∑ j, close w ρ η i j * Windows.slice T n i j ≤ 4 * Scale.radius n ^ 2 :=
  (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (close_le h.heat ρ η i j)
    (Windows.nonneg h.heat n i j)).trans (Windows.row h.heat n i)

/-- The mass in the near set, for radii above the distance. -/
lemma slice_large (hM : 0 ≤ M) (h0 : 0 < η) (hη : η₀ ≤ η) (h1 : η ≤ 1) (n : ℕ) (i : I) :
    ∑ j, close w ρ η i j * Windows.slice T n i j ≤ 4 * M * η * Scale.radius n :=
  slice_near h.heat hM h0 (fun u hu l => by
    simpa only [close_mul] using h.near u hu η ⟨hη,h1⟩ i l) n i

/-- The difference of the kernels has a small square row, since both kernels have small rows. -/
lemma change_square (hM : 0 ≤ M) (hr : r₁ ≤ 1) (h0 : 0 < η) (hη : η₀ ≤ η) (h1 : η ≤ r₁) (i : I) :
    ∑ j, close w ρ η i j * (K i j - freeResolvent T 1 i j)^2 ≤ 9*M^2*η := by
  have hc := resolvent_near h.heat hM h0 (fun u hu l => by
    simpa only [close_mul] using h.near u hu η ⟨hη,h1.trans hr⟩ i l) i
  have hk := h.reference η ⟨hη,h1⟩ i
  simp only [← close_mul] at hk
  calc
    _ ≤ ∑ j, M*(close w ρ η i j*|K i j|+close w ρ η i j*freeResolvent T 1 i j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [close_mul,close_mul,close_mul]
      split
      · rename_i hj
        have hw := h.weight j
        have hb := h.bounded i j (hj.trans h1)
        have ht : |K i j-freeResolvent T 1 i j| ≤ |K i j|+freeResolvent T 1 i j :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (freeResolvent_nonneg h.heat i j)])
        calc
          _ = w j*((|K i j-freeResolvent T 1 i j|) * (|K i j-freeResolvent T 1 i j|)) := by
            rw [← sq_abs]
            ring
          _ ≤ w j*(M*(|K i j|+freeResolvent T 1 i j)) := by gcongr
          _ = _ := by ring
      · exact (by simp : (0:ℝ) = M*(0+0)).le
    _ = M*(∑ j, close w ρ η i j*|K i j|+∑ j, close w ρ η i j*freeResolvent T 1 i j) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ M*(M*η+8*M*η) := by gcongr
    _ = _ := by ring

end RowInput

end Ordered.Profile.Built
end
