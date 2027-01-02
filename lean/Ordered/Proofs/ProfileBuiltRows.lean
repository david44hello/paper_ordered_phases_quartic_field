-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsFourth
public import Ordered.Proofs.ProfileBuiltRowsTriangle
public import Ordered.Proofs.ProfileBuiltRowsOdd

/-! The row lemma. A reference kernel K which differs from the compact resolvent C by a bounded kernel has the same fourth and triangle rows up to the diagonal correction, with a small error at small distance. The three main theorems do not use the row lemma itself, only heat estimates from this file and its imports. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal


/-- The constant depends on A, M, r₁ only. The bound is linear in the volume V. -/
theorem row_lemma (A M r₁ : ℝ) (hr : r₁ ∈ Ioc (0:ℝ) 1) : ∃ c : ℝ, ∀ (V : ℝ) (I : Type) [Fintype I]
    (w : I → ℝ) (L : I → I → ℝ) (T : ℝ → I → I → ℝ) (η₀ : ℝ) (K ρ : I → I → ℝ),
    RowInput w L T A V M r₁ η₀ K ρ → ∀ η : ℝ, 0 < η → η₀ ≤ η → η ≤ r₁ →
      let C := freeResolvent T 1
      (∑ i, w i * |∑ j, if ρ i j ≤ η then
        w j * (K i j^4 - C i j^4 - 4*(K i i - C i i)*K i j^3) else 0| ≤ c * V * η^(1/4:ℝ)) ∧
      (∑ i, w i * |∑ j, ∑ l, if ρ i j ≤ η ∧ ρ j l ≤ η ∧ ρ l i ≤ η then
        w j * w l * (K i j^2*K j l^2*K l i^2 - C i j^2*C j l^2*C l i^2) else 0| ≤ c * V * η^(1/4:ℝ)) ∧
      ∀ u f : I → ℝ, (∀ i, |u i| ≤ M) → (∀ i, f i ∈ Icc 1 M) →
        (∀ i j, ρ i j ≤ r₁ → |u i - u j| ≤ M*ρ i j ∧ |f i - f j| ≤ M*ρ i j) →
        |∑ i, ∑ j, if ρ i j ≤ η then w i * w j * (u i * (f i/f j - 1)) * C i j^4 else 0| ≤
          c * V * η^(1/4:ℝ) := by
  refine ⟨|Rows.fourthBound A M|+|Rows.triangleBound A M|+|Rows.oddBound A M|,?_⟩
  intro V I _ w L T η₀ K ρ h η h0 hη h1
  dsimp only
  have hV := h.volume_nonneg
  have he : η^(1/4:ℝ) = Rows.root η := by
    rw [Rows.root,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul h0.le]
    norm_num
  rw [he]
  have hs := (Rows.root_pos h0).le
  have a1 := abs_nonneg (Rows.fourthBound A M)
  have a2 := abs_nonneg (Rows.triangleBound A M)
  have a3 := abs_nonneg (Rows.oddBound A M)
  have hc {x y : ℝ} (hx : x ≤ y) : x*V*Rows.root η ≤ y*V*Rows.root η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hV) hs
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · simp only [Finset.univ_eq_empty,Finset.sum_empty,abs_zero]
    exact ⟨by positivity,by positivity,fun _ _ _ _ _ => by positivity⟩
  have hM := h.nonneg hr.1.le i
  exact ⟨(Rows.fourth_row h hr.2 h0 hη h1 hM).trans (hc ((le_abs_self _).trans (by linarith))),
    (Rows.triangle_row h hr.2 h0 hη h1 hM).trans (hc ((le_abs_self _).trans (by linarith))),
    fun u f hu hf hl => (Rows.odd_row h hr.2 h0 hη h1 hM hu hf hl).trans
      (hc ((le_abs_self _).trans (by linarith)))⟩

end Ordered.Profile.Built
end
