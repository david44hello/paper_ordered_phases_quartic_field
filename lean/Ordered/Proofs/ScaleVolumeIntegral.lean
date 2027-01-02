-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! Integration and negation for the graph volume norms. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

namespace Volume
variable {I : Type} [Fintype I] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {w : I → ℝ}

lemma neg_eq (w : I → ℝ) (p : ℝ) (x : I → ℝ) : lp w p (-x) = lp w p x := by
  simp only [lp,Pi.neg_apply,abs_neg]

theorem integral_bound (hw : ∀ i, 0 < w i) {F : Ω → I → ℝ} {g : Ω → ℝ}
    (hF : Integrable F μ) (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, lp w (128/7) (F x) ≤ g x) :
    lp w (128/7) (∫ x, F x ∂μ) ≤ ∫ x, g x ∂μ := by
  have : Fact (1 ≤ (128/7:ℝ≥0∞)) :=
    ⟨(ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr (by norm_num)⟩
  let L : (I → ℝ) →L[ℝ] PiLp (128/7) (fun _ : I => ℝ) :=
    LinearMap.toContinuousLinearMap {
      toFun := vec w
      map_add' := by intros; ext; simp [vec,mul_add]
      map_smul' := by intros; ext; simp [vec,mul_left_comm]
    }
  have hn (x : I → ℝ) : ‖L x‖ = lp w (128/7) x := vec_norm hw x
  rw [← hn,← L.integral_comp_comm hF]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [hb] with x hx
  rw [hn]
  exact hx

end Volume

end Ordered.ScaleEvolution
end
