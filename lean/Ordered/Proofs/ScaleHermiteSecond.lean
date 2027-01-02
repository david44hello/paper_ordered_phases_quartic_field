-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermiteRule

/-! The second scale action is the averaged quadratic term minus half the variance of the quartic. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

theorem algebra {u w : (I → ℝ) → ℝ} (hu : Integrable u μ)
    (hu2 : Integrable (fun z => u z^2) μ) (hw : Integrable w μ) :
    1/2 * ((∫ z, u z ∂μ) * (∫ z, u z ∂μ)) +
        (-1) * (∫ z, expCoefficient₂ (u z) (w z) ∂μ) =
      (∫ z, w z ∂μ) - (∫ z, (u z - ∫ t, u t ∂μ)^2 ∂μ)/2 := by
  let a := ∫ z, u z ∂μ
  have hi : Integrable (fun z => 2 * u z * a) μ := (hu.const_mul 2).mul_const a
  have hj : Integrable (fun z => u z^2 - 2*u z*a) μ := hu2.sub hi
  simp only [expCoefficient₂,sub_sq]
  rw [integral_sub (hu2.div_const 2) hw,integral_div,
    integral_add hj (integrable_const _),integral_sub hu2 hi,integral_mul_const,
    integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold a
  ring

theorem second_action (M : Modes (I → ℝ) I) (g : Scale.Graph I) {s : ℝ}
    (hs : 0 ≤ s) (x : I → ℝ) :
    M.atScale ((Action.sites g).R M (white I)) s x = (graph M g s).Rfield x := by
  let A := Action.sites g
  let a := (x,M.amp s)
  let u := fun z => A.U (shift M.b a z)
  let w := fun z => A.W (shift M.b a z)
  have h := white_standard I
  have h1 : Test u := (A.quartic.translate M.b).right a
  have h2 : Test w := (A.quadratic.translate M.b).right a
  have he : (fun i t => shift M.b a t i) = Scale.Graph.shifted x (noise M s) := by
    funext i t
    unfold a
    rw [shift_read]
    simp [Scale.Graph.shifted,noise,read]
  rw [Scale.Graph.Rfield_eq (law M h hs) x,← he]
  exact algebra (h.moment _ h1) (h.moment _ (h1.pow 2)) (h.moment _ h2)

end Site

end Ordered.ScaleEvolution
end
