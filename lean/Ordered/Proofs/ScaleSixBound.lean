-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSixPoint

/-! The six-point identity estimates the derivative in a weighted volume norm using values within three steps of the base point. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace SixPoint
variable {w : I → ℝ} {p t U : ℝ}

theorem estimate (hw : ∀ i, 0 < w i) (hp : 1 ≤ p) (ht : 0 < t) (hU : 0 ≤ U)
    (F : ℝ → I → ℝ) (z : I → ℝ)
    (he : ∀ i, 60*t*z i = stencil (fun a => F a i) t)
    (h : ∀ a : ℝ, |a| ≤ 3*t → Volume.lp w p (F a) ≤ U) :
    t * Volume.lp w p z ≤ 2*U := by
  let d (v : ℝ) := F v - F (-v)
  have hd (a : ℝ) (ha : |a| ≤ 3*t) : Volume.lp w p (d a) ≤ 2*U :=
    (Site.sub_norm hw hp _ _).trans ((add_le_add (h a ha)
      (h (-a) (by rw [abs_neg]; exact ha))).trans_eq (two_mul U).symm)
  have hh (b : ℝ) (hb : 0 ≤ b) (a : ℝ) (ha : |a| ≤ 3*t) :
      Volume.lp w p (fun i => b*d a i) ≤ b*(2*U) := by
    rw [Volume.scale hw (zero_lt_one.trans_le hp) hb]
    exact mul_le_mul_of_nonneg_left (hd a ha) hb
  let x := fun i => 45*d t i
  let y := fun i => 9*d (2*t) i
  have h1 : Volume.lp w p x ≤ 45*(2*U) := hh 45 (by norm_num) t (by rw [abs_of_pos ht]; linarith)
  have h2 : Volume.lp w p y ≤ 9*(2*U) := hh 9 (by norm_num) (2*t)
    (by rw [abs_of_pos (by positivity : 0 < 2*t)]; linarith)
  have h3 := hd (3*t) (abs_of_pos (by positivity : 0 < 3*t)).le
  have h4 := (Volume.add hw hp (x-y) (d (3*t))).trans
    (add_le_add ((Site.sub_norm hw hp x y).trans (add_le_add h1 h2)) h3)
  have heq : x-y+d (3*t) = fun i => 60*t*z i := funext fun i => (he i).symm
  rw [heq,Volume.scale hw (zero_lt_one.trans_le hp) (by positivity : 0 ≤ 60*t)] at h4
  linarith only [h4,hU]

end SixPoint

end Ordered.ScaleEvolution
end
