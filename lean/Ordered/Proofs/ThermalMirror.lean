-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalReverse
public import Ordered.Proofs.ThermalFaces

/-! Reflection positivity for unbounded site-linear functions on an
even periodic graph. A predictor on the two fixed end planes is left
unchanged by the reflection. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.ThermalTrace
open Thermal Skeleton

variable {I : Type} [Fintype I] [DecidableEq I] {m N : ℕ} [NeZero N]
  {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ} (a : TimeAction N ε w lam L) (r : I → ℝ)

def system : Prediction.System (ZMod N × I) where
  w := prodWeight N ε w
  L := prodLapMat N ε L
  r := fun z => r z.2
  k := fun z => lam z.2
  volume := prodWeight_pos a.step a.vol
  coupling_pos z := a.coupling z.2
  off := (prodLapMat_is_GraphLaplacian (ε := ε) a.length a.spatial).off_diag_nonpos

def front (F : Action.Test I m) (X : ZMod N × I → ℝ) :=
  F (endpoints (m+1) X) (inside m 0 X)

def rear (F : Action.Test I m) (X : ZMod N × I → ℝ) :=
  F (endpoints (m+1) X) (Action.back (inside m (m+1) X))

theorem formula (hN : N = m+1+(m+1)) (F G : Action.Test I m)
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G)) :
    (∫ X, front F X * rear G X ∂(system a r).law) =
      (ofTime a r r 0).form F G / a.Z r r 0 := by
  let D := ofTime a r r 0
  have hw : Skeleton.weight (prodWeight N ε w) (prodLapMat N ε L)
      (fun z => r z.2) (fun z => lam z.2) = a.model.weight (TimeAction.segment N r r 0) := by
    rw [Skeleton.weight_gas _ _ _ _ (prodWeight_pos a.step a.vol)
      (prodLapMat_is_GraphLaplacian a.length a.spatial) (fun z => a.coupling z.2)]
    rw [show TimeAction.segment N r r 0 = (fun z => r z.2) by ext; simp [TimeAction.segment]]
    rfl
  have h := split_volume (I := I) hN
  have he : (∫ X : ZMod N × I → ℝ, D.integrand F G (split m X)) = D.form F G := by
    rw [← integral_map h.measurable.aemeasurable
      (D.integrand_meas hf hg).aestronglyMeasurable,h.map_eq]
    rfl
  unfold Prediction.System.law
  rw [← Skeleton.mean_gibbs _ _ _ _ (system a r).volume (system a r).coupling_pos]
  change Skeleton.mean (prodWeight N ε w) (prodLapMat N ε L) (fun z => r z.2)
    (fun z => lam z.2) _ = _
  rw [Skeleton.mean,Skeleton.Z,hw,← he]
  congr 1
  apply integral_congr_ae
  filter_upwards with X
  rw [factor,arc_split _ hN]
  rfl

theorem positive (hN : N = m+1+(m+1)) (F : Action.Test I m)
    (hf : Measurable (Function.uncurry F)) :
    0 ≤ ∫ X, front F X * rear F X ∂(system a r).law := by
  rw [formula a r hN F F hf hf]
  exact div_nonneg ((ofTime a r r 0).form_pos _ hf) (a.pos r r 0).le

theorem exchange (hN : N = m+1+(m+1)) (F G : Action.Test I m)
    (hf : Measurable (Function.uncurry F)) (hg : Measurable (Function.uncurry G)) :
    (∫ X, front F X * rear G X ∂(system a r).law) =
      ∫ X, front G X * rear F X ∂(system a r).law := by
  rw [formula a r hN F G hf hg,formula a r hN G F hg hf,
    Action.form_swap _ F G hf hg]

theorem polynomial {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h : ∀ t : ℝ, 0 ≤ p + 2*t*q + t^2*r) : q^2 ≤ p*r := by
  rcases hr.eq_or_lt with he|he
  · subst r
    rw [mul_zero]
    by_contra! hx
    have hq : q ≠ 0 := by intro h0; simp [h0] at hx
    have h' := h (-(p+1)/q)
    rw [mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ hq] at h'
    linarith
  have h' := mul_nonneg (h (-q/r)) hr
  field_simp at h'
  linarith

end Ordered.ThermalTrace
end
