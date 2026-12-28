-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
public import Ordered.Proofs.SmoothingMotion

@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

open scoped Classical

/-- Affine pullback on compactly supported smooth tests. We only use the
zero branch to totalize the map away from the nonsingular parameters. -/
def affinePull (a : MotionCoord) (f : Test) : Test :=
  if ha : a.1.IsInvertible then
    ⟨fun x => f (coord (a.1 (coord.symm x) + a.2)),
      f.contDiff.comp (coord.contDiff.comp
        ((a.1.contDiff.comp coord.symm.contDiff).add contDiff_const)),
      by
        obtain ⟨A, hA⟩ := ha
        rw [← hA]
        exact f.hasCompactSupport.comp_homeomorph
          (coord.symm.toHomeomorph.trans <| A.toHomeomorph.trans <|
            (Homeomorph.addRight a.2).trans coord.toHomeomorph),
      fun _ _ => trivial⟩
  else 0

theorem affinePull_apply {a : MotionCoord} (ha : a.1.IsInvertible) (f : Test) (x : Space) :
    affinePull a f x = f (coord (a.1 (coord.symm x) + a.2)) := by
  unfold affinePull
  rw [dite_eq_left ha]
  rfl

theorem origin_inv : origin.1.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

@[simp] theorem affinePull_origin (f : Test) : affinePull origin f = f := by
  apply TestFunction.ext
  intro x
  rw [affinePull_apply origin_inv]
  change f (coord (coord.symm x + 0)) = f x
  simp

theorem right_inv {a : MotionCoord} (ha : a.1.IsInvertible) (g : O) (h : E) :
    (right g h a).1.IsInvertible :=
  ha.comp (show (lin g).IsInvertible from ⟨g.toContinuousLinearEquiv, rfl⟩)

theorem affinePull_right {a : MotionCoord} (ha : a.1.IsInvertible)
    (g : O) (h : E) (f : Test) :
    affinePull (right g h a) f = pull g h (affinePull a f) := by
  apply TestFunction.ext
  intro x
  rw [affinePull_apply (right_inv ha g h)]
  change f (coord (a.1 (g (coord.symm x)) + (a.1 h + a.2))) =
    affinePull a f (coord (g (coord.symm x) + h))
  rw [affinePull_apply ha, ContinuousLinearEquiv.symm_apply_apply, a.1.map_add, add_assoc]

theorem pull_support {u : ℝ} {f : Test} (hf : f ∈ regionTests (B u)) (g : O) (h : E) :
    pull g h f ∈ regionTests (B (u + ‖h‖)) := by
  intro x hx
  have hf' : move g h x ∈ tsupport f :=
    tsupport_comp_subset_preimage f (move g h).continuous hx
  have ht : coord.symm (coord (g (coord.symm x) + h)) ∈ Metric.ball (0 : E) u := hf hf'
  rw [Metric.mem_ball, dist_zero_right, ContinuousLinearEquiv.symm_apply_apply] at ht
  change coord.symm x ∈ Metric.ball (0 : E) (u + ‖h‖)
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖coord.symm x‖ = ‖g (coord.symm x) + h - h‖ := by rw [add_sub_cancel_right, g.norm_map]
    _ ≤ ‖g (coord.symm x) + h‖ + ‖h‖ := norm_sub_le _ _
    _ < u + ‖h‖ := by gcongr

/-- A common open neighborhood works for *all* smears in the input ball. -/
def Safe (r ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ a ∈ Metric.ball origin ρ, a.1.IsInvertible ∧
    ∀ f ∈ regionTests (B r), affinePull a f ∈ regionTests (B (r + 1/2))

theorem safe_exists (r : ℝ) : ∃ ρ, Safe r ρ := by
  let ε := fun a : MotionCoord => ‖a.1 - origin.1‖
  have hc : Continuous ε := by unfold ε; fun_prop
  have ho : ε origin = 0 := by simp [ε]
  have he : ∀ᶠ a in 𝓝 origin,
      a.1.IsInvertible ∧ ε a < 1 ∧
        r + ‖a.2‖ < (1 - ε a) * (r + 1/2) := by
    refine ((continuous_fst.tendsto origin).eventually origin_inv.eventually_nhds).and
      ((hc.continuousAt.eventually (gt_mem_nhds (by simp [ho]))).and ?_)
    have h₁ : Continuous (fun a : MotionCoord => r + ‖a.2‖) := by fun_prop
    have h₂ : Continuous (fun a : MotionCoord => (1 - ε a) * (r + 1/2)) := by fun_prop
    refine (h₁.tendsto origin).eventually_lt (h₂.tendsto origin) ?_
    change r + ‖(0 : E)‖ < (1 - ε origin) * (r + 1/2)
    rw [ho, norm_zero]
    linarith
  obtain ⟨ρ, hρ, hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ρ, hρ, fun a ha => ?_⟩
  obtain ⟨hi, hsmall, hgap⟩ := hs ha
  refine ⟨hi, fun f hf x hx => ?_⟩
  let y := coord.symm x
  have heq : ⇑(affinePull a f) = f ∘ (fun z => coord (a.1 (coord.symm z) + a.2)) :=
    funext (affinePull_apply hi f)
  rw [heq] at hx
  have hy : coord (a.1 y + a.2) ∈ tsupport f :=
    tsupport_comp_subset_preimage f
      (coord.continuous.comp ((a.1.continuous.comp coord.symm.continuous).add
        continuous_const)) hx
  have hr : coord.symm (coord (a.1 y + a.2)) ∈ Metric.ball (0 : E) r := hf hy
  rw [Metric.mem_ball, dist_zero_right, ContinuousLinearEquiv.symm_apply_apply] at hr
  have hm : ‖a.1 y - y‖ ≤ ε a * ‖y‖ := (a.1 - origin.1).le_opNorm y
  have hn : ‖y‖ ≤ ‖a.1 y + a.2‖ + ‖a.2‖ + ε a * ‖y‖ := by
    calc
      ‖y‖ = ‖(a.1 y + a.2 - a.2) - (a.1 y - y)‖ := by
        rw [add_sub_cancel_right, sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hm)
  change y ∈ Metric.ball (0 : E) (r + 1/2)
  rw [Metric.mem_ball, dist_zero_right]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hsmall.le)
  nlinarith

end Ordered.Smoothing
end
