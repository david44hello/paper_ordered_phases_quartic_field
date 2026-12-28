-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Ordered.Model
public import Ordered.Proofs.SmoothingKernel

@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-! Euclidean motion acts on affine parameters by right composition.
The linear part preserves the operator norm. The shear in the translation
coordinate preserves Lebesgue measure separately on each fibre. -/

abbrev Mat := E →L[ℝ] E

def lin (g : O) : Mat := g.toContinuousLinearEquiv.toContinuousLinearMap

def compose (a y : MotionCoord) : MotionCoord :=
  (a.1.comp y.1, a.1 y.2 + a.2)

theorem continuous_compose : Continuous (fun p : MotionCoord × MotionCoord =>
    compose p.1 p.2) := by
  unfold compose
  fun_prop

def right (g : O) (h : E) (a : MotionCoord) : MotionCoord :=
  compose a (pose g h)

private def rot (g : O) : Mat ≃L[ℝ] Mat :=
  g.symm.toContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ E)

private theorem rot_apply (g : O) (A : Mat) : rot g A = A.comp (lin g) := by
  ext x
  rfl

private theorem rot_preserves (g : O) (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    MeasurePreserving (rot g) μ μ := by
  have hm := (rot g).continuous.measurable
  let K : TopologicalSpace.PositiveCompacts Mat :=
    ⟨⟨Metric.closedBall 0 1, isCompact_closedBall _ _⟩,
      ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩⟩
  have hpre : rot g ⁻¹' (K : Set Mat) = K := by
    ext A
    change rot g A ∈ Metric.closedBall (0 : Mat) 1 ↔ A ∈ Metric.closedBall (0 : Mat) 1
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right,
      rot_apply, show ‖A.comp (lin g)‖ = ‖A‖ from
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv A g]
  let := (rot g).isAddHaarMeasure_map μ
  refine ⟨hm, ?_⟩
  exact (Measure.addHaarMeasure_unique (μ.map (rot g)) K).trans (by
    rw [Measure.map_apply hm K.isCompact.measurableSet, hpre]
    exact (Measure.addHaarMeasure_unique μ K).symm)

abbrev da : Measure MotionCoord := (Measure.addHaar : Measure Mat).prod volume

theorem right_preserves (g : O) (h : E) : MeasurePreserving (right g h) da da := by
  have hrot := rot_preserves g Measure.addHaar
  have eq : right g h = fun p : MotionCoord => (rot g p.1, p.1 h + p.2) := by
    funext p
    rw [rot_apply]
    rfl
  rw [eq]
  refine hrot.skew_product (g := fun A b => A h + b) ?_ ?_
  · exact (show Continuous (fun p : MotionCoord => p.1 h + p.2) by fun_prop).measurable
  · exact .of_forall fun A => (measurePreserving_add_left volume (A h)).map_eq

/-- Transpose is linear over the reals and gives a polynomial extension of
the inverse rotation off the orthogonal group. -/
def transpose : Mat →L[ℝ] Mat where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' := by intro c A; simp
  cont := ContinuousLinearMap.adjoint.continuous

def undo (d : E) (y a : MotionCoord) : MotionCoord :=
  let A := a.1.comp (transpose y.1)
  (A, a.2 - A (y.2 + d))

theorem smooth_undo (d : E) : ContDiff ℝ ∞ (undo d).uncurry := by
  unfold Function.uncurry undo
  fun_prop

theorem undo_right (d : E) (g : O) (h : E) (a : MotionCoord) :
    undo d (pose g h) (right g (h + d) a) = a := by
  have hlin : (a.1.comp (lin g)).comp (transpose (lin g)) = a.1 := by
    have hadj : transpose (lin g) = lin g.symm := g.adjoint_eq_symm
    rw [hadj]
    apply ContinuousLinearMap.ext
    intro x
    change a.1 (g (g.symm x)) = a.1 x
    rw [g.apply_symm_apply]
  change ((a.1.comp (lin g)).comp (transpose (lin g)),
    (a.1 (h + d) + a.2) - ((a.1.comp (lin g)).comp (transpose (lin g))) (h + d)) = a
  rw [hlin, add_sub_cancel_left]

theorem integral_right (g : O) (h : E) (f : MotionCoord → ℝ) :
    (∫ a, f (right g h a) ∂da) = ∫ a, f a ∂da := by
  refine (right_preserves g h).integral_comp ?_ f
  have hi : Function.LeftInverse (undo 0 (pose g h)) (right g h) :=
    fun a => by simpa using undo_right 0 g h a
  have hc : Continuous (undo 0 (pose g h)) :=
    (smooth_undo 0).continuous.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (right g h) :=
    continuous_compose.comp (continuous_id.prodMk continuous_const)
  exact (hi.isClosedEmbedding hc hr).measurableEmbedding

/-- The smoothed observable has a smooth extension to the ambient motion
coordinates for every bounded measurable reading. The compact integration
set is the image of the two compact sets under affine composition. -/
theorem motion_chart (φ : ContDiffBump origin) (d : E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : MotionCoord → ℝ, Measurable w →
      (∀ a, w a ∈ Icc (0 : ℝ) 1) →
      ∃ f : MotionCoord → ℝ, ContDiffOn ℝ ∞ f (Metric.ball origin 1) ∧
        (∀ g h, pose g h ∈ Metric.ball origin 1 →
          f (pose g h) = ∫ a, φ.normed da a * w (right g (h + d) a) ∂da) ∧
        ∀ y ∈ Metric.ball origin 1, ‖fderiv ℝ f y‖ ≤ M ∧
          ∀ u v : MotionCoord, ‖fderiv ℝ (fderiv ℝ f) y u v‖ ≤ M * ‖u‖ * ‖v‖ := by
  let L := Metric.closedBall origin 1
  let j := fun p : MotionCoord × MotionCoord => compose p.1 (p.2.1, p.2.2 + d)
  let K := j '' (tsupport (φ.normed da) ×ˢ L)
  have hL : IsCompact L := isCompact_closedBall _ _
  have hj : Continuous j := continuous_compose.comp
    (show Continuous (fun p : MotionCoord × MotionCoord => (p.1, (p.2.1, p.2.2 + d)))
      by fun_prop)
  have hK : IsCompact K := (IsCompact.prod φ.hasCompactSupport_normed hL).image hj
  let k := fun y a => φ.normed da (undo d y a)
  have hk : ContDiff ℝ ∞ k.uncurry := φ.contDiff_normed.comp (smooth_undo d)
  obtain ⟨M, hM, hbound⟩ := uniform_smooth_integral hk hK hL da
  refine ⟨M, hM, fun w hw hb => ?_⟩
  obtain ⟨ν, hν, he⟩ := weight_measure da hw hb
  obtain ⟨hd, hdb⟩ := hbound ν hν
  refine ⟨_, hd.contDiffOn, ?_, fun y hy => hdb y (Metric.ball_subset_closedBall hy)⟩
  intro g h hp
  rw [he K hK.measurableSet, ← integral_indicator hK.measurableSet,
    ← integral_right g (h + d)]
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  dsimp only [k]
  classical
  rw [indicator_apply, undo_right]
  split
  · rfl
  · rename_i ha
    have hz : φ.normed da a = 0 := by
      by_contra hn
      exact ha ⟨(a, pose g h), ⟨subset_tsupport _ hn, Metric.ball_subset_closedBall hp⟩, rfl⟩
    rw [hz, zero_mul]

end Ordered.Smoothing
end
