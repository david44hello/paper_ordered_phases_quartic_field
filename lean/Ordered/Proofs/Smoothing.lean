-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Lift
public import Ordered.Proofs.SmoothingRealization
public import Ordered.Proofs.SmoothingJet
public import Ordered.Proofs.SmoothingVersion
public import Ordered.Proofs.SmoothingAverage

@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-! ## Section 25, approximation by motion-smooth observables

The target is `smoothing`. Use a normalized bump in the vector space of
affine maps with support in a neighborhood of the identity consisting of
invertible maps. Right composition by a Euclidean motion preserves the
product Haar measure. Moving that composition onto the bump gives a smooth
extension in ambient motion coordinates, with derivative bounds independent
of the field.

Two versions are used for different purposes. The observable on the full
product is measurable by simple approximation of the parameter. The law is
realized on fields whose local evaluations are Lipschitz for the three-jet
norm. On those fields continuity identifies the measurable version with
the true cylinder throughout every required motion chart. -/

open scoped Classical

theorem right_undo (g : O) (h : E) (a : MotionCoord) :
    right g h (undo 0 (pose g h) a) = a := by
  have hadj : transpose (lin g) = lin g.symm := g.adjoint_eq_symm
  have hlin : (a.1.comp (lin g.symm)).comp (lin g) = a.1 := by
    apply ContinuousLinearMap.ext
    intro x
    change a.1 (g.symm (g x)) = a.1 x
    rw [g.symm_apply_apply]
  change ((a.1.comp (transpose (lin g))).comp (lin g),
    (a.1.comp (transpose (lin g))) h + (a.2 - (a.1.comp (transpose (lin g))) (h+0))) = a
  rw [hadj, hlin, add_zero, add_sub_cancel]

theorem shift_act (d : E) (g : O) (h : E) (X : Field) :
    shift d (act g h X) = act g (h+d) X := by
  funext f
  change X (pull g h (translateTest (-coord d) f)) = X (pull g (h+d) f)
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (coord (g (coord.symm x) + h) + -(-coord d)) =
    f (coord (g (coord.symm x) + (h + d)))
  rw [neg_neg, ← map_add, add_assoc]

variable {ρ r R : ℝ} {P : State} {X : Field} {a : MotionCoord}
    {I : Finset ↥(regionTests (B r))} {g : (↥I → ℝ) → ℝ}

def orbit (I : Finset ↥(regionTests (B r))) (g : (↥I → ℝ) → ℝ)
    (X : Field) (a : MotionCoord) : ℝ :=
  g (fun i => X (affinePull a i.val.val))

@[simp] theorem orbit_origin : orbit I g X origin = Lift.cylinder I g X := by
  simp only [orbit, affinePull_origin]
  rfl

/-- Truncation localizes all simple-function evaluations, even on
exceptional inputs to the measurable version. -/
def localOrbit (ρ : ℝ) (I : Finset ↥(regionTests (B r))) (g : (↥I → ℝ) → ℝ)
    (X : Field) (a : MotionCoord) : ℝ :=
  if a ∈ Metric.ball origin ρ then orbit I g X a else 0

def mollify (ρ : ℝ) (I : Finset ↥(regionTests (B r))) (g : (↥I → ℝ) → ℝ)
    (φ : ContDiffBump origin) (X : Field) : ℝ :=
  average φ (version (localOrbit ρ I g) X)

theorem mollify_measurable (hs : Safe r ρ) (hg : Continuous g) (φ : ContDiffBump origin) :
    Measurable[regionSigma (B (r + 1/2))] (mollify ρ I g φ) := by
  let _ : MeasurableSpace Field := regionSigma (B (r + 1/2))
  have hm (a : MotionCoord) : Measurable (fun Y : Field => localOrbit ρ I g Y a) := by
    by_cases ha : a ∈ Metric.ball origin ρ
    · simp only [localOrbit, ite_eq_left ha, orbit]
      apply hg.measurable.comp
      apply Measurable.of_eval
      intro i
      let j : ↥(regionTests (B (r + 1/2))) :=
        ⟨affinePull a i.val.val, (hs.2 a ha).2 _ i.val.property⟩
      exact (measurable_pi_apply (X := fun _ => ℝ) j).comp
        (comap_measurable (observe (B (r + 1/2))))
    · simp only [localOrbit, ite_eq_right ha]
      exact measurable_const
  have h : Measurable (Function.uncurry (fun Y a =>
      φ.normed da a * version (localOrbit ρ I g) Y a)) :=
    (φ.continuous_normed.measurable.comp measurable_snd).mul
      (version_measurable (F := localOrbit ρ I g) hm)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem mollify_bound (φ : ContDiffBump origin) (X : Field) :
    |mollify ρ I g φ X| ≤ 1 := average_bound φ (version_mem _ _)

/-- For a genuine local field, ordinary continuity in the three-jet norm
implies continuity of the observed cylinder on each relevant affine orbit. -/
theorem orbit_continuousAt (hg : Continuous g)
    (hX : X ∈ localFields (B R)) (hi : a.1.IsInvertible)
    (hw : ∀ᶠ b in 𝓝 a, ∀ f ∈ regionTests (B r), affinePull b f ∈ regionTests (B R)) :
    ContinuousAt (orbit I g X) a := by
  obtain ⟨C, hc⟩ := hX
  apply hg.continuousAt.comp (f := fun b i => X (affinePull b i.val.val))
  rw [ContinuousAt, tendsto_pi_nhds]
  intro i
  let f := i.val.val
  have h := (tendsto_iff_dist_tendsto_zero.mp (continuousAt_jet_affinePull f a hi).tendsto).const_mul C
  rw [mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hw] with b hb
  exact hc ⟨affinePull b f, hb _ i.val.property⟩
    ⟨affinePull a f, hw.self_of_nhds _ i.val.property⟩

theorem orbit_right (hi : a.1.IsInvertible) (q : O) (h : E) :
    orbit I g (act q h X) a = orbit I g X (right q h a) := by
  unfold orbit act
  simp only [affinePull_right hi]

theorem orbit_moved_continuousAt (hs : Safe r ρ) (hg : Continuous g)
    (hX : X ∈ localFields (B R)) (ha : a ∈ Metric.ball origin ρ)
    (q : O) (h : E) (hr : r + 1/2 + ‖h‖ ≤ R) :
    ContinuousAt (orbit I g X) (right q h a) := by
  refine orbit_continuousAt hg hX (right_inv (hs.2 a ha).1 q h) ?_
  have hc : Continuous (undo 0 (pose q h)) :=
    (smooth_undo 0).continuous.comp (continuous_const.prodMk continuous_id)
  have he : undo 0 (pose q h) (right q h a) ∈ Metric.ball origin ρ := by
    simpa using (show undo 0 (pose q h) (right q (h + 0) a) ∈ Metric.ball origin ρ by
      rw [undo_right]; exact ha)
  filter_upwards [(hc.tendsto _).eventually (Metric.isOpen_ball.eventually_mem he)] with b hb
  intro f hf
  obtain ⟨hi, hsub⟩ := hs.2 _ hb
  rw [← right_undo q h b, affinePull_right hi]
  exact (pull_support (hsub f hf) q h).trans (preimage_mono (Metric.ball_subset_ball hr))

theorem localOrbit_moved_eq (hs : Safe r ρ) (ha : a ∈ Metric.ball origin ρ)
    (q : O) (h : E) :
    localOrbit ρ I g (act q h X) =ᶠ[𝓝 a] orbit I g X ∘ right q h := by
  filter_upwards [Metric.isOpen_ball.eventually_mem ha] with b hb
  simp only [localOrbit, ite_eq_left hb, Function.comp_apply, orbit_right (hs.2 b hb).1]

theorem localOrbit_moved_continuousAt (hs : Safe r ρ)
    (hg : Continuous g) (hX : X ∈ localFields (B R)) (ha : a ∈ Metric.ball origin ρ)
    (q : O) (h : E) (hr : r + 1/2 + ‖h‖ ≤ R) :
    ContinuousAt (localOrbit ρ I g (act q h X)) a := by
  have hc : Continuous (right q h) :=
    continuous_compose.comp (continuous_id.prodMk continuous_const)
  exact ((orbit_moved_continuousAt hs hg hX ha q h hr).comp hc.continuousAt).congr
    (localOrbit_moved_eq hs ha q h).symm

theorem local_version_eq (hs : Safe r ρ) (hg : Continuous g)
    (hb : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hX : X ∈ localFields (B R))
    (ha : a ∈ Metric.ball origin ρ) (q : O) (h : E) (hr : r + 1/2 + ‖h‖ ≤ R) :
    version (localOrbit ρ I g) (act q h X) a = orbit I g (act q h X) a := by
  have he : localOrbit ρ I g (act q h X) a = orbit I g (act q h X) a := ite_eq_left ha
  exact (version_eq (localOrbit_moved_continuousAt hs hg hX ha q h hr)
    (by rw [he]; exact hb _)).trans he

/-- Change variables using right composition. Measurable versions of both
readings agree with the physical readings throughout the mollifier support. -/
theorem mollify_act (hs : Safe r ρ) (hg : Continuous g)
    (hb : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hX : X ∈ localFields (B R))
    {φ : ContDiffBump origin} (hφ : φ.rOut ≤ ρ)
    (q : O) (h : E) (hr : r + 1/2 + ‖h‖ ≤ R) :
    mollify ρ I g φ (act q h X) =
      ∫ a, φ.normed da a * version (orbit I g) X (right q h a) ∂da := by
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  by_cases hz : φ.normed da a = 0
  · simp [hz]
  have ha : a ∈ Function.support (φ.normed da) := hz
  rw [φ.support_normed_eq] at ha
  have ha' := Metric.ball_subset_ball hφ ha
  dsimp only
  rw [local_version_eq hs hg hb hX ha' q h hr, orbit_right (hs.2 a ha').1,
      version_eq (orbit_moved_continuousAt hs hg hX ha' q h hr) (hb _)]

theorem mollify_smooth (hs : Safe r ρ) (hg : Continuous g)
    (hb : ∀ y, g y ∈ Icc (0 : ℝ) 1)
    {ν : ProbabilityMeasure ↥(localFields (B R))} (hν : ν.map Subtype.val = P)
    {φ : ContDiffBump origin} (hφ : φ.rOut ≤ ρ) (d : E)
    (hr : r + 1/2 + (1 + ‖d‖) ≤ R) :
    SmoothAtIdentity P (mollify ρ I g φ ∘ shift d) := by
  obtain ⟨M, hM, H⟩ := motion_chart φ d
  refine ⟨_, ν, hν, 1, M, one_pos, hM, .of_forall fun X => ?_⟩
  obtain ⟨f, hf, he, hd⟩ := H (version (orbit I g) X.val)
    (version_measurable_right _ _) (version_mem _ _)
  refine ⟨f, hf, fun q h hp => ?_, hd⟩
  have hh : ‖h‖ < 1 := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    simpa only [pose, origin, dist_zero_right] using hp.2
  rw [Function.comp_apply, shift_act, he q h hp]
  exact (mollify_act hs hg hb X.property hφ q (h + d)
    ((add_le_add le_rfl ((norm_add_le _ _).trans
      (add_le_add hh.le le_rfl))).trans hr)).symm

/-- Pointwise convergence on a common realization at every admissible shift. -/
theorem mollify_tendsto (hs : Safe r ρ) (hg : Continuous g)
    (hb : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hX : X ∈ localFields (B R))
    {φ : ℕ → ContDiffBump origin} (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    (d : E) (hr : r + 1/2 + ‖d‖ ≤ R) :
    Tendsto (fun n => mollify ρ I g (φ n) (shift d X)) atTop
      (𝓝 (Lift.cylinder I g (shift d X))) := by
  rw [← Lift.act_refl]
  let q := LinearIsometryEquiv.refl ℝ E
  have h₀ : origin ∈ Metric.ball origin ρ := Metric.mem_ball_self hs.1
  have hc := localOrbit_moved_continuousAt hs hg hX h₀ q d hr
  refine average_tendsto hφ (version_measurable_right (localOrbit ρ I g) (act q d X))
    (version_mem _ _) ?_
  have he : localOrbit ρ I g (act q d X) origin = Lift.cylinder I g (act q d X) := by
    simp only [localOrbit, ite_eq_left h₀, orbit_origin]
  rw [show LinearIsometryEquiv.refl ℝ E = q from rfl, ← he]
  refine hc.tendsto.congr' ?_
  filter_upwards [Metric.isOpen_ball.eventually_mem h₀] with b hb'
  rw [local_version_eq hs hg hb hX hb' q d hr]
  exact ite_eq_left hb'

/-- No conditions on the ambient coordinates beyond a single bounded
interior chart are needed. The radius has slack for a unit motion chart. -/
theorem smoothApproximation
    {h : E} {r₀ : ℝ} (hr : r + ‖h‖ + 2 ≤ R)
    {ν : ProbabilityMeasure ↥(localFields (B R))} (hν : ν.map Subtype.val = P)
    (hg : Continuous g) (hb : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
    Lift.SmoothApproximation P (radius r₀ r h) h (Lift.cylinder I g) := by
  obtain ⟨ρ, hs⟩ := safe_exists r
  obtain ⟨φ, hφ, ht⟩ := mollifiers hs.1
  refine Lift.SmoothApproximation.of_realization
    (A := fun n => mollify ρ I g (φ n)) measurable_subtypeVal hν
    (Lift.measurable_cylinder hg) ?_ ?_ ?_
  · intro n
    refine Lift.SegmentTest.of_local (u := r + 1/2) (by linarith)
      (mollify_measurable hs hg _) (mollify_bound _) fun t htime => ?_
    have hd : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg htime.1]
      exact mul_le_of_le_one_left (norm_nonneg h) htime.2
    exact mollify_smooth hs hg hb hν (hφ n) _ (by linarith)
  · refine .of_forall fun X => ?_
    simpa only [Lift.shift_zero, id_eq] using
      mollify_tendsto hs hg hb X.property ht 0 (by rw [norm_zero]; linarith [norm_nonneg h])
  · exact .of_forall fun X => mollify_tendsto hs hg hb X.property ht h (by linarith)

theorem realization_ball {p : Parameters} {H : ℝ} (hp : NormalInside p P H) (hr : R < H) :
    ∃ ν : ProbabilityMeasure ↥(localFields (B R)), ν.map Subtype.val = P := by
  let K := coord '' Metric.closedBall (0 : E) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image coord.continuous
  have hsub : B R ⊆ K := by
    intro x hx
    exact ⟨coord.symm x, Metric.ball_subset_closedBall hx, coord.apply_symm_apply x⟩
  have hw := hK.isBounded.subset hsub
  have hi : closure (B R) ⊆ B H := by
    refine (closure_minimal hsub hK.isClosed).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    change coord.symm (coord y) ∈ Metric.ball (0 : E) H
    rw [coord.symm_apply_apply]
    exact Metric.closedBall_subset_ball hr hy
  obtain ⟨s, T, _, hT, hac⟩ :=
    hp (B R) (Metric.isOpen_ball.preimage coord.symm.continuous) hw hi
  exact realization hw hT.2.1 hac

/-- Section 25. Only local normality from the interior hypotheses is used. -/
theorem smoothing (p : Parameters) (K : Specification) (r₀ : ℝ) :
    Lift.Smoothing p K r₀ := by
  intro H P hp r hr h hH _ I g hg hb
  have hw : r + ‖h‖ + 2 < H := by
    have hs : r + ‖h‖ + 1 ≤ radius r₀ r h := le_max_right _ _
    linarith [norm_nonneg h]
  obtain ⟨ν, hν⟩ := realization_ball hp.1 hw
  exact smoothApproximation le_rfl hν hg hb

end Ordered.Smoothing
end
