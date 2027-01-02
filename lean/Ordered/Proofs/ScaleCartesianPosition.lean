-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCartesianFamily
public import Ordered.Proofs.ScaleStrongSamples

/-! The Cartesian graph test is evaluation at a single point for each site. Outside the window it is evaluation at the center, where the supported test vanishes. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open QuarticField
open LatticeGibbs.Quartic
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b R : ℝ} {p : Parameters} {n : ℕ} {D : Finset Site}

namespace Grid

namespace Window
variable {H : Grid ν d a b} (W : Window H p n D)

def position (c : E) (i : H.I) : QuarticField.Space :=
  if h : ∃ j : ↥D, W.chart.node j.val = i then point n h.choose.val + coord c else coord c

omit [IsFiniteMeasure ν] in
lemma position_eq (c : E) (j : ↥D) :
    W.position c (W.chart.node j.val) = point n j.val + coord c := by
  have h : ∃ y : ↥D, W.chart.node y.val = W.chart.node j.val := ⟨j,rfl⟩
  have he := W.chart.inj (Bulk.Grid.member h.choose) (Bulk.Grid.member j) h.choose_spec
  rw [position,dite_eq_left h,he]

lemma center_zero {c : E} (f : ↥(regionTests (annulus c R))) (hR : 0 < R) :
    f.val (coord c) = 0 := by
  apply image_eq_zero_of_notMem_tsupport (f := (f.val : QuarticField.Space → ℝ))
  intro h
  have hx := f.property h
  change dist (coord.symm (coord c)) c ∈ Ioo (19/10*R) (31/10*R) at hx
  rw [coord.symm_apply_apply,dist_self] at hx
  linarith [hx.1]

omit [IsFiniteMeasure ν] in
theorem restrict_position (c : E) (f : ↥(regionTests (annulus c R))) (hR : 0 < R) (i : H.I) :
    W.restrict c f.val i = f.val (W.position c i) := by
  by_cases h : ∃ j : ↥D, W.chart.node j.val = i
  · obtain ⟨j,rfl⟩ := h
    rw [position_eq,restrict,Finset.sum_eq_single j]
    · simp
    · intro y _ hy
      rw [ite_eq_right (fun e => hy (Subtype.ext
        (W.chart.inj (Bulk.Grid.member y) (Bulk.Grid.member j) e)))]
    · simp
  · rw [position,dite_eq_right h,center_zero f hR,restrict]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun he => h ⟨j,he⟩)

end Window

namespace Cartesian
variable (U : Cartesian ν d a b R p)

def centers (c : E) (n : ℕ) (x : X) :=
  (U.patch n).position c ((U.grids n).cells.site x)

theorem test_limit {P : ℝ → X × X → ℝ} (hp : HeatLimit U.grids P)
    (c : E) (hR : 0 < R) {z : X → QuarticField.Space}
    (hz : ∀ᵐ x ∂ν, Tendsto (fun n => U.centers c n x) atTop (𝓝 (z x)))
    (f : ↥(regionTests (annulus c R))) (w : Lp ℝ 2 ν) (hw : ⇑w =ᵐ[ν] (fun x => f.val (z x))) :
    Tendsto (fun n => CellModes.lift (U.grids n).cells ((U.patch n).restrict c f.val))
      atTop (𝓝 w) := by
  obtain ⟨C,hC⟩ := f.val.hasCompactSupport.exists_bound_of_continuous f.val.contDiff.continuous
  apply strong_samples U.grids hp
  · refine ⟨C,fun n x => ?_⟩
    rw [(U.patch n).restrict_position c f hR,← Real.norm_eq_abs]
    exact hC _
  · filter_upwards [hz,hw] with x hx he
    rw [he]
    exact (f.val.contDiff.continuous.continuousAt.tendsto.comp hx).congr
      (fun n => ((U.patch n).restrict_position c f hR _).symm)

end Cartesian
end Grid

end Ordered.ScaleEvolution
end
