-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeCartesianLimits

/-! Membership in the prescribed window follows from convergence of the Cartesian positions. The center used outside the window is separated from every lattice point inside it. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}
    {cylinder : Cylinder R} (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour)
    {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {d h k : ℝ}

open Charts
attribute [local instance] gridTime gridAngle gridRings

variable {A} (M : A.MetricData d h k)
namespace MetricData

variable {p : Parameters} (U : ScaleEvolution.Grid.Cartesian M.measure d h k R p)
    (S : M.SpaceData)


lemma zone_iff (A : Data B L hl R b D cylinder) (x : Coordinates) :
    x ∈ zone A ↔ rise R (A.metric.clock x) ∈ Ioo (8/5:ℝ) 4 := by
  let t := A.metric.clock x
  have hr : 0 < R := (A.fixed 0).pos
  have he (ht : t < A.metric.period/2) : A.metric.profile t = rise R t := by
    unfold Charts.Physical.profile
    rw [min_eq_left (by linarith)]
    rfl
  constructor
  · rintro ⟨h,ht⟩
    change rise R t ∈ _
    rw [← he ht]
    exact h
  · intro h
    have ht : t < A.metric.period/2 := by
      change t < 2*(R*Real.log 5)/2
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_comm,← div_lt_iff₀ hr,
        ← Real.exp_lt_exp,Real.exp_log (by norm_num : (0:ℝ)<5)]
      exact h.2.trans (by norm_num)
    exact ⟨(he ht).symm ▸ h,ht⟩

lemma center_dist (i : ℕ) (hi : Bulk.Window (U.index i) R (U.sites i))
    (x : Coordinates) :
    if x ∈ M.inside U i then R < dist (coord.symm (U.centers c i x)) c
    else dist (coord.symm (U.centers c i x)) c = 0 := by
  have hr := (A.fixed 0).pos
  split
  · rename_i hx
    obtain ⟨z,hz⟩ := hx
    have hw := (hi z.val).mp z.property
    unfold ScaleEvolution.Grid.Cartesian.centers
    rw [← hz,ScaleEvolution.Grid.Window.position_eq,map_add,coord.symm_apply_apply,
      dist_eq_norm,add_sub_cancel_right]
    linarith [hw.1]
  · rename_i hx
    unfold ScaleEvolution.Grid.Cartesian.centers ScaleEvolution.Grid.Window.position
    split
    · rename_i h
      exact (hx h).elim
    · rw [coord.symm_apply_apply,dist_self]

lemma region_of_centers
    (hz : ∀ᵐ x ∂M.measure, Tendsto (fun i => U.centers c i x) atTop (𝓝 (A.placedPoint a c cells x))) :
    ∀ᵐ x ∂M.measure, ∀ᶠ i in atTop, x ∈ M.inside U i ↔ x ∈ zone A := by
  filter_upwards [hz] with x hx
  have hd := ((coord.symm.continuous.continuousAt.tendsto.comp hx).dist
    (tendsto_const_nhds (x := c)))
  have hr := (A.fixed 0).pos
  simp only [zone_iff]
  let z := A.representative x
  by_cases h : rise R z.1 ∈ Ioo (8/5:ℝ) 4
  · have he : 0 < dist (coord.symm (A.placedPoint a c cells x)) c := by
      simp only [placedPoint]
      rw [ite_eq_left h,Latitude.Cells.radius _ hr]
      exact mul_pos hr (Real.exp_pos _)
    filter_upwards [U.covers,hd.eventually (lt_mem_nhds he)] with i hi hi'
    refine iff_of_true ?_ h
    by_contra hb
    have hh := M.center_dist c U i hi x
    rw [ite_eq_right hb] at hh
    exact (ne_of_gt hi') hh
  · have he : dist (coord.symm (A.placedPoint a c cells x)) c < R := by
      simp only [placedPoint]
      rw [ite_eq_right h,coord.symm_apply_apply,dist_self]
      exact hr
    filter_upwards [U.covers,hd.eventually (gt_mem_nhds he)] with i hi hi'
    refine iff_of_false ?_ h
    intro hb
    have hh := M.center_dist c U i hi x
    rw [ite_eq_left hb] at hh
    exact hh.not_ge (le_of_lt hi')

end MetricData

end Ordered.Profile.Annular.Data
end
