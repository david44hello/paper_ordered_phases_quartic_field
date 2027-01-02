-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeCartesianRemainder
public import Ordered.Proofs.LatitudeHeatAveraged

/-! Glue the prescribed Cartesian mass on the lattice window to the exterior extension. The free diagonal and cube differences are compared with a common exclusion. -/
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


structure Rows where
  diag : ℕ → Coordinates → ℝ
  cube : ℕ → Coordinates → ℝ
  exterior : ℕ → Coordinates → ℝ
  identifies : ∀ i x, x ∈ M.inside U i → diag i x = M.delta U i x ∧ cube i x = M.cube U i x
  outside : ∀ i x, x ∉ M.inside U i → exterior i x = ScaleEvolution.Grid.mass U.grids i x
  first : Converges M.measure diag (fun x => S.diag x - A.metric.B (wave A x) / wave A x)
  third : Converges M.measure cube (fun x => S.cube x + A.metric.J (wave A x))
  far : Converges M.measure exterior (M.limitingMass S.kernel S.diag S.cube)

lemma common_k (x : Coordinates) :
    M.coupling x = A.metric.k (wave A x) (M.factor.f (A.metric.clock x)) := by
  have he : A.metric.clock x ∈ Icc 0 (Collars.period R) :=
    Ico_subset_Icc_self (AxisCells.rep_mem A.metric.period_pos x.1)
  change lam * clipped R (A.metric.clock x) / _ = _
  rw [clipped_eq (A.fixed 0).pos _ he]
  rfl

lemma increment_limit
    (hop : ScaleEvolution.Grid.OperatorLimit U.grids S.kernel)
    (hk : ∀ x, Tendsto (fun i => ScaleEvolution.Grid.quartic U.grids i x) atTop (𝓝 (M.coupling x))) :
    Converges M.measure (M.increment U) (M.correction S.kernel) := by
  let H := U.grids
  let Q := fun n => (H n).cells
  have hp := hop.heat _ S.measurable S.half
  have hK := Cells.increment_mean_limit Q hop.exactVolume (fun n => (H n).mesh.blocks)
    (fun _ => rfl) hk hp.raw
  refine (hK.conv one_ne_zero).congr (fun _ _ => rfl) (fun x => ?_)
  simp only [correction,common_k,wave]

theorem mass_limit (Y : M.Rows U S)
    (region : ∀ᵐ x ∂M.measure, ∀ᶠ i in atTop, x ∈ M.inside U i ↔ x ∈ zone A)
    (hp : p.coupling = lam) (hm : p.mass = mu)
    (hop : ScaleEvolution.Grid.OperatorLimit U.grids S.kernel)
    (hk : ∀ x, Tendsto (fun i => ScaleEvolution.Grid.quartic U.grids i x) atTop (𝓝 (M.coupling x))) :
    Converges M.measure (ScaleEvolution.Grid.mass U.grids)
      (M.limitingMass S.kernel S.diag S.cube) := by
  have hi := M.increment_limit U S hop hk
  have hc := Converges.const M.measure
  have he := (((hc mu).add ((hc (12*lam)).mul Y.first)).add
    ((hc 96).mul (Charts.Physical.bracket_limit (hc lam) Y.third hi))).div
      (hc 2) (ae_of_all _ fun _ => by norm_num)
  refine (he.paste Y.far (M.inside_meas U) region).congr ?_ ?_
  · intro i x
    by_cases hx : x ∈ M.inside U i
    · obtain ⟨hD,hZ⟩ := Y.identifies i x hx
      simp only [Pi.add_apply,indicator_of_mem hx,indicator_of_notMem (notMem_compl_iff.mpr hx),
        add_zero,hD,hZ,M.interior_eq U i x hx,hp,hm]
    · simp only [Pi.add_apply,indicator_of_notMem hx,indicator_of_mem (mem_compl hx),
        zero_add,Y.outside i x hx]
  · intro x
    by_cases hx : x ∈ zone A
    · simp only [Pi.add_apply,indicator_of_mem hx,indicator_of_notMem (notMem_compl_iff.mpr hx),
        add_zero]
      exact (M.limiting_inside S x hx).symm
    · simp only [Pi.add_apply,indicator_of_notMem hx,indicator_of_mem (mem_compl hx),zero_add]

end MetricData

end Ordered.Profile.Annular.Data
end
