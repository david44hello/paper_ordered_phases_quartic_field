-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeRows
public import Ordered.Proofs.LatitudeGeoRingImages
public import Ordered.Proofs.LatitudeMetricRows

/-! The bounds of the ring grids at the physical factor, with constants which do not depend on the ring count or on the grid. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable (Q : Charts.Physical) {n : ℕ} (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)

omit [NeZero g.m] in
theorem gap_distance (y z : IndexAt n g) :
    CircleHeat.distance (Q.dt g.N) (cyclicIndex g.N y.1) (cyclicIndex g.N z.1) = gap g y z := by
  have he : ((Winding.delta y.1 z.1 : ℤ) : ZMod g.N) =
      cyclicIndex g.N z.1 - cyclicIndex g.N y.1 := LineWalk.delta_cast y.1 z.1
  have hc := he.trans (ZMod.coe_valMinAbs _).symm
  have hn := Winding.nearest y.1 z.1
  have hx := (Winding.delta y.1 z.1).natAbs_eq
  have ha : (Winding.delta y.1 z.1).natAbs =
      (cyclicIndex g.N z.1 - cyclicIndex g.N y.1).valMinAbs.natAbs := by
    apply le_antisymm
    · apply ZMod.natAbs_min_of_le_div_two g.N _ _ hc
      rw [abs_eq_max_neg] at hn
      omega
    · exact ZMod.natAbs_min_of_le_div_two g.N _ _ hc.symm (ZMod.natAbs_valMinAbs_le _)
  rw [CircleHeat.distance,← ha,gap,abs_mul,abs_of_pos g.he,
    show Q.dt g.N = g.e from lattice_width Q g,mul_comm]
  congr 1
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

include H in
theorem free_ring (hn : 2 ≤ g.N) (y z : IndexAt n g) :
    freeResolvent (H.time g) 1 y z =
      (Q.ring_valid n g.m g.N).C (position Q g n y) (position Q g n z) := by
  have hv := H.native_valid g hn Q.period_lower
  letI : DecidableEq (IndexAt n g) := Classical.typeDecidableEq _
  have h := congrFun (congrFun (hv.free_eq (H.native_markov Q.period_lower g hn)) y) z
  rw [H.native_heat g hn Q.period_lower] at h
  exact h.trans ((native_relabel Q H g).inverse hv (Q.ring_valid n g.m g.N) y z)

end Ordered.RingModes.Model

namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs Charts

variable {R b lam mu : ℝ} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Cylinder R}
    {A : Data B L hl R b D cylinder} {d h k : ℝ} (M : A.MetricData d h k)
attribute [local instance] gridTime gridAngle gridRings
namespace MetricData

abbrev grid (i j : ℕ) := A.auxiliary i j
abbrev spot (A : Data B L hl R b D cylinder) (i j : ℕ) := Model.position A.metric (A.auxiliary i j) (A.count i)
abbrev model (i j : ℕ) := A.metric.ringModel M.factor (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N
abbrev scaled (i j : ℕ) : Model.IndexAt (A.count i) (A.auxiliary i j) → ℝ := (M.timed i j).factor

/-- The resolvent of the transformed grid, before any bound on its residual. -/
abbrev solved (i j : ℕ) :=
  Model.warped A.kernel (A.fixed i) (A.auxiliary i j) (M.timed i j) (steps_full (A.fixed i).pos j)

theorem solved_eq (i j : ℕ) (y z : Model.IndexAt (A.count i) (A.auxiliary i j)) :
    M.solved i j y z = (M.model i j).C (spot A i j y) (spot A i j z) :=
  (Model.changed_relabel A.metric (A.fixed i) (A.auxiliary i j) M.pos M.small).inverse _
    (M.model i j).ok y z

theorem scaled_range (i j : ℕ) (y) : 1 ≤ M.scaled i j y ∧ M.scaled i j y ≤ 25 :=
  (M.timed i j).range y.1

theorem solved_difference : ∃ c : ℝ, ∀ i j y z, |M.solved i j y z -
    Thermal.freeResolvent ((A.fixed i).time (A.auxiliary i j)) 1 y z /
      √(M.scaled i j y * M.scaled i j z)| ≤ c := by
  obtain ⟨c,hc⟩ := A.metric.ring_difference M.pos M.small
  refine ⟨c,fun i j y z => ?_⟩
  have hs := steps_full (A.fixed i).pos j
  have h := hc (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N (A.two i) hs
    (spot A i j y) (spot A i j z)
  have he := Model.free_ring A.metric (A.fixed i) (A.auxiliary i j) hs y z
  exact (le_of_eq (congrArg abs (congrArg₂ (·-·) (M.solved_eq i j y z)
    (congrArg (· / √(M.scaled i j y * M.scaled i j z)) he)))).trans h

theorem scaled_root : ∃ S : ℝ, 0 ≤ S ∧ ∀ i j y z,
    |√(M.scaled i j y) - √(M.scaled i j z)| ≤ S * Model.gap (A.auxiliary i j) y z := by
  obtain ⟨S,hS,h⟩ := M.factor.uniform_lipschitz
  refine ⟨S,hS,fun i j y z => ?_⟩
  have hh := h (A.auxiliary i j).N (Thermal.Varying.cyclicIndex _ y.1)
    (Thermal.Varying.cyclicIndex _ z.1)
  rw [Model.gap_distance A.metric (A.auxiliary i j)] at hh
  change |√(M.factor.f _) - √(M.factor.f _)| ≤ _
  rw [M.factor.root,M.factor.root,abs_sub_comm]
  exact hh

/-- The nearest image and the resolvent differ by a bounded kernel, at every grid. -/
theorem near_solved : ∃ c : ℝ, 0 ≤ c ∧ ∀ i j y z,
    |(A.fixed i).near (A.auxiliary i j) (M.scaled i j) y z - M.solved i j y z| ≤ c := by
  obtain ⟨c,hc⟩ := M.solved_difference
  obtain ⟨S,hS,hr⟩ := M.scaled_root
  refine ⟨|S*Model.gapCost (Collars.period R) + Model.imageCost + c|,abs_nonneg _,
    fun i j y z => ?_⟩
  exact ((A.fixed i).near_bound _ (M.scaled_range i j) A.metric.period_lower hS (hr i j) _
    (hc i j) y z).trans (le_abs_self _)

def solvedRow : ℝ :=
  7*(8 * √(ScaleEvolution.Conformal.costNash (4*16*Charts.Latitude.spatialConstant)))

theorem solved_row (i j y) : ∑ z, (((A.fixed i).native (A.auxiliary i j)).change (M.scaled i j)).w z *
    M.solved i j y z ^ 2 ≤ solvedRow := by
  have hs := steps_full (A.fixed i).pos j
  have hv := (A.fixed i).native_valid (A.auxiliary i j) hs A.metric.period_lower
  letI : DecidableEq (Model.IndexAt (A.count i) (A.auxiliary i j)) := Classical.typeDecidableEq _
  have hp := ScaleEvolution.Conformal.changed_heat hv
    ((A.fixed i).native_markov A.metric.period_lower (A.auxiliary i j) hs) (M.scaled_range i j) le_rfl
  have hr := Thermal.freeResolvent_row_L2 hp (v := 1) le_rfl y
  rw [(hv.change (M.timed i j).pos).free_eq hp,Real.sqrt_one,inv_one,mul_one] at hr
  exact hr

theorem line_difference : ∃ c : ℝ, ∀ i j y, |(A.fixed i).Jg (A.auxiliary i j) unitWeight y.2.1 0 -
    (((A.fixed i).native (A.auxiliary i j)).change (M.scaled i j)).row (M.solved i j) 1 y| ≤ c := by
  obtain ⟨c,-,hc⟩ := M.near_solved
  refine ⟨c*(2*(Model.lineRow+solvedRow)) + Collars.period R*(4*π*R^2)*Model.imageCost^3,
    fun i j y => (A.fixed i).cube_bound _ (M.scaled_range i j) A.metric.period_lower y
    (hc i j y) ((A.fixed i).near_row _ (M.scaled_range i j) (steps_full (A.fixed i).pos j)
      A.metric.period_lower y) (M.solved_row i j y)⟩

theorem pot_bound : ∃ (c : ℝ) (N₀ : ℕ), ∀ i j, N₀ ≤ j → ∀ y,
    |((A.fixed i).native (A.auxiliary i j)).pot (M.scaled i j) y| ≤ c := by
  obtain ⟨N₀,hN⟩ := M.factor.ring_uniform zero_lt_one
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 A.metric.period) M.factor.potential_cont.continuousOn
  refine ⟨c+1,N₀,fun i j hj y => ?_⟩
  have hn : N₀ ≤ (A.auxiliary i j).N := by
    change N₀ ≤ 2*(j+2)
    omega
  have h := hN (A.auxiliary i j).N hn (A.count i) (A.auxiliary i j).m (spot A i j y)
  have he : ((A.fixed i).native (A.auxiliary i j)).pot (M.scaled i j) y =
      (A.metric.ring (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N).pot
        (fun x => M.factor.f (A.metric.instant x.1)) (spot A i j y) :=
    (Model.native_relabel A.metric (A.fixed i) (A.auxiliary i j)).pot (M.model i j).f y
  have hb := hc _ (A.metric.instant_mem (spot A i j y).1)
  rw [Real.norm_eq_abs] at hb
  rw [he]
  rw [abs_lt] at h
  rw [abs_le] at *
  constructor <;> linarith [h.1,h.2,hb.1,hb.2]

theorem strength_eq (i j : ℕ) :
    Model.strength A.kernel hl mu (A.auxiliary i j) (M.timed i j) =
      ((M.model i j).k A.metric (fun x => A.metric.profile (A.metric.instant x.1))) ∘ spot A i j := by
  let g := A.auxiliary i j
  funext y
  change lam * clipped R (Model.timeAt g y) / (M.timed i j).factor y =
    A.metric.k (A.metric.profile (A.metric.instant (Thermal.Varying.cyclicIndex g.N y.1)))
      ((M.timed i j).factor y)
  rw [clipped_eq (A.fixed i).pos _ (Model.timeRange g y),Model.instant_eq g A.metric rfl]
  rfl

theorem increment_bound : ∃ c : ℝ, ∀ i j y,
    |(((A.fixed i).native (A.auxiliary i j)).change (M.scaled i j)).increment (M.solved i j)
      (Model.strength A.kernel hl mu (A.auxiliary i j) (M.timed i j)) y| ≤ c := by
  obtain ⟨c,-,hc⟩ := A.metric.quartic_rows M.pos M.small (B := 5) (L := 5) (by norm_num) (by norm_num)
  refine ⟨c,fun i j y => ?_⟩
  have h := (hc (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N (A.two i) _
    A.metric.physical_bounds (spot A i j y)).1
  have he := (Model.changed_relabel A.metric (A.fixed i) (A.auxiliary i j) M.pos M.small).increment
    (((A.fixed i).native_valid (A.auxiliary i j) (steps_full (A.fixed i).pos j)
      A.metric.period_lower).change (M.timed i j).pos) (M.model i j).ok
    ((M.model i j).k A.metric (fun x => A.metric.profile (A.metric.instant x.1))) y
  rw [M.strength_eq]
  refine (congrArg abs he).trans_le ?_
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

/-- One bound for the transformed residual at all ring counts and all fine grids. -/
theorem uniform_residual : ∃ (d₀ : ℝ) (N₀ : ℕ), ∀ i j, N₀ ≤ j → ∀ y, |M.remnant i j y| ≤ d₀ := by
  obtain ⟨c₀,N₀,h₀⟩ := M.pot_bound
  obtain ⟨c₁,-,h₁⟩ := M.near_solved
  obtain ⟨c₂,h₂⟩ := M.line_difference
  obtain ⟨c₃,h₃⟩ := M.increment_bound
  have h (i j y) : |M.solved i j y y - (A.fixed i).near (A.auxiliary i j) (M.scaled i j) y y| ≤ c₁ := by
    rw [abs_sub_comm]
    exact h₁ i j y y
  exact ⟨_,N₀,fun i j hj y => Model.cube_residual_bound A.kernel hl mu (A.fixed i) (A.auxiliary i j)
    (M.timed i j) (steps_full (A.fixed i).pos j) y (h₀ i j hj y) (h i j y) (h₂ i j y) (h₃ i j y)⟩

end MetricData
end Ordered.Profile.Annular.Data
end
