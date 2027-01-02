-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeBound
public import Ordered.Proofs.LatitudeGeoRingCubeTails
public import Ordered.Proofs.LatitudeLabelControl

/-! The integrand of the ring cube difference converges in L¹ on pairs of points. Its majorant is a constant times one plus the square of the resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable (Q : Charts.Physical) {n : ℕ} (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]

theorem wrap_ring (y z : IndexAt n g) (m : ℤ) :
    H.wrap g y z m = Q.ringImage n g.m g.N (Winding.offset y.1 z.1 + m)
      (position Q g n y) (position Q g n z) := by
  have hr : Charts.Physical.raw (position Q g n y) (position Q g n z)
      (Winding.offset y.1 z.1 + m) = Winding.delta y.1 z.1 + m*g.N := by
    change (((z.1.val:ZMod g.N).val:ℤ)) - ((y.1.val:ZMod g.N).val:ℤ) + _ = _
    rw [ZMod.val_natCast_of_lt z.1.isLt,ZMod.val_natCast_of_lt y.1.isLt,Winding.delta]
    ring
  rw [Charts.Physical.ringImage,hr,lattice_width Q g]
  rfl

theorem wrap_cubes (y z : IndexAt n g) :
    ∑' m, H.wrap g y z m ^ 3 = ∑' l, Q.ringImage n g.m g.N l
      (position Q g n y) (position Q g n z) ^ 3 := by
  simp_rw [wrap_ring Q H g]
  exact (Equiv.addLeft (Winding.offset y.1 z.1)).tsum_eq
    (fun l => Q.ringImage n g.m g.N l (position Q g n y) (position Q g n z) ^ 3)

end Ordered.RingModes.Model

namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs Charts

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Cylinder R}
    {A : Data B L hl R b D cylinder} {d h k : ℝ} (M : A.MetricData d h k)
attribute [local instance] gridTime gridAngle gridRings
namespace MetricData

/-- The cubes of all images minus the resolvent cube, in the volume of the second site. -/
def cubeGap (i j : ℕ) (s t : Charts.Physical.RingSites (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N) : ℝ :=
  (∑' l, A.metric.ringImage (A.count i) (A.auxiliary i j).m (A.auxiliary i j).N l s t ^ 3) /
    (M.model i j).f t ^ 3 - (M.model i j).C s t ^ 3

theorem gap_native (i j y z) : M.cubeGap i j (spot A i j y) (spot A i j z) =
    (∑' m, (A.fixed i).wrap (A.auxiliary i j) y z m ^ 3) / M.scaled i j z ^ 3 -
      M.solved i j y z ^ 3 := by
  rw [M.solved_eq,cubeGap]
  exact congrArg (fun u => u / M.scaled i j z ^ 3 - (M.model i j).C (spot A i j y) (spot A i j z) ^ 3)
    (Model.wrap_cubes A.metric (A.fixed i) (A.auxiliary i j) y z).symm

theorem gap_row (i j y) :
    (A.fixed i).Jg (A.auxiliary i j) unitWeight y.2.1 0 -
      (((A.fixed i).native (A.auxiliary i j)).change (M.scaled i j)).row (M.solved i j) 1 y =
    ∑ t, (M.model i j).mesh.w t * M.cubeGap i j (spot A i j y) t := by
  have r := Model.changed_relabel A.metric (A.fixed i) (A.auxiliary i j) M.pos M.small
  rw [← (spot A i j).sum_comp,(A.fixed i).line_row,Charts.Mesh.row,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : 0 < M.scaled i j z := zero_lt_one.trans_le (M.scaled_range i j z).1
  rw [M.gap_native,Pi.one_apply,mul_one]
  have hw : (M.model i j).mesh.w (spot A i j z) =
      M.scaled i j z ^ 3 * (A.fixed i).volumeCell (A.auxiliary i j) z := (r.mass z).symm
  rw [hw]
  change _ - M.scaled i j z ^ 3 * (A.fixed i).volumeCell (A.auxiliary i j) z * _ = _
  field_simp

theorem gap_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ i j s t,
    |M.cubeGap i j s t| ≤ c * ((M.model i j).C s t ^ 2 + 1) := by
  obtain ⟨c,hc,h⟩ := M.near_solved
  have hi := Model.imageCost_nonneg
  refine ⟨6*c + 4*c^3 + Model.imageCost^3,by positivity,fun i j s t => ?_⟩
  obtain ⟨y,rfl⟩ := (spot A i j).surjective s
  obtain ⟨z,rfl⟩ := (spot A i j).surjective t
  have hz := (M.scaled_range i j z).1
  have hz' : 0 < M.scaled i j z := zero_lt_one.trans_le hz
  have hb := (A.fixed i).beyond_range (A.auxiliary i j) A.metric.period_lower y z
  have hn := h i j y z
  rw [M.gap_native,← M.solved_eq,((A.fixed i).wrap_cube _ y z).tsum_eq_add_tsum_ite 0]
  have he : ((A.fixed i).wrap (A.auxiliary i j) y z 0 ^ 3 +
      ∑' m : ℤ, if m = 0 then 0 else (A.fixed i).wrap (A.auxiliary i j) y z m ^ 3) /
        M.scaled i j z ^ 3 =
      (A.fixed i).near (A.auxiliary i j) (M.scaled i j) y z ^ 3 +
        (A.fixed i).beyond (A.auxiliary i j) y z / M.scaled i j z ^ 3 := by
    rw [add_div,Model.near,div_pow]
    rfl
  rw [he]
  have hq : 0 ≤ (A.fixed i).beyond (A.auxiliary i j) y z / M.scaled i j z ^ 3 ∧
      (A.fixed i).beyond (A.auxiliary i j) y z / M.scaled i j z ^ 3 ≤ Model.imageCost^3 :=
    ⟨div_nonneg hb.1 (by positivity),(div_le_self hb.1 (one_le_pow₀ hz)).trans hb.2⟩
  generalize (A.fixed i).beyond (A.auxiliary i j) y z / M.scaled i j z ^ 3 = q at *
  generalize (A.fixed i).near (A.auxiliary i j) (M.scaled i j) y z = u at *
  generalize M.solved i j y z = w at *
  generalize Model.imageCost = cost at *
  have h1 : |u^3 - w^3| ≤ c*(6*w^2+4*c^2) := by
    rw [show u^3-w^3 = (u-w)*(u^2+u*w+w^2) by ring,abs_mul]
    refine mul_le_mul hn ?_ (abs_nonneg _) hc
    have hs : (u-w)^2 ≤ c^2 := by
      rw [← sq_abs (u-w)]
      exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u+w),sq_nonneg (u-w),sq_nonneg (u-2*w)]
  have h2 : u^3 + q - w^3 = (u^3-w^3) + q := by ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hq.1]
  have h3 : 0 ≤ (4*c^3 + cost^3) * w^2 := by positivity
  linarith

theorem difference_row (j : ℕ → ℕ) (hr : ∀ i y, |M.remnant i (j i) y| ≤ d) (i : ℕ) (x : Coordinates) :
    M.cubeDiff j hr i x =
      ∑ t, (M.model i (j i)).mesh.w t * M.cubeGap i (j i) (label A j i x) t := by
  have h := M.gap_row i (j i) ((spot A i (j i)).symm (label A j i x))
  rw [Equiv.apply_symm_apply] at h
  exact h

end MetricData
end Ordered.Profile.Annular.Data
end
