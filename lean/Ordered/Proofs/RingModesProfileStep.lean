-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesTimeEnergy
public import Ordered.Proofs.ProfileRingPeriod
public import Ordered.Proofs.LatitudeHeatProfiles

/-! The reflected coupling has a uniform Lipschitz bound on the actual time cycle, including the closing edge. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

open Profile.Annular Pressure
variable {N : ℕ} [NeZero N]

lemma tick_distance {ε : ℝ} (he : 0 < ε) (i : Fin N) :
    Charts.CircleHeat.distance ε (cyclicIndex N i) (cyclicIndex N (tick N i)) ≤ ε := by
  rw [tick_apply,Charts.CircleHeat.distance,add_sub_cancel_left,ZMod.valMinAbs_natAbs_eq_min]
  refine mul_le_of_le_one_right he.le ?_
  have h : (1:ZMod N).val ≤ 1 := by
    simpa only [ZMod.val_natCast,Nat.cast_one] using
      (show ((1:ℕ):ZMod N).val ≤ 1 from by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
  exact_mod_cast (min_le_left _ _).trans h

variable {B : Profile.Budget} (K : Profile.Kernel R B) {lam : ℝ} (hl : 0 < lam) (mu : ℝ)
    (g : Grid (Collars.period R) R) [NeZero g.N]

lemma instant_eq (P : Charts.Physical) (h : P.R = R) (i : Fin g.N) :
    P.instant (cyclicIndex g.N i) = (i.val:ℝ)*g.e := by
  have hn : 0 < (g.N : ℝ) := by exact_mod_cast g.hN
  have he : P.period / g.N = g.e :=
    (div_eq_iff hn.ne').mpr (by rw [mul_comm,g.period,Charts.Physical.period,h]; rfl)
  rw [Charts.Physical.instant,he]
  change (((i.val:ZMod g.N).val:ℝ)*g.e) = _
  rw [ZMod.val_natCast_of_lt i.isLt]

theorem cycle_step (i : Fin g.N) :
    |(variableMass K hl mu).a.k (i.val*g.e) -
      (variableMass K hl mu).a.k ((tick g.N i).val*g.e)| ≤ (lam*5)*g.e := by
  let Q : Charts.Physical := ⟨R,lam,mu,0,0,K.K.hR,hl⟩
  have he (j : Fin g.N) : (variableMass K hl mu).a.k (j.val*g.e) =
      lam * Q.profile (Q.instant (cyclicIndex g.N j)) := by
    rw [instant_eq g Q rfl]
    refine congrArg (lam * ·) (clipped_eq Q.radius_pos _ ?_)
    exact ⟨mul_nonneg (Nat.cast_nonneg _) g.he.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) g.he.le).trans_eq g.period⟩
  have hn : 0 < (g.N : ℝ) := by exact_mod_cast g.hN
  have hdt : Q.dt g.N = g.e :=
    (div_eq_iff hn.ne').mpr (by rw [mul_comm,g.period]; rfl)
  rw [he,he,← mul_sub,abs_mul,abs_of_pos hl,mul_assoc]
  have hx := Q.profile_lipschitz (cyclicIndex g.N i) (cyclicIndex g.N (tick g.N i))
  rw [hdt] at hx
  exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left
    (tick_distance g.he i) (by norm_num))) hl.le

end Ordered.RingModes.Model
end
