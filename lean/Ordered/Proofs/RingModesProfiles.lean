-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVarying
public import Ordered.Proofs.LongitudeWeightedBound

/-! A single upper and lower budget works for the sampled interactions
and both continuous prescriptions. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Ordered.RingModes.Model

open Longitude Thermal
variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)

def allowanceJ (a : Weight) := P.M.weightedCap a R P.data.x P.data.w

def profileUpper (V : Temporal) :=
  max (max (P.data.vol*V.a.cap) (P.data.vol*V.D))
    (max (P.allowanceJ V.a) (V.a.cap * P.allowanceJ unitWeight))

theorem volume_pos : 0 < P.data.vol := by
  have := P.period
  have := P.pos
  change 0 < b*(4*π*R^2)
  positivity

theorem k_bound (t : ℝ) : P.data.vol * V.a.k t ∈ Icc (P.data.vol*V.lo) (P.profileUpper V) :=
  ⟨mul_le_mul_of_nonneg_left (V.lower _) P.volume_pos.le,
   le_max_of_le_left (le_max_of_le_left (mul_le_mul_of_nonneg_left (V.a.upper t) P.volume_pos.le))⟩

theorem d_bound (t : ℝ) : |P.data.vol * V.d t| ≤ P.profileUpper V := by
  rw [abs_mul,abs_of_pos P.volume_pos]
  exact le_max_of_le_left (le_max_of_le_right
    (mul_le_mul_of_nonneg_left (V.residual t) P.volume_pos.le))

theorem j_bound (g : Grid b R) (i : Fin n) (t : ℝ) :
    |P.profileGrid g V w i t| ≤ P.profileUpper V := by
  apply le_max_of_le_right
  unfold profileGrid
  split
  · exact le_max_of_le_left (P.M.grid_cap V.a g P.data.x P.data.w i t)
  rw [abs_mul,abs_of_nonneg (V.a.nonneg _)]
  exact le_max_of_le_right (mul_le_mul (V.a.upper t)
    (P.M.grid_cap unitWeight g P.data.x P.data.w i 0) (abs_nonneg _)
      ((V.a.nonneg t).trans (V.a.upper t)))

theorem grid_budget (g : Grid b R) :
    (P.varying V w g).Bounded (P.data.vol*V.lo) (P.profileUpper V) :=
  fun t => ⟨P.k_bound V (stamp g t),P.j_bound V w g t.1 (stamp g t),P.d_bound V (stamp g t)⟩

variable {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)

def varyingLimit (hu : Tendsto (fun i => (u i).m) atTop atTop) : Coefficients (Labels n b) where
  L x := P.data.vol * V.a.k x.2.1
  J x := P.onLine V w x.1 x.2.1
  d x := P.data.vol * V.d x.2.1
  ml := measurable_const.mul (V.a.cont.measurable.comp
    (measurable_subtypeVal.comp measurable_snd.fst))
  mj := measurable_from_prod_countable_right fun i => (P.onLine_cont V w hu i).measurable.comp
    (measurable_subtypeVal.comp measurable_fst)
  md := measurable_const.mul (V.cont.measurable.comp
    (measurable_subtypeVal.comp measurable_snd.fst))

include hu
theorem stamp_limit (x : Labels n b) :
    Tendsto (fun j => stamp (u j) x) atTop (𝓝 x.2.1.val) := by
  simp_rw [stamp_eq]
  exact Cube.tendsto_cell (fun j => (u j).he) (Grid.tendsto_e hu) _

theorem limit_budget :
    (P.varyingLimit V w hu).Bounded (P.data.vol*V.lo) (P.profileUpper V) := by
  intro x
  refine ⟨P.k_bound V x.2.1,?_,P.d_bound V x.2.1⟩
  exact le_of_tendsto (P.profileGrid_limit V w hu x.1 (stamp_limit hu x)).abs
    (Eventually.of_forall fun j => P.j_bound V w (u j) x.1 (stamp (u j) x))

end Ordered.RingModes.Model
end
