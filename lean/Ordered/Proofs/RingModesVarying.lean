-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalWeightedLine
public import Ordered.Proofs.LongitudeWeightedBound
public import Ordered.Proofs.LongitudeChangeLoop
public import Ordered.Proofs.ThermalCanonical
public import Ordered.Proofs.LongitudeProfile
public import Ordered.Proofs.RingModesSampling

/-! Section 11. Both choices of the cubic prescription use one
time-dependent quartic and one bounded residual. In the frozen case
only the vertex at the observation time carries the profile. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Ordered.RingModes

open Longitude Thermal

structure Temporal where
  a : Weight
  lo : ℝ
  positive : 0 < lo
  lower : ∀ t, lo ≤ a.k t
  d : ℝ → ℝ
  cont : Continuous d
  D : ℝ
  residual : ∀ t, |d t| ≤ D

def unitWeight : Weight :=
  ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,1,fun _ => le_rfl⟩

namespace Model

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R)
    (V : Temporal) (weighted : Bool)

def profileGrid (i : Fin n) (t : ℝ) :=
  if weighted then P.Jg g V.a i t else V.a.k t * P.Jg g unitWeight i 0

def onLine (i : Fin n) (t : ℝ) :=
  if weighted then P.Jc V.a i t else V.a.k t * P.Jc unitWeight i 0

def stamp (g : Grid b R) (x : Labels n b) :=
  (Sample.bin g.N g.hN x.2.1).val * g.e

theorem stamp_eq (x : Labels n b) :
    stamp g x = Cube.cell g.e x.2.1 :=
  by simpa only [one_mul,stamp] using
    (Sample.time_cell g.hN one_pos g.he (g.period.trans (one_mul b).symm) x.2.1).symm

include P in
theorem read_meas (f : Fin n → ℝ → ℝ) :
    Measurable (fun x : Labels n b => f x.1 (stamp g x)) := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  have he : Measurable (label (n := n) g g.N) :=
    measurable_to_countable' (fun i => P.cellSet_meas g i)
  exact (measurable_of_countable (fun c : Cell n g.m g.N => f c.2.1 (c.1.val*g.e))).comp he

def varying (B : Bool) (g : Grid b R) : Coefficients (Labels n b) where
  L x := P.data.vol * V.a.k (stamp g x)
  J x := P.profileGrid g V B x.1 (stamp g x)
  d x := P.data.vol * V.d (stamp g x)
  ml := P.read_meas g (fun _ t => P.data.vol * V.a.k t)
  mj := P.read_meas g (P.profileGrid g V B)
  md := P.read_meas g (fun _ t => P.data.vol * V.d t)

variable {g} {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
include hu

theorem onLine_cont (i : Fin n) : Continuous (P.onLine V weighted i) := by
  cases weighted
  · exact V.a.cont.mul continuous_const
  exact P.M.weighted_continuous V.a hu _ _ _

theorem profileGrid_limit (i : Fin n) {r : ℕ → ℝ} {s : ℝ} (hr : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun j => P.profileGrid (u j) V weighted i (r j)) atTop
      (𝓝 (P.onLine V weighted i s)) := by
  cases weighted
  · exact (V.a.cont.continuousAt.tendsto.comp hr).mul
      (P.M.weighted_limit unitWeight hu _ _ i (tendsto_const_nhds (x := (0:ℝ))))
  exact P.M.weighted_limit V.a hu _ _ i hr

end Model
end Ordered.RingModes
end
