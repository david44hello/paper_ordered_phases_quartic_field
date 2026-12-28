-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalPhysical
public import Ordered.Proofs.ThermalPublished
public import Ordered.Proofs.RingModesBrownian
public import Ordered.Proofs.RingModesIndependence
public import Ordered.Proofs.RingModesNoise

/-! At fixed rings use the explicit grid with m = i+2 longitudes and
2m time steps per basic period. The second period has 4m steps and
the same spatial grid. Both limits use the Brownian construction. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real

namespace Ordered.RingModes.Model
open Thermal Longitude

variable {n : ℕ} {b R : ℝ} {c : Uniform} {P : Model n R b}

def Constants.mesh (q : P.Constants c) (i : ℕ) : Grid b R where
  m := i+2
  N := 2*(i+2)
  e := b / ((2*((i:ℝ)+2)))
  hm := by omega
  hN := by omega
  he := by have := P.period; positivity
  period := by
    push_cast
    field_simp
  aspect := by
    push_cast
    have ht : b ≤ 2 := q.period.2
    have hπ := Real.pi_gt_three
    have hr := P.radius
    field_simp
    nlinarith

theorem Constants.admissible (q : P.Constants c) (z : Geometry.Prediction)
    (d : ThermalInfo.Signed) (i : ℕ) : P.Admissible c (q.mesh i) := by
  let g := q.mesh i
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  have hl : 2 ≤ i+2 := by omega
  have he : g.N = 2*(i+2) := rfl
  let u := q.geometry (g := g) hl he
  exact ⟨q,i+2,hl,he,z u,u.spin d (z u)⟩

theorem Constants.fine (q : P.Constants c) :
    Tendsto (fun i => (q.mesh i).m) atTop atTop :=
  tendsto_atTop_mono (fun i => show i ≤ i + 2 by omega) tendsto_id

theorem Constants.steps (q : P.Constants c) (i : ℕ) : 2 ≤ (q.mesh i).N := by
  change 2 ≤ 2*(i+2)
  omega

def firstLoop (P : Model n R b) := Noise.brownian.first P
def secondLoop (P : Model n R b) := Noise.brownian.second P

structure Moments (q : P.Constants c) : Prop where
  mesh : ∀ i, (P.single (q.mesh i)).Hypercontractive
  mesh' : ∀ i, (P.double (q.mesh i)).Hypercontractive
  first : P.firstLoop.Y.Hypercontractive
  second : P.secondLoop.Y.Hypercontractive

def Constants.passage (q : P.Constants c) (z : Geometry.Prediction) (d : ThermalInfo.Signed)
    (h : Moments q) : P.Passage c P.firstLoop.Y P.secondLoop.Y where
  g := q.mesh
  fine := q.fine
  W := P.firstW q.mesh P.firstLoop q.steps
  W' := P.secondW q.mesh P.secondLoop q.steps
  grid := by
    intro i l _ r hl
    let g := q.mesh i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    exact P.increment g (N := g.N) hl 1
  grid' := by
    intro i l _ r hl
    let g := q.mesh i
    let _ : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
    exact P.increment g (N := 2*g.N) hl 2
  limit := P.firstLoop.increments
  limit' := P.secondLoop.increments
  value := P.firstLoop.value
  value' := P.secondLoop.value
  chaos := h.mesh
  chaos' := h.mesh'
  cont := h.first
  cont' := h.second
  finite := Eventually.of_forall (q.admissible z d)

theorem Constants.bound (q : P.Constants c) (z : Geometry.Prediction) (d : ThermalInfo.Signed)
    (h : Moments q) :
    2 * Real.log (circleZ P.M.band b P.firstLoop.Y) -
      Real.log (circleZ P.M.band (2*b) P.secondLoop.Y) ∈ Icc 0 (c.cost * 4 * π * R ^ 2) :=
  (q.passage z d h).periods.bound P.pos

end Ordered.RingModes.Model
end
