-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModes
public import Ordered.Proofs.ThermalMesh
public import Ordered.Proofs.RingModesLabels
public import Ordered.Proofs.RingModesRealization

/-! The physical version of the two-period passage at fixed ring count.
One model determines both the radial modes and the site probes. The
normalized integration law uses independent labels for cell, time and
angle. Only the continuous interactions have to be identified as limits
of their cutoffs. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real
namespace Ordered.RingModes.Model
open Longitude Thermal

variable {n : ℕ} {b R : ℝ} {c : Uniform} (P : Model n R b)

def single (g : Grid b R) : Interaction :=
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  P.interaction g g.N

def double (g : Grid b R) : Interaction :=
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  P.interaction g (2*g.N)

def realize (g : Grid b R) : Realization (P.S g) g.e g.N (P.single g) :=
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  P.realization g g.N

def realize' (g : Grid b R) : Realization (P.S g) g.e (2*g.N) (P.double g) :=
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  P.realization g (2*g.N)

def AtGrid (c : Uniform) (g : Grid b R) : Prop :=
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  ∃ (B : Charts.Latitude.spatialConstant ≤ c.C₀)
    (u : Geometry g.N g.e b (P.S g).weight c) (hz : u.zhao),
    u.SpinData hz ∧ u.space = P.space g B ∧ u.lam = (P.S g).L ∧ u.r = P.bareMass g

variable {P} {g : Grid b R}

theorem Admissible.atGrid (h : P.Admissible c g) : P.AtGrid c g := by
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  obtain ⟨q,m,hm,he,hz,hs⟩ := h
  exact ⟨q.space,q.geometry (g := g) hm he,hz,hs,rfl,rfl,rfl⟩

theorem AtGrid.even (h : P.AtGrid c g) : 4 ≤ g.N ∧ Even g.N := by
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  obtain ⟨_,u,_⟩ := h
  have := u.hM
  have := u.even
  exact ⟨by omega,⟨u.M,by omega⟩⟩

theorem AtGrid.matched (h : P.AtGrid c g) :
    OnMesh c g P.data P.M
      (latticeZ P.M.band g (P.factor g) (P.realize g))
      (latticeZ P.M.band g (P.factor g) (P.realize' g)) := by
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  obtain ⟨B,u,hz,hc,hs,hl,hr⟩ := h
  exact P.onMesh g B u hz hc hs hl hr

variable (P)

structure Passage (c : Uniform) (Y Y' : Interaction) where
  g : ℕ → Grid b R
  fine : Tendsto (fun i => (g i).m) atTop atTop
  W : P.data.Realizes P.M P.labels g b (P.single ∘ g) Y
  W' : P.data.double.Realizes P.M P.labels g (2*b) (P.double ∘ g) Y'
  grid : ∀ i l, 1 ≤ l → ∀ m, l ≤ m → (W.grid m i).IncrementIndependent (W.grid l i)
  grid' : ∀ i l, 1 ≤ l → ∀ m, l ≤ m → (W'.grid m i).IncrementIndependent (W'.grid l i)
  limit : ∀ l, 1 ≤ l → ∀ m, l ≤ m → (W.limit m).IncrementIndependent (W.limit l)
  limit' : ∀ l, 1 ≤ l → ∀ m, l ≤ m → (W'.limit m).IncrementIndependent (W'.limit l)
  value : Y.V =ᵐ[Y.μ] Y.cutoffValue
  value' : Y'.V =ᵐ[Y'.μ] Y'.cutoffValue
  chaos : ∀ i, (P.single (g i)).Hypercontractive
  chaos' : ∀ i, (P.double (g i)).Hypercontractive
  cont : Y.Hypercontractive
  cont' : Y'.Hypercontractive
  finite : ∀ᶠ i in atTop, P.Admissible c (g i)

variable {P} {Y Y' : Interaction}

def Passage.periods (v : P.Passage c Y Y') : BasePeriods c R b
    (circleZ P.M.band b Y) (circleZ P.M.band (2*b) Y') where
  n := n
  hn := by have := P.rings; omega
  T := Labels n b
  E := Radial n
  G := P.data
  M := P.M
  weights := P.weights
  ν := P.labelLaw
  g := v.g
  fine := v.fine
  a := P.factor ∘ v.g
  positive i := P.factor_pos _
  X := P.single ∘ v.g
  X' := P.double ∘ v.g
  Y := Y
  Y' := Y'
  U i := P.realize _
  U' i := P.realize' _
  W := v.W
  W' := v.W'
  time := P.uniformTime
  grid := v.grid
  grid' := v.grid'
  limit := v.limit
  limit' := v.limit'
  chaos := ⟨fun i => by
    letI : NeZero (v.g i).N := ⟨(v.g i).hN.ne'⟩
    exact Eventually.of_forall (P.cutoff (v.g i) (v.g i).N),v.value,v.chaos,v.cont⟩
  chaos' := ⟨fun i => by
    letI : NeZero (2*(v.g i).N) := ⟨(Nat.mul_pos (by decide) (v.g i).hN).ne'⟩
    exact Eventually.of_forall (P.cutoff (v.g i) (2*(v.g i).N)),v.value',v.chaos',v.cont'⟩
  finite := v.finite.mono fun _ h => h.atGrid.matched
  first := rfl
  second := rfl

end Ordered.RingModes.Model

namespace Ordered.Thermal
open Ordered.Longitude Ordered.Pressure

/-- The repeated transfer for the physical ring model. The radius
and number of rings satisfy the bounds in RingModes.Model. -/
structure Spectral (c : Uniform) (R ZL ZT : ℝ) where
  N : ℕ
  positive : 0 < N
  b : ℝ
  period : N * b = halfTime R
  range : b ∈ Icc (1:ℝ) 2
  n : ℕ
  model : RingModes.Model n R b
  Y : Interaction
  Y' : Interaction
  base : model.Passage c Y Y'
  values : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ values i
  head_pos : 0 < values 0
  one : HasSum (fun i => values i ^ 1) (circleZ model.M.band b Y)
  two : HasSum (fun i => values i ^ 2) (circleZ model.M.band (2*b) Y')
  short : HasSum (fun i => values i ^ N) ZL
  full : HasSum (fun i => values i ^ (2*N)) ZT

variable {c : Uniform} {R A ZL ZT : ℝ} {D : ℕ → Traces}

def Spectral.repeated (p : Spectral c R ZL ZT) : Repeated c R ZL ZT where
  N := p.N
  positive := p.positive
  b := p.b
  period := p.period
  range := p.range
  Z₁ := circleZ p.model.M.band p.b p.Y
  Z₂ := circleZ p.model.M.band (2*p.b) p.Y'
  base := p.base.periods
  values := p.values
  nonneg := p.nonneg
  head_pos := p.head_pos
  one := p.one
  two := p.two
  short := p.short
  full := p.full

theorem Spectral.valid (p : Spectral c R ZL ZT) :
    1 ≤ R ∧ 2 ≤ p.n ∧ ∀ᶠ i in atTop, 4 ≤ (p.base.g i).N ∧ Even (p.base.g i).N :=
  ⟨p.model.radius,p.model.rings,p.base.finite.mono fun _ h => h.atGrid.even⟩

def Physical (D : ℕ → Traces) (R A : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ x ∈ Icc (1:ℝ) 5, ∃ u : Uniform,
    u.cost * 4 * π ≤ A ∧ Nonempty (Spectral u R ((D m).short x) ((D m).full x))

theorem Physical.grids (h : Physical D R A) : Grids D R A := by
  filter_upwards [h] with i hi
  intro x hx
  obtain ⟨u,hu,⟨p⟩⟩ := hi x hx
  exact ⟨u,hu,⟨p.repeated⟩⟩

theorem Physical.thermal (h : Physical D R A) (hR : 0 < R) :
    ∀ᶠ m in atTop, (D m).ThermalBound (A * R^2) := h.grids.thermal hR

end Ordered.Thermal
end
