-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalCanonical
public import Ordered.Proofs.ThermalPowers

/-! Section 9. The pair of periods T and 2T need only the limit on a
single sequence, whose shorter even subperiod uses the same spatial
grid and the same time step. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace Ordered.RingModes.Model
open Thermal Longitude Charts.Latitude

variable {n : ℕ} {b R : ℝ} {c : Uniform} (P : Model n R b)

def logPair := 2 * log (circleZ P.M.band b P.firstLoop.Y) -
  log (circleZ P.M.band (2*b) P.secondLoop.Y)

def delta (g : Grid b R) (N : ℕ) [NeZero N] [NeZero (2*N)] :=
  2 * log (P.integral g N) - log (P.integral g (2*N))

def discretePair (g : Grid b R) :=
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let _ : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  P.delta g g.N

theorem fixed (u : ℕ → Grid b R) (steps : ∀ i, 2 ≤ (u i).N)
    (fine : Tendsto (fun i => (u i).m) atTop atTop) (h : GaussianSites.DegreeFour) :
    Tendsto (fun i => P.discretePair (u i)) atTop (𝓝 P.logPair) := by
  obtain ⟨h1,h2⟩ := P.jointMoments u steps fine h
  let W := P.firstW u P.firstLoop steps
  let W' := P.secondW u P.secondLoop steps
  have a : W.Inputs := by
    refine W.inputs_of_increments fine P.uniformTime.time ?_ P.firstLoop.increments h1
    intro i l _ r hl
    let _ : NeZero (u i).N := ⟨(u i).hN.ne'⟩
    exact P.increment (u i) (N := (u i).N) hl 1
  have a' : W'.Inputs := by
    refine W'.inputs_of_increments fine P.uniformTime.time.double ?_ P.secondLoop.increments h2
    intro i l _ r hl
    let _ : NeZero (2*(u i).N) := ⟨(Nat.mul_pos (by decide) (u i).hN).ne'⟩
    exact P.increment (u i) (N := 2*(u i).N) hl 2
  exact rl_limit_of_rows fine (fun i => P.factor_pos (u i)) (fun i => P.realize (u i))
    (fun i => P.realize' (u i)) W W' a a'

variable (g : Grid b R)
def lattice (N : ℕ) [NeZero N] (hn : 2 ≤ N) :
    TimeAction N g.e (P.S g).weight (P.S g).L (P.space g (le_refl spatialConstant)).lap :=
  ⟨hn,g.he,(P.space g (le_refl spatialConstant)).heat.hw,
    fun i => P.positive.trans_le (P.bounds i.1).1,
    (P.space g (le_refl spatialConstant)).heat.hLx⟩

def transfer : ThermalTrace.Action (Site n g.m) :=
  ThermalTrace.ofTime (P.lattice g 2 (le_refl _)) (P.bareMass g) (P.bareMass g) 1

theorem delta_eq {N m : ℕ} [NeZero N] [NeZero (2*N)] (hN : N = 2*(m+1)) :
    P.delta g N = (P.transfer g).difference m := by
  let a := P.lattice g N (by omega)
  let a' := P.lattice g (2*N) (by omega)
  let r := P.bareMass g
  rw [delta,← P.endpoint g (le_refl spatialConstant) a r rfl rfl rfl,
    ← P.endpoint g (le_refl spatialConstant) a' r rfl rfl rfl,
    ThermalTrace.trace_eq a r r 1 (m := m) (by omega),
    ThermalTrace.trace_eq a' r r 1 (m := m+m+1) (by omega)]
  rfl

theorem delta_anti {N M : ℕ} [NeZero N] [NeZero (2*N)] [NeZero M] [NeZero (2*M)]
    (hN : Even N) (hM : Even M) (hm : M ≤ N) :
    P.delta g N ∈ Icc 0 (P.delta g M) := by
  obtain ⟨k,hk⟩ := hN
  obtain ⟨l,hl⟩ := hM
  have h₀ := NeZero.ne N
  have h₁ := NeZero.ne M
  rw [P.delta_eq g (N := N) (m := k-1) (by omega), P.delta_eq g (N := M) (m := l-1) (by omega)]
  exact (P.transfer g).comparison (by omega)

end Ordered.RingModes.Model
end
