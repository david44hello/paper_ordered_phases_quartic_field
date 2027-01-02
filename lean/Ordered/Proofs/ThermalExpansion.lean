-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalStretch
public import Ordered.Proofs.ThermalPublished
public import Ordered.Proofs.ThermalLoop

/-! Section 21. Start from one admissible short transverse geometry.
The underlying action is unchanged when the number of axial steps grows.
The two-copy bound controls the loss on replacing any longer even side
by its integral multiple. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Thermal.Geometry
open ThermalTrace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c)

def axial : Action I :=
  ⟨ε,w,g.lam,fun i => (1-1)*g.start i + 1*g.r i,g.space.lap,
    g.step,g.space.heat.hw,g.pos,g.space.heat.hLx⟩

theorem short_bound (z : Prediction) (d : ThermalInfo.Signed) :
    g.axial.difference (g.M-1) ≤ c.cost * ∑ i, w i := by
  let u := g.dataOfPlanes (z g)
  have h := (estimate u (g.comparisons (z g) (g.spin_inputs (z g) (g.spin d (z g))))).2
  have he := g.even
  have hm := g.hM
  unfold GraphData.Z_b GraphData.Z_2b at h
  rw [trace_eq u.first u.start u.r 1 (m := g.M-1) (by omega),
    trace_eq u.second u.start u.r 1 (m := g.M-1+(g.M-1)+1) (by omega)] at h
  exact h

theorem multiple (z : Prediction) (d : ThermalInfo.Signed)
    {m : ℕ} (hm : g.M ≤ m+1) (k : ℕ) :
    log (g.axial.trace m) - log (g.axial.trace (Action.index m k)) / ((k:ℝ)+1) ∈
      Icc 0 (c.cost * ∑ i, w i) := by
  have h := g.axial.stretch m k
  exact ⟨h.1,h.2.trans ((g.axial.decreasing (by omega : g.M-1 ≤ m)).trans (g.short_bound z d))⟩

theorem length {L m : ℕ} [NeZero L] (a : TimeAction L ε w g.lam g.space.lap)
    (he : L = 2*(m+1)) :
    a.Z g.start g.r 1 = g.axial.trace m :=
  trace_eq a g.start g.r 1 (by omega : L = m+1+(m+1))

theorem stretch_integrals (z : Prediction) (d : ThermalInfo.Signed)
    {m L k : ℕ} [NeZero L] [NeZero ((k+1)*L)] (hm : g.M ≤ m+1)
    (he : L = 2*(m+1)) (a : TimeAction L ε w g.lam g.space.lap)
    (a' : TimeAction ((k+1)*L) ε w g.lam g.space.lap) :
    log (a.Z g.start g.r 1) - log (a'.Z g.start g.r 1) / ((k:ℝ)+1) ∈
      Icc 0 (c.cost * ∑ i, w i) := by
  have he' : (k+1)*L = 2*(Action.index m k + 1) := by rw [he]; unfold Action.index; ring
  rw [g.length a he,g.length a' he']
  exact g.multiple z d hm k

end Ordered.Thermal.Geometry
end
