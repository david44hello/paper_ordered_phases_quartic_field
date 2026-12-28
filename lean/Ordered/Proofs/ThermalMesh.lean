-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalWindow
public import Ordered.Proofs.ThermalGas

/-! Uniform constants for the finite thermal problem. The only mass
allowance is a bound on the residual profile plus the explicit cost of
the omitted images. The actual bare mass is computed, not supplied. -/
@[expose] public section
noncomputable section
open Set
namespace Ordered.RingModes.Model

open Charts.Latitude Thermal Longitude
variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R) (c : Uniform)

structure Constants : Prop where
  period : b ∈ Icc (1:ℝ) 2
  unit : c.v₀ = 1
  space : spatialConstant ≤ c.C₀
  time : 16 ≤ c.C_t
  lower : 0 < c.lam_min
  low : c.lam_min ≤ P.lower
  high : P.upper ≤ c.lam_max
  budget : Skeleton.cost c.lam_max ≤ c.c_skel
  residual : ∀ i, |P.d i| + allowance P.upper ≤ c.D

variable {P g c}

theorem Constants.cap (h : P.Constants c) : 0 ≤ c.lam_max := by
  let i : Fin n := ⟨0,by have := P.rings; omega⟩
  exact P.positive.le.trans ((P.bounds i).1.trans ((P.bounds i).2.trans h.high))

variable [NeZero g.N] [NeZero (2*g.N)]

def Constants.geometry (h : P.Constants c) {m : ℕ} (hm : 2 ≤ m) (he : g.N = 2*m) :
    Geometry g.N g.e b (P.S g).weight c where
  M := m
  hM := hm
  even := he
  lam := (P.S g).L
  r := P.bareMass g
  space := P.space g h.space
  step := g.he
  base := h.period
  period := g.period.symm
  constant := h.time
  hlam_min_pos := h.lower
  hlam_lo i := h.low.trans (P.bounds i.1).1
  hlam_hi i := (P.bounds i.1).2.trans h.high
  cap := h.cap
  budget := h.budget
  hv₀ := h.unit.ge
  hr_diff i := by
    have h₁ : 2 ≤ g.N := by omega
    have eq : prodRefBareMass g.N g.e (P.S g).weight (P.S g).L
        (TimeWalk.heat (N := g.N) g.e) (P.space g h.space).kernel c.v₀ (0,i) =
          P.periodicMass g i := by
      rw [h.unit]
      exact P.mass_eq g h.space i
    rw [eq]
    exact (P.distance g h₁ h.period.1 i).trans (h.residual i.1)

/-- The actual graph data at an even refinement. Only the two cited
finite-spin inputs remain after the numerical hypotheses. -/
def Admissible (P : Model n R b) (c : Uniform) (g : Grid b R) : Prop :=
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  ∃ (h : P.Constants c) (m : ℕ) (hm : 2 ≤ m) (he : g.N = 2*m),
    ∃ hz : (h.geometry (g := g) hm he).zhao, (h.geometry (g := g) hm he).SpinData hz

end Ordered.RingModes.Model
end
