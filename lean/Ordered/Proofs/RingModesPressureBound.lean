-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVaryingPressure
public import Ordered.Proofs.ThermalVariableGas

/-! Section 11. The coefficient of area times total variation is
independent of all mesh counts, the period and the radius. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Ordered.RingModes
open Thermal Thermal.Varying Charts.Latitude FiniteParts Longitude

structure Variation (V : Temporal) (b J : ℝ) where
  derivative : ℝ → ℝ
  periodic : Function.Periodic V.a.k b
  nonneg : 0 ≤ J
  lipschitz : ∀ s t, |V.a.k s - V.a.k t| ≤ J*|s-t|
  repeats : Function.Periodic derivative b
  meas : Measurable derivative
  bv : BoundedVariationOn derivative (Icc 0 b)
  primitive : ∀ x y, x ≤ y → V.a.k y - V.a.k x = ∫ t in x..y, derivative t

variable {V : Temporal} {b J R : ℝ} {n : ℕ}

def Variation.size (v : Variation V b J) :=
  (eVariationOn v.derivative (Icc 0 b)).toReal

def pressureCost (lo hi D J : ℝ) :=
  let S := spatialConstant
  let A := 4*16*S
  let B := Fold.allowance 6 S
  let H := 96*hi*(4608*exp 1*(3*S)^2)*J + (D+Varying.coefficient hi (7*A)*B)
  (max 0 (diagCost A hi lo (Skeleton.cost hi) H B)/2) * (48*hi*(1536*(3*S)^2))

namespace Model
variable (P : Model n R b) (v : Variation V b J)

theorem variation_finite (v : Variation V b J) (g : Grid b R)
    (h : 2 ≤ g.N) (hb : 1 ≤ b) (d : ThermalInfo.Signed) :
    |P.pressureDiff V g h hb| ≤
      pressureCost V.lo V.a.cap V.D J * (4*π*R^2) * v.size := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let M := P.gas g V h hb
  let S := P.space g (le_refl spatialConstant)
  have h₀ : 1 ≤ (g.N:ℝ)*g.e := hb.trans_eq g.period.symm
  have h₁ : Function.Periodic V.a.k (g.N*g.e) := by rw [g.period]; exact v.periodic
  have hγ (i : IndexAt n g) : M.γ i = varianceLine (P.H g) i.2 := by
    change (P.S g).v i.2 = _
    rw [P.variance,varianceLine,P.line_eq]
  have hp := Varying.periodic h g.he h₀ S.heat M
    (fun _ => rfl) hγ (fun _ => rfl) V.a.nonneg V.a.upper h₁
  have h' : Function.Periodic v.derivative (g.N*(P.H g).ε) := by
    change Function.Periodic v.derivative (g.N*g.e)
    rw [g.period]; exact v.repeats
  have hv : BoundedVariationOn v.derivative (Icc 0 (g.N*(P.H g).ε)) := by
    change BoundedVariationOn v.derivative (Icc 0 (g.N*g.e))
    rw [g.period]; exact v.bv
  have hD : 0 ≤ V.D := (abs_nonneg _).trans (V.residual 0)
  have hx := (hp.pressure (d := residual V g) rfl V.positive V.lower hD
    (fun t _ => V.residual _) v.nonneg v.lipschitz h' v.meas hv v.primitive
    (d.fields.graph hp.heat.hω hp.heat.hL M.hk_pos _)).2.2.2
  have ha : ∑ i, (P.H g).w i = 4*π*R^2 :=
    Thermal.grid_area P.pos (by have := P.rings; omega) g P.M P.weights
  change |P.pressureDiff V g h hb| ≤ pressureCost V.lo V.a.cap V.D J *
    (∑ i, (P.H g).w i) * (eVariationOn v.derivative (Icc 0 (g.N*g.e))).toReal at hx
  rw [ha,g.period] at hx
  exact hx

theorem variation_circle (v : Variation V b J) {u : ℕ → Grid b R}
    (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N) (hb : 1 ≤ b) (d : ThermalInfo.Signed)
    (hc : GaussianSites.DegreeFour) :
    |log (P.changing V true hu hn).law.weight - log (P.changing V false hu hn).law.weight| ≤
      pressureCost V.lo V.a.cap V.D J * (4*π*R^2) * v.size :=
  le_of_tendsto (P.pressure_limit V hu hn hb hc).abs
    (Eventually.of_forall fun i => P.variation_finite v (u i) (hn i) hb d)

end Model
end Ordered.RingModes
end
