-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalDiscrete
public import Ordered.Proofs.ThermalTrace
public import Ordered.Proofs.ThermalGas
public import Ordered.Proofs.Longitude
public import Ordered.Proofs.LongitudeBound
public import Ordered.Proofs.PressureThermal

/-! The period used by the reflected annulus is much larger than the
period of the strip argument. First take the fixed-ring limit at a
period between one and two, then use powers of one positive transfer. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Real
namespace Ordered.Thermal
open Longitude

variable {R b : ℝ} {n : ℕ} {c : Uniform}
  {T E : Type} [MeasurableSpace T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Rings T (Fin n) E} {M : Meridian E}

/-- Longitude and time in the exact convention used in the Wick action.
Both partition functions enter at their physical endpoint. A common
factor per time step cancels even when it depends on the grid. -/
def OnMesh (c : Uniform) (g : Grid b R) (G : Rings T (Fin n) E) (M : Meridian E)
    (z z' : ℝ) : Prop :=
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  letI : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  let K := G.slice M g
  ∃ (v : Geometry g.N g.e b K.weight c) (h : v.zhao),
    v.SpinData h ∧
    (∃ hR hn hw hB, v.space = Spatial.of_grid G M g hR hn hw hB) ∧
    v.lam = K.L ∧
    (∀ i, v.r i = mass (K.L i) (K.v i) (K.J i) (K.d i)) ∧
    ∃ t : ℝ, 0 < t ∧ (v.dataOfPlanes h).Z_b 1 = t ^ g.N * z ∧
      (v.dataOfPlanes h).Z_2b 1 = t ^ (2*g.N) * z'

omit [MeasurableSpace T] in
theorem grid_area (hR : 0 < R) (hn : 0 < n) (g : Grid b R) (M : Meridian E)
    (hw : ∀ i, G.w i = latitudeCellWeight R n i) :
    (∑ i, (G.slice M g).weight i) = 4 * π * R ^ 2 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simpa only [Rings.slice,hw,mul_comm (latitudeCellWeight _ _ _)] using
    latitude_total_spatial_weight hR hn g.hm

omit [MeasurableSpace T] in
theorem OnMesh.bound {g : Grid b R} {z z' : ℝ} (h : OnMesh c g G M z z')
    (hR : 0 < R) (hn : 0 < n) (hw : ∀ i, G.w i = latitudeCellWeight R n i) :
    2 * Real.log z - Real.log z' ∈ Icc 0 (c.cost * 4 * π * R ^ 2) := by
  let : NeZero g.N := ⟨g.hN.ne'⟩
  let : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  obtain ⟨v,hp,hc,_,_,_,t,ht,h₁,h₂⟩ := h
  let u := v.dataOfPlanes hp
  have hz : z ≠ 0 := (mul_ne_zero_iff.mp
    ((u.hZb_pos 1 ⟨zero_le_one, le_rfl⟩).ne' ∘ (h₁.trans ·))).2
  have hz' : z' ≠ 0 := (mul_ne_zero_iff.mp
    ((u.hZ2b_pos 1 ⟨zero_le_one, le_rfl⟩).ne' ∘ (h₂.trans ·))).2
  have he := ThermalTrace.estimate u (v.comparisons hp (v.spin_inputs hp hc))
  rw [h₁,h₂, Real.log_mul (pow_pos ht _).ne' hz, Real.log_mul (pow_pos ht _).ne' hz',
    Real.log_pow, Real.log_pow, grid_area hR hn g M hw] at he
  push_cast at he
  rw [show 2*(g.N*Real.log t+Real.log z)-(2*g.N*Real.log t+Real.log z') =
      2*Real.log z-Real.log z' by ring, ← mul_assoc, ← mul_assoc] at he
  exact he

/-- One continuous meridian at the two base periods. The ordered field
coefficients, the line counterterm and the measure of each latitude
agree between the thermal and Wick calculations. -/
structure BasePeriods (c : Uniform) (R b Z₁ Z₂ : ℝ) where
  n : ℕ
  hn : 0 < n
  T : Type
  [mT : MeasurableSpace T]
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  G : Rings T (Fin n) E
  M : Meridian E
  weights : ∀ i, G.w i = latitudeCellWeight R n i
  ν : ProbabilityMeasure T
  g : ℕ → Grid b R
  fine : Tendsto (fun i => (g i).m) atTop atTop
  a : ℕ → ℝ
  positive : ∀ i, 0 < a i
  X : ℕ → Interaction
  X' : ℕ → Interaction
  Y : Interaction
  Y' : Interaction
  U : ∀ i, Realization (G.slice M (g i)) (g i).e (g i).N (X i)
  U' : ∀ i, Realization (G.slice M (g i)) (g i).e (2*(g i).N) (X' i)
  W : G.Realizes M ν.toMeasure g b X Y
  W' : G.double.Realizes M ν.toMeasure g (2*b) X' Y'
  time : Row.UniformTime ν.toMeasure G.time b
  grid : ∀ i n, 1 ≤ n → ∀ m, n ≤ m → (W.grid m i).IncrementIndependent (W.grid n i)
  grid' : ∀ i n, 1 ≤ n → ∀ m, n ≤ m → (W'.grid m i).IncrementIndependent (W'.grid n i)
  limit : ∀ n, 1 ≤ n → ∀ m, n ≤ m → (W.limit m).IncrementIndependent (W.limit n)
  limit' : ∀ n, 1 ≤ n → ∀ m, n ≤ m → (W'.limit m).IncrementIndependent (W'.limit n)
  chaos : Rings.Realizes.InteractionInput X Y
  chaos' : Rings.Realizes.InteractionInput X' Y'
  finite : ∀ᶠ i in atTop, OnMesh c (g i) G M
    (latticeZ M.band (g i) (a i) (U i)) (latticeZ M.band (g i) (a i) (U' i))
  first : Z₁ = circleZ M.band b Y
  second : Z₂ = circleZ M.band (2*b) Y'

attribute [instance] BasePeriods.mT BasePeriods.ng BasePeriods.ip BasePeriods.fd

theorem BasePeriods.bound {Z₁ Z₂ : ℝ} (p : BasePeriods c R b Z₁ Z₂) (hR : 0 < R) :
    2 * Real.log Z₁ - Real.log Z₂ ∈ Icc 0 (c.cost * 4 * π * R ^ 2) := by
  simp only [p.first,p.second]
  exact rl_thermal_of_rows p.fine p.positive p.U p.U' p.W p.W'
    (p.W.inputs_of_increments p.fine p.time.time p.grid p.limit p.chaos)
    (p.W'.inputs_of_increments p.fine p.time.time.double p.grid' p.limit' p.chaos')
    (p.finite.mono fun _ h => h.bound hR p.hn p.weights)

open Pressure

/-- All four spectral traces refer to one and the same period-b operator.
The period b is chosen after the half-time, independently of the rings. -/
structure Repeated (c : Uniform) (R ZL ZT : ℝ) where
  N : ℕ
  positive : 0 < N
  b : ℝ
  period : N * b = halfTime R
  range : b ∈ Icc (1:ℝ) 2
  Z₁ : ℝ
  Z₂ : ℝ
  base : BasePeriods c R b Z₁ Z₂
  values : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ values i
  head_pos : 0 < values 0
  one : HasSum (fun i => values i ^ 1) Z₁
  two : HasSum (fun i => values i ^ 2) Z₂
  short : HasSum (fun i => values i ^ N) ZL
  full : HasSum (fun i => values i ^ (2*N)) ZT

theorem Repeated.thermal {ZL ZT : ℝ} (p : Repeated c R ZL ZT) (hR : 0 < R) :
    2 * Real.log ZL - Real.log ZT ∈ Icc 0 (c.cost * 4 * π * R ^ 2) :=
  ThermalSpectrum.bound p.positive
    ⟨p.values,p.nonneg,p.head_pos,p.Z₁,p.Z₂,p.one,p.two,p.short,p.full,
      (p.base.bound hR).2⟩

theorem ratio {D : Traces} (hR : 0 < R)
    (h : ∀ x ∈ Icc (1:ℝ) 5, Nonempty (Repeated c R (D.short x) (D.full x))) :
    D.ThermalBound (c.cost * 4 * π * R ^ 2) :=
  fun x hx => (h x hx).some.thermal hR

/-- The constant in the power trace comparison is uniform over
profiles even when the short meshes and the spectra vary. -/
def Grids (D : ℕ → Traces) (R A : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ x ∈ Icc (1:ℝ) 5, ∃ u : Uniform,
    u.cost * 4 * π ≤ A ∧ Nonempty (Repeated u R ((D m).short x) ((D m).full x))

theorem Grids.thermal {D : ℕ → Traces} {A : ℝ} (h : Grids D R A) (hR : 0 < R) :
    ∀ᶠ m in atTop, (D m).ThermalBound (A * R^2) := by
  filter_upwards [h] with m hm
  intro x hx
  obtain ⟨u,hu,⟨p⟩⟩ := hm x hx
  exact ⟨(p.thermal hR).1,(p.thermal hR).2.trans
    (mul_le_mul_of_nonneg_right hu (sq_nonneg R))⟩

end Ordered.Thermal
end
