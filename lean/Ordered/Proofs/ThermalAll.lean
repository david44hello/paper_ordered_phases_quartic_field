-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalLongPair

/-! Section 9, all periods. At fixed T choose N = floor T and compare
each finite time circle to its subperiod T/N. No continuous transfer
spectrum or identification of limiting eigenvalues enters the proof. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace Ordered.RingModes.Model
open Thermal Longitude Charts.Latitude

variable {n : ℕ} {b T R D : ℝ} {c : Uniform} (P : Model n R T)

def subperiod (hb : 0 < b) : Model n R b :=
  ⟨P.rings,P.radius,hb,P.L,P.d,P.lower,P.upper,P.positive,P.bounds⟩

def budget (lo hi D : ℝ) : Uniform :=
  ⟨16,spatialConstant,lo,hi,Skeleton.cost hi,1,D + allowance hi⟩

theorem subperiod_constants (hb : b ∈ Icc (1:ℝ) 2) (hd : ∀ i, |P.d i| ≤ D) :
    (P.subperiod (zero_lt_one.trans_le hb.1)).Constants (budget P.lower P.upper D) :=
  ⟨hb,rfl,le_rfl,le_rfl,P.positive,le_rfl,le_rfl,le_rfl,
    fun i => add_le_add_left (hd i) _⟩

theorem unit_period (hT : 1 ≤ T) :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ b ∈ Icc (1:ℝ) 2 ∧ (N:ℝ)*b = T := by
  let N := ⌊T⌋₊
  have hn : 1 ≤ N := Nat.le_floor (by simpa using hT)
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨N,T / N,hn,⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩,?_⟩
  · rw [one_mul]
    exact Nat.floor_le (by linarith)
  · have he : T < (N:ℝ) + 1 := Nat.lt_floor_add_one T
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    linarith
  · field_simp

variable {N : ℕ}

def extendGrid (g : Grid b R) (hn : 0 < N) (he : (N:ℝ)*b = T) : Grid T R where
  m := g.m
  N := N*g.N
  e := g.e
  hm := g.hm
  hN := Nat.mul_pos hn g.hN
  he := g.he
  period := by push_cast; rw [mul_assoc,g.period,he]
  aspect := g.aspect

theorem extend_bound (hb : 0 < b) (hn : 0 < N) (he : (N:ℝ)*b = T)
    (g : Grid b R) (hev : Even g.N) :
    P.discretePair (extendGrid g hn he) ∈ Icc 0 ((P.subperiod hb).discretePair g) := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let _ : NeZero (2*g.N) := ⟨(Nat.mul_pos (by decide) g.hN).ne'⟩
  let _ : NeZero (N*g.N) := ⟨(Nat.mul_pos hn g.hN).ne'⟩
  let _ : NeZero (2*(N*g.N)) := ⟨(Nat.mul_pos (by decide) (Nat.mul_pos hn g.hN)).ne'⟩
  exact (P.subperiod hb).delta_anti g (N := N*g.N) (M := g.N)
    (hev.mul_left N) hev (Nat.le_mul_of_pos_left _ hn)

theorem all_periods (hT : 1 ≤ T) (hd : ∀ i, |P.d i| ≤ D)
    (z : Geometry.Prediction) (d : ThermalInfo.Signed) (h : GaussianSites.DegreeFour) :
    P.logPair ∈ Icc 0 ((budget P.lower P.upper D).cost * 4 * π * R ^ 2) := by
  obtain ⟨N,b,hn,hb,he⟩ := unit_period hT
  let Q := P.subperiod (zero_lt_one.trans_le hb.1)
  let q := P.subperiod_constants hb hd
  let u := fun i => extendGrid (q.mesh i) hn he
  have steps (i) : 2 ≤ (u i).N := (q.steps i).trans (Nat.le_mul_of_pos_left _ hn)
  apply isClosed_Icc.mem_of_tendsto (P.fixed u steps q.fine h)
  refine Eventually.of_forall fun i => ?_
  have hev : Even (q.mesh i).N := ⟨i+2,by change 2*(i+2) = _; omega⟩
  have hx := P.extend_bound (zero_lt_one.trans_le hb.1) hn he (q.mesh i) hev
  have hu := ((q.admissible z d i).atGrid.matched).bound Q.pos
    (by have := Q.rings; omega) Q.weights
  exact ⟨hx.1,hx.2.trans hu.2⟩

end Ordered.RingModes.Model
end
