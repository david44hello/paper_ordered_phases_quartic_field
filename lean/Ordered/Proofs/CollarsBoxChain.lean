-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsBox

/-! For two cubes at one mesh the two intermediate rectangles are
explicit. Only the limiting values on cubes have to be identified. -/
@[expose] public section
noncomputable section
open Real Set Filter
namespace Ordered.Collars
open Thermal

structure Side (H : ℝ) where
  m : ℕ
  M : ℕ
  ε : ℝ
  nm : 2 ≤ M
  step : 0 < ε
  period : ((2*M:ℕ):ℝ)*ε ∈ Icc 1 2
  longer : M ≤ m+1
  length : H = ((2*(m+1):ℕ):ℝ)*ε
  large : 2 ≤ H

namespace Side

variable {H : ℝ} (P : Side H)

def N := 2*(P.m+1)
instance : NeZero P.N := ⟨by unfold N; omega⟩
theorem two : 2 ≤ P.N := by unfold N; omega

def box (a b : ℕ) [NeZero a] [NeZero b] : Box where
  X := a*P.N
  Y := b*P.N
  M := P.M
  ε := P.ε
  nx := P.two.trans (Nat.le_mul_of_pos_left _ (NeZero.pos a))
  ny := P.two.trans (Nat.le_mul_of_pos_left _ (NeZero.pos b))
  nm := P.nm
  step := P.step
  x := by
    have h : 1 ≤ (P.N:ℝ)*P.ε := (le_trans one_le_two P.large).trans_eq P.length
    exact h.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (NeZero.pos a))) P.step.le)
  y := by
    have h : 1 ≤ (P.N:ℝ)*P.ε := (le_trans one_le_two P.large).trans_eq P.length
    exact h.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (NeZero.pos b))) P.step.le)
  range := P.period

variable {lo hi D : ℝ} (F : PairGas lo hi D) (s : ℝ)

def start := F.value P.N P.N P.N P.ε s
def finish (n : ℕ) [NeZero n] := F.value (n*P.N) (n*P.N) (n*P.N) P.ε s
def first (n : ℕ) [NeZero n] := F.value P.N P.N (n*P.N) P.ε s
def second (n : ℕ) [NeZero n] := F.value P.N (n*P.N) (n*P.N) P.ε s

theorem chain (n : ℕ) [NeZero n] (z : Geometry.Prediction) (t : ThermalInfo.Signed) :
    let C := PairGas.charge lo hi D
    Nonempty (Rectangle n H C (P.start F s) (P.first F s n)) ∧
      Nonempty (Rectangle n H C (P.first F s n) (P.second F s n)) ∧
      Nonempty (Rectangle n H C (P.second F s n) (P.finish F s n)) := by
  have h (a b : ℕ) [NeZero a] [NeZero b] :
      Nonempty (Rectangle n H (PairGas.charge lo hi D)
        (F.value P.N (a*P.N) (b*P.N) P.ε s)
        (F.value (a*P.N) (b*P.N) (n*P.N) P.ε s)) := by
    rw [← F.rotate (n*P.N)]
    exact F.change (P.box a b) P.longer (show P.N = 2*(P.m+1) from rfl) P.length z t s
  exact ⟨by simpa only [one_mul] using! h 1 1,
    by simpa only [one_mul] using! h 1 n,h n n⟩

end Side
end Ordered.Collars
end
