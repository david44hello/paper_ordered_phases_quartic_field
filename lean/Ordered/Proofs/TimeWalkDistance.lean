-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! ## Circular distance and the centered lift -/

variable {N : ℕ} {ε : ℝ}

/-- Geodesic distance of the time coordinates. -/
def circle (ε : ℝ) (x y : ZMod N) : ℝ :=
  ε * ((y-x).valMinAbs.natAbs : ℝ)

theorem circle_nonneg (he : 0 < ε) (x y : ZMod N) : 0 ≤ circle ε x y :=
  mul_nonneg he.le (Nat.cast_nonneg _)

@[simp] theorem circle_self (ε : ℝ) (x : ZMod N) : circle ε x x = 0 := by simp [circle]

theorem circle_symm (ε : ℝ) (x y : ZMod N) : circle ε x y = circle ε y x := by
  rw [circle, circle, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem circle_triangle (he : 0 < ε) (x y z : ZMod N) :
    circle ε x z ≤ circle ε x y + circle ε y z := by
  unfold circle
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  have h := (ZMod.natAbs_valMinAbs_add_le (y-x) (z-y)).trans (Int.natAbs_add_le ..)
  rw [show y-x+(z-y) = z-x by abel] at h
  exact_mod_cast h

theorem circle_half [NeZero N] (he : 0 < ε) (x y : ZMod N) : circle ε x y ≤ N * ε / 2 := by
  have h : (2:ℝ) * (y-x).valMinAbs.natAbs ≤ N := by
    exact_mod_cast (show 2 * (y-x).valMinAbs.natAbs ≤ N by
      have := (y-x).natAbs_valMinAbs_le
      omega)
  unfold circle
  linarith [mul_le_mul_of_nonneg_left h he.le]

theorem circle_sq (ε : ℝ) (x y : ZMod N) :
    circle ε x y ^ 2 = ε ^ 2 * ((y-x).valMinAbs : ℝ) ^ 2 := by
  have h (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [circle, mul_pow, h, sq_abs]

theorem circle_lift_sq [NeZero N] (ε : ℝ) (x y : ZMod N) {k : ℤ} (hk : y-x = (k : ZMod N)) :
    circle ε x y ^ 2 ≤ ε ^ 2 * (k : ℝ) ^ 2 := by
  have h := ZMod.natAbs_min_of_le_div_two N (y-x).valMinAbs k
    (by rw [ZMod.coe_valMinAbs, hk]) (y-x).natAbs_valMinAbs_le
  have h' : |((y-x).valMinAbs : ℝ)| ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast h
  rw [circle_sq, ← sq_abs ((y-x).valMinAbs : ℝ), ← sq_abs (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h' 2) (sq_nonneg _)

/-- The second difference is bounded above even at the cut locus. -/
theorem circle_second [NeZero N] (ε : ℝ) (x y : ZMod N) :
    circle ε x (y+1)^2 + circle ε x (y-1)^2 - 2 * circle ε x y ^ 2 ≤ 2 * ε ^ 2 := by
  have hp := circle_lift_sq ε x (y+1) (k := (y-x).valMinAbs + 1) (by
    rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one]; abel)
  have hm := circle_lift_sq ε x (y-1) (k := (y-x).valMinAbs - 1) (by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_one]; abel)
  push_cast at hp hm
  rw [circle_sq ε x y]
  linarith

/-- Representative in the half-open interval [-N/2,N/2). -/
def centered (t : ZMod N) : ℤ := -(-t).valMinAbs

theorem centered_spec [NeZero N] (t : ZMod N) :
    -(N:ℤ) ≤ 2 * centered t ∧ 2 * centered t < N := by
  obtain ⟨h,h'⟩ := (-t).valMinAbs_mem_Ioc
  unfold centered
  omega

theorem centered_cast (t : ZMod N) : (centered t : ZMod N) = t := by
  simp [centered]

def rep (t : ZMod N) : ZMod (2*N) := (centered t : ZMod (2*N))

def proj (N : ℕ) : ZMod (2*N) →+* ZMod N :=
  ZMod.castHom (dvd_mul_left N 2) (ZMod N)

@[simp] theorem rep_zero : rep (0 : ZMod N) = 0 := by simp [rep,centered]

@[simp] theorem proj_rep (t : ZMod N) : proj N (rep t) = t := by
  rw [rep, map_intCast, centered_cast]

theorem rep_injective : Function.Injective (@rep N) :=
  Function.LeftInverse.injective (show Function.LeftInverse (proj N) rep from proj_rep)

@[simp] theorem proj_shift (t : ZMod N) :
    proj N (rep t + (N : ZMod (2*N))) = t := by simp

theorem antipode_dist [NeZero N] (he : 0 < ε) (t : ZMod N) :
    N * ε / 2 ≤ circle ε 0 (rep t + (N : ZMod (2*N))) := by
  have hc := centered_spec t
  let a := (rep t + (N : ZMod (2*N))).valMinAbs
  have h : (2:ℕ) * a.natAbs ≥ N := by
    by_contra! hh
    have heq : ((a - centered t - N : ℤ) : ZMod (2*N)) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast]
      unfold a
      rw [ZMod.coe_valMinAbs, ← rep]
      abel
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heq
    have hz : a - centered t - N = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt]
      omega)
    omega
  have hh : (N:ℝ) ≤ 2 * a.natAbs := by exact_mod_cast h
  rw [circle, sub_zero]
  change _ ≤ ε * (a.natAbs:ℝ)
  linarith [mul_le_mul_of_nonneg_left hh he.le]

end Ordered.TimeWalk
