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
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section
noncomputable section

namespace Ordered.FiniteParts

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Discrete second difference `Δ₂ a r = a (r + 1) + a (r - 1) - 2 * a r` on `ℤ`. -/
def secondDiffZ (a : ℤ → ℝ) (r : ℤ) : ℝ :=
  a (r + 1) + a (r - 1) - 2 * a r

theorem sum_secondDiffZ_sub (a : ℤ → ℝ) (r : ℤ) (N : ℕ) :
    ∑ q ∈ Finset.range N, secondDiffZ a (r - (q : ℤ)) =
      (a (r + 1) - a r) - (a (r - (N : ℤ) + 1) - a (r - (N : ℤ))) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold secondDiffZ
    push_cast
    have h1 : r - (k : ℤ) - 1 = r - ((k : ℤ) + 1) := by ring
    have h2 : r - ((k : ℤ) + 1) + 1 = r - (k : ℤ) := by ring
    rw [h1, h2]
    ring

/-- Double-telescoping identity expressing a step-`n` second difference as a sum of `n^2`
unit-step second differences. -/
theorem secondDiffZ_step_eq_double_sum (a : ℤ → ℝ) (m : ℤ) (n : ℕ) :
    a (m + (n : ℤ)) + a (m - (n : ℤ)) - 2 * a m =
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n, secondDiffZ a (m + (p : ℤ) - (q : ℤ)) := by
  simp_rw [sum_secondDiffZ_sub a _ n]
  have houter : ∀ K : ℕ,
      ∑ p ∈ Finset.range K,
        ((a (m + (p : ℤ) + 1) - a (m + (p : ℤ))) -
          (a (m + (p : ℤ) - (n : ℤ) + 1) - a (m + (p : ℤ) - (n : ℤ)))) =
        (a (m + (K : ℤ)) - a m) - (a (m + (K : ℤ) - (n : ℤ)) - a (m - (n : ℤ))) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : m + ((k : ℤ) + 1) = m + (k : ℤ) + 1 := by ring
      have h2 : m + (k : ℤ) + 1 - (n : ℤ) = m + (k : ℤ) - (n : ℤ) + 1 := by ring
      rw [h1, h2]
      ring
  rw [houter n]
  have hcancel : m + (n : ℤ) - (n : ℤ) = m := by ring
  rw [hcancel]
  ring

/-- Translation invariance of a finite sum over one period `Finset.range M` on `ℤ`. -/
theorem sum_range_periodic_shift {M : ℕ} {g : ℤ → ℝ}
    (hper : ∀ m : ℤ, g (m + (M : ℤ)) = g m) (d : ℤ) :
    ∑ m ∈ Finset.range M, g ((m : ℤ) + d) = ∑ m ∈ Finset.range M, g (m : ℤ) := by
  have hstep1 : ∀ f : ℤ → ℝ, (∀ m : ℤ, f (m + (M : ℤ)) = f m) →
      ∑ m ∈ Finset.range M, f ((m : ℤ) + 1) = ∑ m ∈ Finset.range M, f (m : ℤ) := by
    intro f hf
    cases M with
    | zero => simp
    | succ K =>
      rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      push_cast
      have h0 : f ((K : ℤ) + 1) = f 0 := by
        simpa using hf 0
      rw [h0]
  induction d using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hrew : (fun m : ℕ => g ((m : ℤ) + ((k : ℤ) + 1))) =
        fun m : ℕ => (fun r : ℤ => g (r + (k : ℤ))) ((m : ℤ) + 1) := by
      ext m; dsimp; congr 1; ring
    rw [Finset.sum_congr rfl fun m _ => congrFun hrew m,
      hstep1 (fun r => g (r + (k : ℤ))) (fun m => by
        have : m + (M : ℤ) + (k : ℤ) = m + (k : ℤ) + (M : ℤ) := by ring
        rw [this, hper]),
      ih]
  | pred k ih =>
    have hrew : (fun m : ℕ => g ((m : ℤ) + (-(k : ℤ)))) =
        fun m : ℕ => (fun r : ℤ => g (r + (-(k : ℤ) - 1))) ((m : ℤ) + 1) := by
      ext m; dsimp; congr 1; ring
    have hstep := hstep1 (fun r => g (r + (-(k : ℤ) - 1))) (fun m => by
      have : m + (M : ℤ) + (-(k : ℤ) - 1) = m + (-(k : ℤ) - 1) + (M : ℤ) := by ring
      rw [this, hper])
    rw [← Finset.sum_congr rfl fun m _ => congrFun hrew m] at hstep
    exact hstep.symm.trans ih

/-- Periodic `L^1` bound reducing step-`n` second differences to `n^2` times step-`1` second differences. -/
theorem sum_periodic_secondDiffZ_step_le {M : ℕ} {a : ℤ → ℝ}
    (hper : ∀ m : ℤ, a (m + (M : ℤ)) = a m) (n : ℕ) :
    ∑ m ∈ Finset.range M, |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)| ≤
      (n : ℝ) ^ 2 * ∑ m ∈ Finset.range M, |secondDiffZ a (m : ℤ)| := by
  have hper_d2 : ∀ m : ℤ, |secondDiffZ a (m + (M : ℤ))| = |secondDiffZ a m| := by
    intro m
    unfold secondDiffZ
    have h1 : m + (M : ℤ) + 1 = (m + 1) + (M : ℤ) := by ring
    have h2 : m + (M : ℤ) - 1 = (m - 1) + (M : ℤ) := by ring
    rw [h1, h2, hper (m + 1), hper (m - 1), hper m]
  calc
    ∑ m ∈ Finset.range M, |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|
      ≤ ∑ m ∈ Finset.range M,
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n,
            |secondDiffZ a ((m : ℤ) + ((p : ℤ) - (q : ℤ)))| := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [secondDiffZ_step_eq_double_sum a (m : ℤ) n]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        have hidx : (m : ℤ) + (p : ℤ) - (q : ℤ) = (m : ℤ) + ((p : ℤ) - (q : ℤ)) := by ring
        rw [hidx]
    _ = ∑ p ∈ Finset.range n, ∑ q ∈ Finset.range n,
          ∑ m ∈ Finset.range M, |secondDiffZ a ((m : ℤ) + ((p : ℤ) - (q : ℤ)))| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ _p ∈ Finset.range n, ∑ _q ∈ Finset.range n,
          ∑ m ∈ Finset.range M, |secondDiffZ a (m : ℤ)| := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        exact sum_range_periodic_shift (g := fun m => |secondDiffZ a m|) hper_d2 ((p : ℤ) - (q : ℤ))
    _ = (n : ℝ) ^ 2 * ∑ m ∈ Finset.range M, |secondDiffZ a (m : ℤ)| := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Period-shift invariance of total variation `eVariationOn k' [a, a + P] = eVariationOn k' [0, P]`
for any `P`-periodic function `k'` and `-P ≤ a ≤ 0`. -/
theorem eVariationOn_Icc_periodic {P a : ℝ} (_hP : 0 < P) {k' : ℝ → ℝ}
    (hper : ∀ t : ℝ, k' (t + P) = k' t) (ha1 : -P ≤ a) (ha2 : a ≤ 0) :
    eVariationOn k' (Icc a (a + P)) = eVariationOn k' (Icc 0 P) := by
  have h0aP : 0 ≤ a + P := by linarith
  have haPP : a + P ≤ P := by linarith
  have hsplit1 :
      eVariationOn k' (Icc a 0) + eVariationOn k' (Icc 0 (a + P)) =
        eVariationOn k' (Icc a (a + P)) := by
    simpa using eVariationOn.Icc_add_Icc k' (s := univ) ha2 h0aP (mem_univ 0)
  have hsplit2 :
      eVariationOn k' (Icc 0 (a + P)) + eVariationOn k' (Icc (a + P) P) =
        eVariationOn k' (Icc 0 P) := by
    simpa using eVariationOn.Icc_add_Icc k' (s := univ) h0aP haPP (mem_univ (a + P))
  let φ : ℝ → ℝ := fun t => t + P
  have hmono : MonotoneOn φ (Icc a 0) := fun x _ y _ hxy => by dsimp [φ]; linarith
  have himg : φ '' Icc a 0 = Icc (a + P) P := by
    ext u
    simp only [φ, mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu1, hu2⟩
      exact ⟨u - P, ⟨by linarith, by linarith⟩, by ring⟩
  have hcomp_eq : eVariationOn k' (Icc a 0) = eVariationOn k' (Icc (a + P) P) := by
    have h1 : eVariationOn k' (Icc a 0) = eVariationOn (k' ∘ φ) (Icc a 0) :=
      eVariationOn.congr fun t _ => (hper t).symm
    rw [h1, eVariationOn.comp_eq_of_monotoneOn k' φ hmono, himg]
  rw [← hsplit1, ← hsplit2, hcomp_eq, add_comm]

/-- Uniform pointwise bound on a `P`-periodic function of bounded variation on `[0, P]`. -/
theorem abs_periodic_le_of_boundedVariationOn {P : ℝ} (hP : 0 < P) {k' : ℝ → ℝ}
    (hper : ∀ t : ℝ, k' (t + P) = k' t) (hbv : BoundedVariationOn k' (Icc 0 P)) (t : ℝ) :
    |k' t| ≤ |k' 0| + (eVariationOn k' (Icc 0 P)).toReal := by
  have hper_int : ∀ n : ℤ, ∀ s : ℝ, k' (s + (n : ℝ) * P) = k' s := by
    intro n
    induction n using Int.induction_on with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      push_cast at ih ⊢
      have : s + ((m : ℝ) + 1) * P = (s + (m : ℝ) * P) + P := by ring
      rw [this, hper, ih]
    | pred m ih =>
      intro s
      push_cast at ih ⊢
      have : s + (-(m : ℝ) - 1) * P = ((s - P) + (-(m : ℝ)) * P) := by ring
      rw [this, ih, ← hper (s - P)]
      ring_nf
  let n : ℤ := ⌊t / P⌋
  let t₀ : ℝ := t - (n : ℝ) * P
  have ht₀_mem : t₀ ∈ Icc 0 P := by
    dsimp [t₀, n]
    have h1 : (⌊t / P⌋ : ℝ) ≤ t / P := Int.floor_le (t / P)
    have h2 : t / P < (⌊t / P⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / P)
    have hmul1 := (le_div_iff₀ hP).mp h1
    have hmul2 := (div_lt_iff₀ hP).mp h2
    exact ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 P := ⟨le_rfl, hP.le⟩
  have hkt : k' t = k' t₀ := by
    have : t = t₀ + (n : ℝ) * P := by dsimp [t₀]; ring
    conv_lhs => rw [this]
    exact hper_int n t₀
  rw [hkt]
  have hedist := eVariationOn.edist_le k' ht₀_mem h0_mem
  have hreal : |k' t₀ - k' 0| ≤ (eVariationOn k' (Icc 0 P)).toReal := by
    rw [edist_dist] at hedist
    have hlt : ENNReal.ofReal (dist (k' t₀) (k' 0)) ≤ eVariationOn k' (Icc 0 P) := hedist
    have htr := ENNReal.toReal_mono hbv hlt
    rwa [ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at htr
  calc
    |k' t₀| = |(k' t₀ - k' 0) + k' 0| := by ring_nf
    _ ≤ |k' t₀ - k' 0| + |k' 0| := abs_add_le _ _
    _ ≤ (eVariationOn k' (Icc 0 P)).toReal + |k' 0| := add_le_add_left hreal _
    _ = |k' 0| + (eVariationOn k' (Icc 0 P)).toReal := add_comm _ _

/-- Mesh-translate variation bound on `ℝ / P ℤ` for `P = M * ε`. -/
theorem sum_mesh_diff_le_variation {M : ℕ} {ε P : ℝ} (hM : 1 ≤ M) (hε : 0 < ε)
    (hP_eq : P = (M : ℝ) * ε) {k' : ℝ → ℝ} (hper : ∀ t : ℝ, k' (t + P) = k' t)
    (hbv : BoundedVariationOn k' (Icc 0 P)) {v : ℝ} (hv : v ∈ Icc 0 ε) :
    ∑ m ∈ Finset.range M, |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)| ≤
      (eVariationOn k' (Icc 0 P)).toReal := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  have hP_pos : 0 < P := by rw [hP_eq]; positivity
  have hε_le_P : ε ≤ P := by
    rw [hP_eq]
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    nlinarith
  let a : ℝ := v - ε
  have ha1 : -P ≤ a := by dsimp [a]; linarith [hv.1]
  have ha2 : a ≤ 0 := by dsimp [a]; linarith [hv.2]
  let part : ℕ → ℝ := fun m => a + (m : ℝ) * ε
  have hpart_mono : Monotone part := fun i j hij => by
    dsimp [part]
    gcongr
  have hpart0 : part 0 = a := by simp [part]
  have hpartM : part M = a + P := by dsimp [part]; rw [hP_eq]
  have hsum_edist :
      (∑ m ∈ Finset.range M,
          ENNReal.ofReal |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)|) ≤
        eVariationOn k' (Icc 0 P) := by
    calc
      (∑ m ∈ Finset.range M,
          ENNReal.ofReal |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)|)
        ≤ ∑ m ∈ Finset.range M, eVariationOn k' (Icc (part m) (part (m + 1))) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hp_m : part m = ((m : ℝ) - 1) * ε + v := by dsimp [part, a]; ring
          have hp_m1 : part (m + 1) = (m : ℝ) * ε + v := by dsimp [part, a]; push_cast; ring
          rw [← hp_m, ← hp_m1, ← Real.dist_eq, ← edist_dist]
          have hle_p : part m ≤ part (m + 1) := hpart_mono (Nat.le_succ m)
          exact eVariationOn.edist_le k' ⟨hle_p, le_rfl⟩ ⟨le_rfl, hle_p⟩
      _ = eVariationOn k' (Icc (part 0) (part M)) := eVariationOn.sum' k' hpart_mono
      _ = eVariationOn k' (Icc a (a + P)) := by rw [hpart0, hpartM]
      _ = eVariationOn k' (Icc 0 P) := eVariationOn_Icc_periodic hP_pos hper ha1 ha2
  have hofReal_sum :
      ENNReal.ofReal (∑ m ∈ Finset.range M,
        |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)|) ≤ eVariationOn k' (Icc 0 P) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact hsum_edist
  have hnn : 0 ≤ ∑ m ∈ Finset.range M,
      |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htr := ENNReal.toReal_mono hbv hofReal_sum
  rwa [ENNReal.toReal_ofReal hnn] at htr

theorem periodic_second_diff_le_sq_mul_variation {M : ℕ} {ε P : ℝ} (hM : 1 ≤ M) (hε : 0 < ε)
    (hP_eq : P = (M : ℝ) * ε) {k k' : ℝ → ℝ}
    (hk_per : ∀ t : ℝ, k (t + P) = k t)
    (hk'_per : ∀ t : ℝ, k' (t + P) = k' t)
    (hk'_meas : Measurable k')
    (hk'_bv : BoundedVariationOn k' (Icc 0 P))
    (hk_ftc : ∀ a b : ℝ, a ≤ b → k b - k a = ∫ u in a..b, k' u)
    (n : ℕ) :
    ε * (∑ m ∈ Finset.range M,
        |k ((((m : ℤ) + (n : ℤ)) : ℝ) * ε) + k ((((m : ℤ) - (n : ℤ)) : ℝ) * ε) -
          2 * k ((m : ℝ) * ε)|) ≤
      ((n : ℝ) * ε) ^ 2 * (eVariationOn k' (Icc 0 P)).toReal := by
  have hP_pos : 0 < P := by rw [hP_eq]; have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  let a : ℤ → ℝ := fun r => k ((r : ℝ) * ε)
  have ha_per : ∀ r : ℤ, a (r + (M : ℤ)) = a r := by
    intro r
    dsimp [a]
    push_cast
    have : ((r : ℝ) + (M : ℝ)) * ε = (r : ℝ) * ε + P := by rw [hP_eq]; ring
    rw [this, hk_per]
  have hstep_n := sum_periodic_secondDiffZ_step_le ha_per n
  -- Global supremum bound on `k'` for interval integrability
  let B_sup : ℝ := |k' 0| + (eVariationOn k' (Icc 0 P)).toReal
  have hk'_le : ∀ t : ℝ, |k' t| ≤ B_sup :=
    abs_periodic_le_of_boundedVariationOn hP_pos hk'_per hk'_bv
  have hint_shift : ∀ c : ℝ, IntervalIntegrable (fun v : ℝ => k' (c + v)) volume 0 ε := by
    intro c
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le]
    refine Integrable.mono'
      (integrableOn_const (μ := volume) (s := Ioc 0 ε) (C := B_sup) (hs := by simp) (hC := by simp))
      ((hk'_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => hk'_le (c + v))
  have hint_abs_diff : ∀ m : ℕ,
      IntervalIntegrable
        (fun v : ℝ => |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)|) volume 0 ε :=
    fun m => ((hint_shift ((m : ℝ) * ε)).sub (hint_shift (((m : ℝ) - 1) * ε))).abs
  have hstep1 :
      ∑ m ∈ Finset.range M, |secondDiffZ a (m : ℤ)| ≤
        ε * (eVariationOn k' (Icc 0 P)).toReal := by
    have hpt_int : ∀ m : ℕ,
        |secondDiffZ a (m : ℤ)| ≤
          ∫ v in (0 : ℝ)..ε, |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)| := by
      intro m
      have hd2_eq :
          secondDiffZ a (m : ℤ) =
            (k (((m : ℝ) + 1) * ε) - k ((m : ℝ) * ε)) -
              (k ((m : ℝ) * ε) - k (((m : ℝ) - 1) * ε)) := by
        unfold secondDiffZ; dsimp [a]; push_cast; ring
      have hi1 : k (((m : ℝ) + 1) * ε) - k ((m : ℝ) * ε) =
          ∫ v in (0 : ℝ)..ε, k' ((m : ℝ) * ε + v) := by
        rw [hk_ftc ((m : ℝ) * ε) (((m : ℝ) + 1) * ε) (by linarith)]
        have hcomp := intervalIntegral.integral_comp_add_left (fun u => k' u) ((m : ℝ) * ε) (a := 0) (b := ε)
        have hr : (m : ℝ) * ε + ε = ((m : ℝ) + 1) * ε := by ring
        have hl : (m : ℝ) * ε + 0 = (m : ℝ) * ε := add_zero _
        rw [hl, hr] at hcomp
        exact hcomp.symm
      have hi2 : k ((m : ℝ) * ε) - k (((m : ℝ) - 1) * ε) =
          ∫ v in (0 : ℝ)..ε, k' (((m : ℝ) - 1) * ε + v) := by
        rw [hk_ftc (((m : ℝ) - 1) * ε) ((m : ℝ) * ε) (by linarith)]
        have hcomp := intervalIntegral.integral_comp_add_left (fun u => k' u) (((m : ℝ) - 1) * ε) (a := 0) (b := ε)
        have hr : ((m : ℝ) - 1) * ε + ε = (m : ℝ) * ε := by ring
        have hl : ((m : ℝ) - 1) * ε + 0 = ((m : ℝ) - 1) * ε := add_zero _
        rw [hl, hr] at hcomp
        exact hcomp.symm
      rw [hd2_eq, hi1, hi2,
        ← intervalIntegral.integral_sub (hint_shift ((m : ℝ) * ε))
          (hint_shift (((m : ℝ) - 1) * ε))]
      exact intervalIntegral.abs_integral_le_integral_abs hε.le
    calc
      ∑ m ∈ Finset.range M, |secondDiffZ a (m : ℤ)|
        ≤ ∑ m ∈ Finset.range M,
            ∫ v in (0 : ℝ)..ε, |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)| :=
          Finset.sum_le_sum fun m _ => hpt_int m
      _ = ∫ v in (0 : ℝ)..ε,
            ∑ m ∈ Finset.range M, |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)| :=
          (intervalIntegral.integral_finsetSum fun m _ => hint_abs_diff m).symm
      _ ≤ ∫ _v in (0 : ℝ)..ε, (eVariationOn k' (Icc 0 P)).toReal := by
          have hint_sum_M : IntervalIntegrable
              (fun v => ∑ m ∈ Finset.range M,
                |k' ((m : ℝ) * ε + v) - k' (((m : ℝ) - 1) * ε + v)|) volume 0 ε := by
            convert IntervalIntegrable.sum (Finset.range M) (fun m _ => hint_abs_diff m) with v
            simp
          refine intervalIntegral.integral_mono_on hε.le
            hint_sum_M intervalIntegrable_const fun v hv => ?_
          exact sum_mesh_diff_le_variation hM hε hP_eq hk'_per hk'_bv hv
      _ = ε * (eVariationOn k' (Icc 0 P)).toReal := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hcast :
      (∑ m ∈ Finset.range M,
          |k ((((m : ℤ) + (n : ℤ)) : ℝ) * ε) + k ((((m : ℤ) - (n : ℤ)) : ℝ) * ε) -
            2 * k ((m : ℝ) * ε)|) =
        ∑ m ∈ Finset.range M,
          |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)| := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [a]; push_cast; rfl
  rw [hcast]
  calc
    ε * ∑ m ∈ Finset.range M, |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|
      ≤ ε * ((n : ℝ) ^ 2 * ∑ m ∈ Finset.range M, |secondDiffZ a (m : ℤ)|) :=
        mul_le_mul_of_nonneg_left hstep_n hε.le
    _ ≤ ε * ((n : ℝ) ^ 2 * (ε * (eVariationOn k' (Icc 0 P)).toReal)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep1 (sq_nonneg (n : ℝ))) hε.le
    _ = ((n : ℝ) * ε) ^ 2 * (eVariationOn k' (Icc 0 P)).toReal := by ring

def cubicRowSum {I : Type*} (ε : ℝ) (B : I → ℤ → ℝ) (i : I) : ℝ :=
  ε * ∑' n : ℤ, B i n

def massR0 {I : Type*} (ε : ℝ) (γ : I → ℝ) (B : I → ℤ → ℝ)
    (k : ℝ → ℝ) (d : ℤ → I → ℝ) (m : ℤ) (i : I) : ℝ :=
  1 - 12 * k ((m : ℝ) * ε) * γ i +
    96 * (k ((m : ℝ) * ε)) ^ 2 * cubicRowSum ε B i + d m i

def massR1 {I : Type*} (ε : ℝ) (γ : I → ℝ) (B : I → ℤ → ℝ)
    (k : ℝ → ℝ) (d : ℤ → I → ℝ) (m : ℤ) (i : I) : ℝ :=
  1 - 12 * k ((m : ℝ) * ε) * γ i +
    96 * k ((m : ℝ) * ε) * ε * (∑' n : ℤ, B i n * k ((((m + n : ℤ)) : ℝ) * ε)) + d m i

/-- Exact pointwise representation of the mass difference `r^1 - r^0`. -/
theorem massR1_sub_massR0_eq {I : Type*} {ε : ℝ} {γ : I → ℝ} {B : I → ℤ → ℝ}
    {k : ℝ → ℝ} {d : ℤ → I → ℝ} {m : ℤ} {i : I}
    (hB_sum : Summable (B i))
    (hBk_sum : Summable fun n : ℤ => B i n * k ((((m + n : ℤ)) : ℝ) * ε)) :
    massR1 ε γ B k d m i - massR0 ε γ B k d m i =
      96 * k ((m : ℝ) * ε) * ε *
        ∑' n : ℤ, B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε)) := by
  have hconst_sum : Summable (fun n : ℤ => B i n * k ((m : ℝ) * ε)) :=
    hB_sum.mul_right (k ((m : ℝ) * ε))
  have hdiff_tsum :
      (∑' n : ℤ, B i n * k ((((m + n : ℤ)) : ℝ) * ε)) -
        (∑' n : ℤ, B i n) * k ((m : ℝ) * ε) =
        ∑' n : ℤ, B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε)) := by
    rw [← tsum_mul_right]
    have hsub := (hBk_sum.hasSum.sub hconst_sum.hasSum).tsum_eq
    refine hsub.symm.trans (tsum_congr fun n => ?_)
    ring
  unfold massR1 massR0 cubicRowSum
  have halg :
      (1 - 12 * k ((m : ℝ) * ε) * γ i +
          96 * k ((m : ℝ) * ε) * ε * (∑' n : ℤ, B i n * k ((((m + n : ℤ)) : ℝ) * ε)) + d m i) -
        (1 - 12 * k ((m : ℝ) * ε) * γ i +
          96 * (k ((m : ℝ) * ε)) ^ 2 * (ε * ∑' n : ℤ, B i n) + d m i) =
      96 * k ((m : ℝ) * ε) * ε *
        ((∑' n : ℤ, B i n * k ((((m + n : ℤ)) : ℝ) * ε)) -
          (∑' n : ℤ, B i n) * k ((m : ℝ) * ε)) := by
    ring
  rw [halg, hdiff_tsum]

theorem pm_comparison_sup {I : Type*} {ε k_plus c₁ K : ℝ}
    {γ : I → ℝ} {B : I → ℤ → ℝ} {k : ℝ → ℝ} {d : ℤ → I → ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (_hc₁ : 0 ≤ c₁)
    (hk_nn : ∀ t : ℝ, 0 ≤ k t) (hk_le : ∀ t : ℝ, k t ≤ k_plus)
    (hk_lip : ∀ t s : ℝ, |k t - k s| ≤ K * |t - s|)
    (hB_nn : ∀ (i : I) (n : ℤ), 0 ≤ B i n)
    (hB_sum : ∀ i : I, Summable (B i))
    (hB_mom1_sum : ∀ i : I, Summable (fun n : ℤ => |(n : ℝ) * ε| * B i n))
    (hB_mom1_le : ∀ i : I, ε * (∑' n : ℤ, |(n : ℝ) * ε| * B i n) ≤ c₁)
    (m : ℤ) (i : I) :
    |massR1 ε γ B k d m i - massR0 ε γ B k d m i| ≤ 96 * k_plus * c₁ * K := by
  have hk_plus_nn : 0 ≤ k_plus := (hk_nn 0).trans (hk_le 0)
  have hBk_sum : Summable (fun n : ℤ => B i n * k ((((m + n : ℤ)) : ℝ) * ε)) := by
    refine Summable.of_norm_bounded ((hB_sum i).mul_right k_plus) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn i n),
      abs_of_nonneg (hk_nn _)]
    exact mul_le_mul_of_nonneg_left (hk_le _) (hB_nn i n)
  rw [massR1_sub_massR0_eq (hB_sum i) hBk_sum]
  have hterm_le : ∀ n : ℤ,
      ‖B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε))‖ ≤
        K * (|(n : ℝ) * ε| * B i n) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn i n)]
    have hlip := hk_lip ((((m + n : ℤ)) : ℝ) * ε) ((m : ℝ) * ε)
    have hsub_eq : (((m + n : ℤ) : ℝ) * ε) - (m : ℝ) * ε = (n : ℝ) * ε := by
      push_cast; ring
    rw [hsub_eq] at hlip
    calc
      B i n * |k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε)|
        ≤ B i n * (K * |(n : ℝ) * ε|) :=
          mul_le_mul_of_nonneg_left hlip (hB_nn i n)
      _ = K * (|(n : ℝ) * ε| * B i n) := by ring
  have hmaj_sum : Summable (fun n : ℤ => K * (|(n : ℝ) * ε| * B i n)) :=
    (hB_mom1_sum i).mul_left K
  have hnorm_sum : Summable (fun n : ℤ =>
      ‖B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
  have htsum_abs :
      |∑' n : ℤ, B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε))| ≤
        K * ∑' n : ℤ, |(n : ℝ) * ε| * B i n := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∑' n : ℤ, B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε))‖
        ≤ ∑' n : ℤ, ‖B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℤ, K * (|(n : ℝ) * ε| * B i n) :=
          hnorm_sum.tsum_le_tsum hterm_le hmaj_sum
      _ = K * ∑' n : ℤ, |(n : ℝ) * ε| * B i n := tsum_mul_left
  have hpref_nn : 0 ≤ 96 * k ((m : ℝ) * ε) * ε := by
    have := hk_nn ((m : ℝ) * ε); positivity
  rw [abs_mul, abs_of_nonneg hpref_nn]
  calc
    96 * k ((m : ℝ) * ε) * ε *
        |∑' n : ℤ, B i n * (k ((((m + n : ℤ)) : ℝ) * ε) - k ((m : ℝ) * ε))|
      ≤ 96 * k_plus * ε * (K * ∑' n : ℤ, |(n : ℝ) * ε| * B i n) := by
        refine mul_le_mul ?_ htsum_abs (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hk_le _) (by positivity)) hε.le
    _ = 96 * k_plus * (ε * ∑' n : ℤ, |(n : ℝ) * ε| * B i n) * K := by ring
    _ ≤ 96 * k_plus * c₁ * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        exact mul_le_mul_of_nonneg_left (hB_mom1_le i) (by positivity)

/-- Even-kernel symmetrization identity folding a `ℤ`-series of first differences into an
`ℕ`-series of second differences. -/
theorem tsum_int_even_sub_eq {B : ℤ → ℝ} {a : ℤ → ℝ} (m : ℤ)
    (hB_even : ∀ n : ℤ, B (-n) = B n)
    (hsum : Summable (fun n : ℤ => B n * (a (m + n) - a m))) :
    Summable (fun n : ℕ => B (n : ℤ) * (a (m + (n : ℤ)) + a (m - (n : ℤ)) - 2 * a m)) ∧
      (∑' n : ℤ, B n * (a (m + n) - a m)) =
        ∑' n : ℕ, B (n : ℤ) * (a (m + (n : ℤ)) + a (m - (n : ℤ)) - 2 * a m) := by
  let f : ℤ → ℝ := fun n => B n * (a (m + n) - a m)
  have hf0 : f 0 = 0 := by simp [f]
  have hfold_eq : (fun n : ℕ => f (n : ℤ) + f (-(n : ℤ))) =
      fun n : ℕ => B (n : ℤ) * (a (m + (n : ℤ)) + a (m - (n : ℤ)) - 2 * a m) := by
    ext n
    dsimp [f]
    rw [hB_even (n : ℤ)]
    have hsub : m + -(n : ℤ) = m - (n : ℤ) := by ring
    rw [hsub]
    ring
  have hsum_nat : Summable (fun n : ℕ => f (n : ℤ) + f (-(n : ℤ))) := hsum.nat_add_neg
  have htsum_nat := tsum_nat_add_neg (f := f) hsum
  rw [hf0, add_zero, hfold_eq] at htsum_nat
  rw [hfold_eq] at hsum_nat
  exact ⟨hsum_nat, htsum_nat.symm⟩

/-- Even-kernel second-moment folding from `ℤ` to `ℕ`:
`2 * ∑'_{n : ℕ} (n ε)^2 B(n) = ∑'_{n : ℤ} (n ε)^2 B(n)`. -/
theorem tsum_nat_sq_mul_even_eq {B : ℤ → ℝ} (ε : ℝ)
    (hB_even : ∀ n : ℤ, B (-n) = B n)
    (hsum : Summable (fun n : ℤ => ((n : ℝ) * ε) ^ 2 * B n)) :
    Summable (fun n : ℕ => ((n : ℝ) * ε) ^ 2 * B (n : ℤ)) ∧
      2 * (∑' n : ℕ, ((n : ℝ) * ε) ^ 2 * B (n : ℤ)) =
        ∑' n : ℤ, ((n : ℝ) * ε) ^ 2 * B n := by
  let g : ℤ → ℝ := fun n => ((n : ℝ) * ε) ^ 2 * B n
  have hg0 : g 0 = 0 := by simp [g]
  have hfold : (fun n : ℕ => g (n : ℤ) + g (-(n : ℤ))) =
      fun n : ℕ => 2 * (((n : ℝ) * ε) ^ 2 * B (n : ℤ)) := by
    ext n
    dsimp [g]
    rw [hB_even (n : ℤ)]
    push_cast
    ring
  have hnat2 : Summable (fun n : ℕ => 2 * (((n : ℝ) * ε) ^ 2 * B (n : ℤ))) := by
    rw [← hfold]; exact hsum.nat_add_neg
  have hnat : Summable (fun n : ℕ => ((n : ℝ) * ε) ^ 2 * B (n : ℤ)) := by
    have h1 := hnat2.mul_left ((1 : ℝ) / 2)
    refine h1.congr fun n => ?_
    ring
  have htsum := tsum_nat_add_neg (f := g) hsum
  rw [hg0, add_zero, hfold, tsum_mul_left] at htsum
  exact ⟨hnat, htsum⟩

theorem pm_comparison_l1 {I : Type*} [Fintype I] {M : ℕ} {ε P k_plus c₂ : ℝ}
    {w γ : I → ℝ} {B : I → ℤ → ℝ} {k k' : ℝ → ℝ} {d : ℤ → I → ℝ}
    (hM : 1 ≤ M) (hε : 0 < ε) (hP_eq : P = (M : ℝ) * ε)
    (hw_nn : ∀ i : I, 0 ≤ w i)
    (hk_nn : ∀ t : ℝ, 0 ≤ k t) (hk_le : ∀ t : ℝ, k t ≤ k_plus)
    (hk_per : ∀ t : ℝ, k (t + P) = k t)
    (hk'_per : ∀ t : ℝ, k' (t + P) = k' t)
    (hk'_meas : Measurable k')
    (hk'_bv : BoundedVariationOn k' (Icc 0 P))
    (hk_ftc : ∀ a b : ℝ, a ≤ b → k b - k a = ∫ u in a..b, k' u)
    (hB_nn : ∀ (i : I) (n : ℤ), 0 ≤ B i n)
    (hB_even : ∀ (i : I) (n : ℤ), B i (-n) = B i n)
    (hB_sum : ∀ i : I, Summable (B i))
    (hB_mom2_sum : ∀ i : I, Summable (fun n : ℤ => ((n : ℝ) * ε) ^ 2 * B i n))
    (hB_mom2_le : ∀ i : I, ε * (∑' n : ℤ, ((n : ℝ) * ε) ^ 2 * B i n) ≤ c₂) :
    (∑ m ∈ Finset.range M, ∑ i : I,
        ε * w i * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|) ≤
      48 * k_plus * c₂ * (∑ i : I, w i) * (eVariationOn k' (Icc 0 P)).toReal := by
  have hk_plus_nn : 0 ≤ k_plus := (hk_nn 0).trans (hk_le 0)
  have hvar_nn : 0 ≤ (eVariationOn k' (Icc 0 P)).toReal := ENNReal.toReal_nonneg
  let a : ℤ → ℝ := fun r => k ((r : ℝ) * ε)
  -- Row-by-row time `L^1` bound for fixed `i : I`
  have hrow : ∀ i : I,
      (∑ m ∈ Finset.range M,
          ε * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|) ≤
        48 * k_plus * c₂ * (eVariationOn k' (Icc 0 P)).toReal := by
    intro i
    have hnat_mom := tsum_nat_sq_mul_even_eq ε (hB_even i) (hB_mom2_sum i)
    -- Summability of `B i (n : ℤ)` over `n : ℕ`
    have hB_nat_sum : Summable (fun n : ℕ => B i (n : ℤ)) :=
      (hB_sum i).comp_injective Nat.cast_injective
    -- Bound on `|a (m + n) + a (m - n) - 2 a m| ≤ 4 * k_plus`
    have hd2_bound : ∀ (m : ℤ) (n : ℕ),
        |a (m + (n : ℤ)) + a (m - (n : ℤ)) - 2 * a m| ≤ 4 * k_plus := by
      intro m n
      have h1 : |a (m + (n : ℤ))| ≤ k_plus := by
        rw [abs_of_nonneg (hk_nn _)]; exact hk_le _
      have h2 : |a (m - (n : ℤ))| ≤ k_plus := by
        rw [abs_of_nonneg (hk_nn _)]; exact hk_le _
      have h3 : |2 * a m| ≤ 2 * k_plus := by
        rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (hk_nn _)]
        linarith [hk_le ((m : ℝ) * ε)]
      calc
        |a (m + (n : ℤ)) + a (m - (n : ℤ)) - 2 * a m|
          ≤ |a (m + (n : ℤ)) + a (m - (n : ℤ))| + |2 * a m| := abs_sub _ _
        _ ≤ |a (m + (n : ℤ))| + |a (m - (n : ℤ))| + |2 * a m| :=
            add_le_add_left (abs_add_le _ _) _
        _ ≤ k_plus + k_plus + 2 * k_plus := by linarith
        _ = 4 * k_plus := by ring
    have hterm_nat_sum : ∀ m : ℕ,
        Summable (fun n : ℕ =>
          B i (n : ℤ) * |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by
      intro m
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hB_nn i (n : ℤ)) (abs_nonneg _))
        (fun n => mul_le_mul_of_nonneg_left (hd2_bound (m : ℤ) n) (hB_nn i (n : ℤ)))
        (hB_nat_sum.mul_right (4 * k_plus))
    have hpt : ∀ m : ℕ,
        ε * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i| ≤
          96 * k_plus * ε *
            ∑' n : ℕ,
              ε * (B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by
      intro m
      have hBk_sum : Summable (fun n : ℤ => B i n * k (((((m : ℤ) + n : ℤ)) : ℝ) * ε)) := by
        refine Summable.of_norm_bounded ((hB_sum i).mul_right k_plus) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn i n), abs_of_nonneg (hk_nn _)]
        exact mul_le_mul_of_nonneg_left (hk_le _) (hB_nn i n)
      have hdiff_int_sum : Summable (fun n : ℤ => B i n * (a ((m : ℤ) + n) - a (m : ℤ))) := by
        have hconst : Summable (fun n : ℤ => B i n * a (m : ℤ)) := (hB_sum i).mul_right _
        exact (hBk_sum.sub hconst).congr fun n => by dsimp [a]; ring
      have heven := tsum_int_even_sub_eq (m : ℤ) (hB_even i) hdiff_int_sum
      rw [massR1_sub_massR0_eq (hB_sum i) hBk_sum]
      have hcast_a :
          (∑' n : ℤ, B i n * (k (((((m : ℤ) + n : ℤ)) : ℝ) * ε) - k (((m : ℤ) : ℝ) * ε))) =
            ∑' n : ℤ, B i n * (a ((m : ℤ) + n) - a (m : ℤ)) := by
        refine tsum_congr fun n => ?_
        dsimp [a]
      rw [hcast_a, heven.2]
      have hpref_nn : 0 ≤ 96 * k (((m : ℤ) : ℝ) * ε) * ε := by
        have := hk_nn (((m : ℤ) : ℝ) * ε); positivity
      rw [abs_mul, abs_of_nonneg hpref_nn]
      have hnorm_sum : Summable (fun n : ℕ =>
          ‖B i (n : ℤ) * (a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ))‖) := by
        refine (hterm_nat_sum m).congr fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn i (n : ℤ))]
      have habs_tsum :
          |∑' n : ℕ, B i (n : ℤ) *
              (a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ))| ≤
            ∑' n : ℕ, B i (n : ℤ) *
              |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)| := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq ?_
        refine tsum_congr fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn i (n : ℤ))]
      calc
        ε * (96 * k ((m : ℝ) * ε) * ε *
            |∑' n : ℕ, B i (n : ℤ) *
              (a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ))|)
          ≤ ε * (96 * k_plus * ε *
              ∑' n : ℕ, B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            refine mul_le_mul ?_ habs_tsum (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hk_le _) (by positivity)) hε.le
        _ = 96 * k_plus * ε *
              (ε * ∑' n : ℕ, B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by ring
        _ = 96 * k_plus * ε *
              ∑' n : ℕ, ε * (B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by
            rw [tsum_mul_left]
    have hsum_m : ∀ m ∈ Finset.range M,
        Summable (fun n : ℕ =>
          ε * (B i (n : ℤ) *
            |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|)) :=
      fun m _ => (hterm_nat_sum m).mul_left ε
    have hfin_sum : Summable (fun n : ℕ =>
        ∑ m ∈ Finset.range M,
          ε * (B i (n : ℤ) *
            |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|)) :=
      (hasSum_sum fun m hm => (hsum_m m hm).hasSum).summable
    have hmaj_bv : Summable (fun n : ℕ =>
        (((n : ℝ) * ε) ^ 2 * B i (n : ℤ)) * (eVariationOn k' (Icc 0 P)).toReal) :=
      hnat_mom.1.mul_right _
    calc
      (∑ m ∈ Finset.range M,
          ε * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|)
        ≤ ∑ m ∈ Finset.range M,
            96 * k_plus * ε *
              ∑' n : ℕ, ε * (B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) :=
          Finset.sum_le_sum fun m _ => hpt m
      _ = 96 * k_plus * ε *
            ∑ m ∈ Finset.range M,
              ∑' n : ℕ, ε * (B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by
          rw [← Finset.mul_sum]
      _ = 96 * k_plus * ε *
            ∑' n : ℕ, ∑ m ∈ Finset.range M,
              ε * (B i (n : ℤ) *
                |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|) := by
          rw [← Summable.tsum_finsetSum hsum_m]
      _ ≤ 96 * k_plus * ε *
            ∑' n : ℕ, (((n : ℝ) * ε) ^ 2 * B i (n : ℤ)) *
              (eVariationOn k' (Icc 0 P)).toReal := by
          refine mul_le_mul_of_nonneg_left (hfin_sum.tsum_le_tsum (fun n => ?_) hmaj_bv)
            (by positivity)
          have hfactor :
              (∑ m ∈ Finset.range M,
                  ε * (B i (n : ℤ) *
                    |a ((m : ℤ) + (n : ℤ)) + a ((m : ℤ) - (n : ℤ)) - 2 * a (m : ℤ)|)) =
                B i (n : ℤ) * (ε * ∑ m ∈ Finset.range M,
                  |k ((((m : ℤ) + (n : ℤ)) : ℝ) * ε) + k ((((m : ℤ) - (n : ℤ)) : ℝ) * ε) -
                    2 * k ((m : ℝ) * ε)|) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp [a]; push_cast; ring
          rw [hfactor]
          have hbv_n := periodic_second_diff_le_sq_mul_variation hM hε hP_eq
            hk_per hk'_per hk'_meas hk'_bv hk_ftc n
          calc
            B i (n : ℤ) * (ε * ∑ m ∈ Finset.range M,
                |k ((((m : ℤ) + (n : ℤ)) : ℝ) * ε) + k ((((m : ℤ) - (n : ℤ)) : ℝ) * ε) -
                  2 * k ((m : ℝ) * ε)|)
              ≤ B i (n : ℤ) * (((n : ℝ) * ε) ^ 2 * (eVariationOn k' (Icc 0 P)).toReal) :=
                mul_le_mul_of_nonneg_left hbv_n (hB_nn i (n : ℤ))
            _ = (((n : ℝ) * ε) ^ 2 * B i (n : ℤ)) * (eVariationOn k' (Icc 0 P)).toReal := by
                ring
      _ = 48 * k_plus * (ε * (2 * ∑' n : ℕ, ((n : ℝ) * ε) ^ 2 * B i (n : ℤ))) *
            (eVariationOn k' (Icc 0 P)).toReal := by
          rw [tsum_mul_right]; ring
      _ = 48 * k_plus * (ε * ∑' n : ℤ, ((n : ℝ) * ε) ^ 2 * B i n) *
            (eVariationOn k' (Icc 0 P)).toReal := by
          rw [hnat_mom.2]
      _ ≤ 48 * k_plus * c₂ * (eVariationOn k' (Icc 0 P)).toReal := by
          refine mul_le_mul_of_nonneg_right ?_ hvar_nn
          exact mul_le_mul_of_nonneg_left (hB_mom2_le i) (by positivity)
  -- Sum over spatial sites `i : I` with weights `w i`
  calc
    (∑ m ∈ Finset.range M, ∑ i : I,
        ε * w i * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|)
      = ∑ i : I, w i * (∑ m ∈ Finset.range M,
          ε * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ i : I, w i * (48 * k_plus * c₂ * (eVariationOn k' (Icc 0 P)).toReal) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw_nn i)
    _ = 48 * k_plus * c₂ * (∑ i : I, w i) * (eVariationOn k' (Icc 0 P)).toReal := by
        rw [← Finset.sum_mul]; ring

theorem reflected_annulus_mass_bounds {I : Type*} [Fintype I] {M : ℕ}
    {ε P R k_plus c₁ c₂ K C_k : ℝ}
    {w γ : I → ℝ} {B : I → ℤ → ℝ} {k k' : ℝ → ℝ} {d : ℤ → I → ℝ}
    (hM : 1 ≤ M) (hε : 0 < ε) (hR : 0 < R) (hP_eq : P = (M : ℝ) * ε)
    (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hw_nn : ∀ i : I, 0 ≤ w i)
    (hw_area : ∑ i : I, w i = 4 * Real.pi * R ^ 2)
    (hk_nn : ∀ t : ℝ, 0 ≤ k t) (hk_le : ∀ t : ℝ, k t ≤ k_plus)
    (hk_lip : ∀ t s : ℝ, |k t - k s| ≤ K * |t - s|)
    (hk_per : ∀ t : ℝ, k (t + P) = k t)
    (hk'_per : ∀ t : ℝ, k' (t + P) = k' t)
    (hk'_meas : Measurable k')
    (hk'_bv : BoundedVariationOn k' (Icc 0 P))
    (hk_ftc : ∀ a b : ℝ, a ≤ b → k b - k a = ∫ u in a..b, k' u)
    (hk_scale : K + (eVariationOn k' (Icc 0 P)).toReal ≤ C_k / R)
    (hB_nn : ∀ (i : I) (n : ℤ), 0 ≤ B i n)
    (hB_even : ∀ (i : I) (n : ℤ), B i (-n) = B i n)
    (hB_sum : ∀ i : I, Summable (B i))
    (hB_mom1_sum : ∀ i : I, Summable (fun n : ℤ => |(n : ℝ) * ε| * B i n))
    (hB_mom1_le : ∀ i : I, ε * (∑' n : ℤ, |(n : ℝ) * ε| * B i n) ≤ c₁)
    (hB_mom2_sum : ∀ i : I, Summable (fun n : ℤ => ((n : ℝ) * ε) ^ 2 * B i n))
    (hB_mom2_le : ∀ i : I, ε * (∑' n : ℤ, ((n : ℝ) * ε) ^ 2 * B i n) ≤ c₂) :
    (∀ (m : ℤ) (i : I),
      |massR1 ε γ B k d m i - massR0 ε γ B k d m i| ≤ (96 * k_plus * c₁ * C_k) / R) ∧
    (∑ m ∈ Finset.range M, ∑ i : I,
        ε * w i * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|) ≤
      (192 * Real.pi * k_plus * c₂ * C_k) * R := by
  have hk_plus_nn : 0 ≤ k_plus := (hk_nn 0).trans (hk_le 0)
  have hvar_nn : 0 ≤ (eVariationOn k' (Icc 0 P)).toReal := ENNReal.toReal_nonneg
  have hK_le : K ≤ C_k / R := by linarith
  have hvar_le : (eVariationOn k' (Icc 0 P)).toReal ≤ C_k / R := by linarith
  constructor
  · intro m i
    calc
      |massR1 ε γ B k d m i - massR0 ε γ B k d m i|
        ≤ 96 * k_plus * c₁ * K :=
          pm_comparison_sup hε hK hc₁ hk_nn hk_le hk_lip hB_nn hB_sum
            hB_mom1_sum hB_mom1_le m i
      _ ≤ 96 * k_plus * c₁ * (C_k / R) :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = (96 * k_plus * c₁ * C_k) / R := by ring
  · calc
      (∑ m ∈ Finset.range M, ∑ i : I,
          ε * w i * |massR1 ε γ B k d (m : ℤ) i - massR0 ε γ B k d (m : ℤ) i|)
        ≤ 48 * k_plus * c₂ * (∑ i : I, w i) * (eVariationOn k' (Icc 0 P)).toReal :=
          pm_comparison_l1 hM hε hP_eq hw_nn hk_nn hk_le hk_per hk'_per
            hk'_meas hk'_bv hk_ftc hB_nn hB_even hB_sum hB_mom2_sum hB_mom2_le
      _ = 48 * k_plus * c₂ * (4 * Real.pi * R ^ 2) * (eVariationOn k' (Icc 0 P)).toReal := by
          rw [hw_area]
      _ ≤ 48 * k_plus * c₂ * (4 * Real.pi * R ^ 2) * (C_k / R) :=
          mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ = (192 * Real.pi * k_plus * c₂ * C_k) * R := by
          field_simp [hR.ne']
          ring

end Ordered.FiniteParts
