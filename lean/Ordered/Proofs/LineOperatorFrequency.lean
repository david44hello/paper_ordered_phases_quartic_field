-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorProduct
public import Ordered.Proofs.LineOperatorGaussian

/-! Section 22. Explicit oscillator correlations for an enumeration of
the real harmonic coordinates at fixed ring count. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Oscillator
open Real

/-- Enumerate harmonics with their finite multiplicities. The affine
lower bound allows arbitrarily many low modes at fixed ring count. -/
structure Frequencies where
  ω : ℕ → ℝ
  gap : ∀ k, 1 ≤ ω k
  growth : ∃ b C : ℝ, 0 < b ∧ ∀ k : ℕ, b * k - C ≤ ω k

namespace Frequencies
variable (F : Frequencies) {d : ℝ}

def shifts (d : ℝ) (k : ℕ) :=
  if k % 2 = 0 then exp (-d * F.ω (k/2)) else -exp (-d * F.ω (k/2))

theorem abs_shifts (d : ℝ) (k : ℕ) : |F.shifts d k| = exp (-d * F.ω (k/2)) := by
  unfold shifts
  split <;> simp [abs_of_pos (exp_pos _)]

theorem summable (hd : 0 < d) : Summable (fun k => F.shifts d k ^ 2) := by
  obtain ⟨b,C,hb,hω⟩ := F.growth
  have hg := (summable_geometric_of_lt_one (exp_pos (-d*b)).le
    (Real.exp_lt_one_iff.mpr (by nlinarith : -d*b < 0))).mul_left (exp (d*(b + 2*C)))
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ hg
  intro k
  change F.shifts d k ^ 2 ≤ exp (d*(b+2*C)) * exp (-d*b) ^ k
  rw [← sq_abs, F.abs_shifts, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
    Real.exp_le_exp]
  have hdiv : (k:ℝ) ≤ 2 * ((k/2 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  have hlow : b*k - (b + 2*C) ≤ 2 * F.ω (k/2) := by
    linarith [mul_le_mul_of_nonneg_left hdiv hb.le,hω (k/2)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlow hd.le]

def spectrum (hd : 0 < d) : Spectrum where
  a := F.shifts d
  c := exp (-d)
  lt := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  cap k := by
    rw [F.abs_shifts,Real.exp_le_exp]
    nlinarith [F.gap (k/2)]
  summable := F.summable hd

/-- A common indexing at fixed ring count is a block of real coordinates
per harmonic, with frequency at least the harmonic number divided by R. -/
def of_blocks (R : ℝ) (N : ℕ) (hR : 0 < R) (hN : 0 < N)
    (ω : ℕ → ℝ) (h₁ : ∀ k, 1 ≤ ω k)
    (h₂ : ∀ k : ℕ, ((k/N : ℕ):ℝ)/R ≤ ω k) : Frequencies where
  ω := ω
  gap := h₁
  growth := by
    refine ⟨1/((N:ℝ)*R),1/R,by positivity,fun k => le_trans ?_ (h₂ k)⟩
    have hk : (k:ℝ) ≤ (N:ℝ) * ((k/N : ℕ):ℝ) + N := by
      exact_mod_cast (show k ≤ N*(k/N) + N by
        have := Nat.mod_add_div k N
        have := Nat.mod_lt k hN
        omega)
    field_simp
    linarith

end Frequencies
end Oscillator
end Ordered.LineOperator
end
