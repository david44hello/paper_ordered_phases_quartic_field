-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Mass
public import QuarticField.Threshold
public import QuarticField.Model
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
namespace PeriodicMass

def family (p : Parameters) (s n : ℕ) : Mass.Family (Torus n s) where
  J := interaction n adj
  field := fun _ => mesh n ^ 3 * 0 + 0
  r := fun _ => diagonal {p with mass := 0} n
  l := fun _ => p.coupling * mesh n ^ 3
  pos := fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)
  cell := mesh n ^ 3

def torus (p : Parameters) (s n : ℕ) (m : ℝ) :=
  periodic {p with mass := m, field := 0} n s

theorem prob_eq (p : Parameters) (s n : ℕ) (m : ℝ) :
    Mass.prob (family p s n) m = torus p s n m := by
  have hq : Mass.quad (family p s n) m =
      (fun _ : Torus n s => diagonal {p with mass := m, field := 0} n) := by
    ext
    simp only [Mass.quad, family, diagonal, Parameters.bare]
    ring
  unfold Mass.prob
  rw [hq]
  rfl

theorem volume_eq (s n : ℕ) :
    mesh n ^ 3 * (Fintype.card (Torus n s) : ℝ) = (side s : ℝ) ^ 3 := by
  have hc : Fintype.card (Torus n s) = (period n s)^3 := by
    simp [Torus, ZMod.card]
  rw [hc, period, mesh]
  push_cast
  rw [← mul_pow, inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

def moment (p : Parameters) (s n : ℕ) (m : ℝ) (x : Torus n s) :=
  ∫ φ, (φ x) ^ 2 ∂(torus p s n m).toMeasure

theorem expected (p : Parameters) (s n : ℕ) (m : ℝ) :
    Mass.expected (family p s n) m = mesh n ^ 3 / 2 * ∑ x, moment p s n m x := by
  unfold Mass.expected Mass.energy
  rw [prob_eq, integral_const_mul, integral_finsetSum]
  · rfl
  · intro i _
    simp_rw [sq]
    exact integrable_pair _ _ _ _ (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) i i

/-- Only the diagonal part of the estimate of Lemma 3.1 is used in the
change of mass at fixed side. -/
def diagonalBound (p : Parameters) (s : ℕ) (a : ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ n in atTop, ∀ b : ℝ, |b-a| ≤ 1 →
    ∀ x, |moment p s n b x - green n 0| ≤ M

theorem energy_bound {p : Parameters} {s : ℕ} {a : ℝ} {t : ℕ → ℝ}
    (hd : diagonalBound p s a) (ht : Tendsto t atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      |Mass.expected (family p s n) a - Mass.expected (family p s n) (a+2*t n)| ≤ B := by
  obtain ⟨M, hm⟩ := hd
  have he : Tendsto (fun n => |a + 2*t n - a|) atTop (𝓝 0) := by
    simpa using (((ht.const_mul 2).const_add a).sub_const a).abs
  refine ⟨(side s:ℝ)^3 * M, ?_⟩
  filter_upwards [hm, he.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  rw [expected, expected, ← mul_sub, abs_mul, abs_of_pos
    (show 0 < mesh n ^ 3 / 2 from half_pos (pow_pos (mesh_pos n) _)), ← Finset.sum_sub_distrib]
  have bound (x : Torus n s) : |moment p s n a x - moment p s n (a+2*t n) x| ≤ 2*M := by
    have h1 := hn a (by simp) x
    have h2 := hn _ hn'.le x
    linarith [abs_sub_le (moment p s n a x) (green n 0) (moment p s n (a+2*t n) x),
      abs_sub_comm (green n 0) (moment p s n (a+2*t n) x)]
  refine le_trans (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun x _ => bound x))) (half_pos (pow_pos (mesh_pos n) _)).le) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← volume_eq s n]
  exact le_of_eq (by ring)

/-- At fixed side, transfer any observable with uniformly bounded second
moment under the fixed-mass law. No bound on the point evaluations separately
from their diverging counterterm is required. -/
theorem move {p : Parameters} {s : ℕ} {a : ℝ} {d : ℕ → ℝ}
    (hd : diagonalBound p s a) (ht : Tendsto d atTop (𝓝 a))
    (F : ∀ n, (Torus n s → ℝ) → ℝ)
    {C : ℝ} (hF : ∀ᶠ n in atTop, MemLp (F n) 2 (torus p s n a).toMeasure ∧
      (∫ φ, (F n φ)^2 ∂(torus p s n a).toMeasure) ≤ C) :
    Tendsto (fun n => (∫ φ, F n φ ∂(torus p s n (d n)).toMeasure) -
      ∫ φ, F n φ ∂(torus p s n a).toMeasure) atTop (𝓝 0) := by
  have h : Tendsto (fun n => d n - a) atTop (𝓝 0) := by simpa using ht.sub_const a
  obtain ⟨B, hb⟩ := energy_bound hd h
  simp_rw [← prob_eq] at hF
  simpa only [prob_eq, add_sub_cancel] using Mass.move (family p s) h hb F hF

end PeriodicMass

end QuarticField
end
