-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalPowers

/-! Section 21. Enlarge a side by any positive integral factor.
For the even lengths used here, discrete convexity and the two-copy
inequality suffice. No spectral representation of a rectangle is needed. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.ThermalTrace

namespace Stretch

variable {f : ℕ → ℝ} (h : Monotone (fun k => f (k+1) - f k))
include h

theorem increment {m n : ℕ} (hm : m ≤ n) (k : ℕ) :
    f (m+k) - f m ≤ f (n+k) - f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := h (Nat.add_le_add_right hm k)
    simp only at he
    rw [← Nat.add_assoc,← Nat.add_assoc n]
    linarith

theorem support (n k : ℕ) :
    (k:ℝ)*(f (n+1) - f n) ≤ f (n+k) - f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := h (Nat.le_add_right n k)
    simp only at he
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith

variable (h2 : ∀ i, f (i+i+1) ≤ 2*f i)
include h2

theorem tangent (n : ℕ) : ((n:ℝ)+1)*(f (n+1)-f n) ≤ f n := by
  have he := support h n (n+1)
  rw [Nat.cast_succ,← Nat.add_assoc] at he
  linarith [h2 n]

theorem upper (n : ℕ) : f n ≤ ((n:ℝ)+1)*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := tangent h h2 n
    have hd : f (n+1)-f n ≤ f 0 :=
      (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)).mp (ht.trans ih)
    rw [Nat.cast_succ]
    linarith

theorem loss (n : ℕ) : f 0 - f n / ((n:ℝ)+1) ∈ Icc 0 (2*f 0 - f 1) := by
  have hb := support h 0 n
  rw [zero_add,zero_add] at hb
  have ht := h2 0
  have hp : 0 < (n:ℝ)+1 := by positivity
  constructor
  · rw [sub_nonneg,div_le_iff₀ hp]
    exact (upper h h2 n).trans_eq (mul_comm _ _)
  · rw [sub_le_comm,le_div_iff₀ hp]
    linarith

end Stretch

namespace Action

variable {I : Type} [Fintype I] (D : Action I)

def index (m k : ℕ) := m + (m+1)*k

theorem index_double (m k : ℕ) : index m (k+k+1) = index m k + index m k + 1 := by
  unfold index; ring

theorem index_succ (m k : ℕ) : index m (k+1) = index m k + (m+1) := by
  unfold index; ring

def repeated (m k : ℕ) := log (D.trace (index m k))

theorem stretch (m k : ℕ) :
    log (D.trace m) - log (D.trace (index m k)) / ((k:ℝ)+1) ∈ Icc 0 (D.difference m) := by
  have h : Monotone (fun i => D.repeated m (i+1) - D.repeated m i) := by
    intro i j hij
    have ht : index m i ≤ index m j := Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _
    simp only [repeated,index_succ]
    exact Stretch.increment (f := fun t => log (D.trace t)) D.slope_mono ht (m+1)
  have h2 (i : ℕ) : D.repeated m (i+i+1) ≤ 2*D.repeated m i := by
    rw [repeated,index_double]
    exact sub_nonneg.mp (D.transfer (index m i)).1
  have e0 : index m 0 = m := by simp [index]
  have e1 : index m 1 = m+m+1 := by unfold index; ring
  simpa only [repeated,e0,e1,difference] using Stretch.loss h h2 k

end Action
end Ordered.ThermalTrace
end
