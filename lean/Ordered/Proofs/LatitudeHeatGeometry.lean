-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRing
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Meridian cells on the latitude graph
Exact area factorization
and a bounded primitive for estimating unweighted meridian sums.
-/

@[expose] public section
noncomputable section

open Real

namespace Ordered.Charts

namespace Latitude

variable {R : ℝ} {n : ℕ}

/-- Half angular step, midpoint angle, and the chord of a cell. -/
def halfAngle (n : ℕ) := (π / n) / 2
def midAngle (i : Fin n) := (angle n i.val + angle n (i.val+1)) / 2
def chord (R : ℝ) (n : ℕ) := 2 * R * sin (halfAngle n)
def rim (R : ℝ) (n j : ℕ) := R * sin (angle n j)
def flux (R : ℝ) (n j : ℕ) := rim R n j * cos (angle n j)

lemma half_bounds (hn : 2 ≤ n) : 0 < halfAngle n ∧ halfAngle n ≤ π/4 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  unfold halfAngle
  exact ⟨by positivity, by linarith [div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn']⟩

lemma midpoint (i : Fin n) :
    angle n i.val = midAngle i - halfAngle n ∧
    angle n (i.val+1) = midAngle i + halfAngle n := by
  simp only [midAngle, halfAngle, angle, Nat.cast_add, Nat.cast_one]
  constructor <;> ring

theorem weight_eq (R : ℝ) (i : Fin n) : weight R i = chord R n * radius R i := by
  change R^2 * (cos (angle n i.val) - cos (angle n (i.val+1))) =
    2 * R * sin (halfAngle n) * (R * sin (midAngle i))
  rw [(midpoint i).1, (midpoint i).2, cos_add, cos_sub]
  ring

theorem chord_pos (hR : 0 < R) (hn : 2 ≤ n) : 0 < chord R n := by
  obtain ⟨h1,h2⟩ := half_bounds hn
  exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos]))

theorem width_pos (hR : 0 < R) (hn : 2 ≤ n) : 0 < width R n := by
  have h : 0 < n := by omega
  unfold width
  positivity

theorem width_le (hR : 0 < R) (hn : 2 ≤ n) : width R n ≤ 2 * chord R n := by
  obtain ⟨h1,h2⟩ := half_bounds hn
  have hs := mul_le_sin h1.le (show halfAngle n ≤ π/2 by linarith [pi_pos])
  have hp : halfAngle n ≤ 2 * sin (halfAngle n) := by
    have h : (1:ℝ)/2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    linarith [mul_le_mul_of_nonneg_right h h1.le]
  rw [show width R n = 2 * R * halfAngle n by unfold width halfAngle; ring, chord]
  linarith [mul_le_mul_of_nonneg_left hp hR.le]

lemma mid_bounds (i : Fin n) :
    halfAngle n ≤ midAngle i ∧ midAngle i ≤ π - halfAngle n := by
  obtain ⟨h1,-,h3⟩ := angles i
  rw [(midpoint i).1] at h1
  rw [(midpoint i).2] at h3
  constructor <;> linarith

theorem chord_le (hR : 0 < R) (hn : 2 ≤ n) (i : Fin n) : chord R n ≤ 2 * radius R i := by
  obtain ⟨hh,hh'⟩ := half_bounds hn
  obtain ⟨hl,hu⟩ := mid_bounds i
  have hs : sin (halfAngle n) ≤ sin (midAngle i) := by
    rcases le_total (midAngle i) (π/2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hl
    · rw [← sin_pi_sub (midAngle i)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  change 2 * R * sin (halfAngle n) ≤ 2 * (R * sin (midAngle i))
  linarith [mul_le_mul_of_nonneg_left hs hR.le]

theorem radius_pos (hR : 0 < R) (hn : 2 ≤ n) (i : Fin n) : 0 < radius R i := by
  linarith [chord_pos hR hn, chord_le hR hn i]

theorem rim_nonneg (hR : 0 < R) (i : Fin n) :
    0 ≤ rim R n i.val ∧ 0 ≤ rim R n (i.val+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := angles i
  exact ⟨mul_nonneg hR.le (sin_nonneg_of_nonneg_of_le_pi h₁ (h₂.le.trans h₃)),
    mul_nonneg hR.le (sin_nonneg_of_nonneg_of_le_pi (h₁.trans h₂.le) h₃)⟩

lemma rim_close (hR : 0 < R) (hn : 2 ≤ n) (i : Fin n) :
    |rim R n i.val - radius R i| ≤ chord R n ∧
      |rim R n (i.val+1) - radius R i| ≤ chord R n := by
  have hh := (half_bounds hn).1
  have aux {x : ℝ} (hx : |x - midAngle i| = halfAngle n) :
      |R * sin x - R * sin (midAngle i)| ≤ chord R n := by
    rw [← mul_sub, abs_mul, abs_of_pos hR]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le ..) hR.le)
    rw [hx, show R * halfAngle n = width R n / 2 by unfold width halfAngle; ring]
    linarith [width_le hR hn]
  exact ⟨aux (by rw [(midpoint i).1, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hh]),
    aux (by rw [(midpoint i).2, add_sub_cancel_left, abs_of_pos hh])⟩

lemma rim_zero (R : ℝ) (n : ℕ) : rim R n 0 = 0 := by simp [rim, angle]

lemma rim_pole (R : ℝ) (hn : 2 ≤ n) : rim R n n = 0 := by
  have h : 0 < n := by omega
  have ha : angle n n = π := by unfold angle; field_simp
  simp [rim, ha]

theorem next_val (i : Fin n) (hi : i.val + 1 < n) : (finRotate n i).val = i.val + 1 := by
  have : NeZero n := i.neZero
  rw [finRotate_apply]
  exact Fin.val_add_one_of_lt' (i := i) hi

theorem last_val (i : Fin n) (hi : i.val + 1 = n) : (finRotate n i).val = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    have he : i = Fin.last k := by ext; simp; omega
    rw [he, finRotate_last]
    rfl

theorem rim_rotate (R : ℝ) (hn : 2 ≤ n) (i : Fin n) :
    rim R n (finRotate n i).val = rim R n (i.val+1) := by
  rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hi | hi
  · rw [next_val i hi]
  · rw [last_val i hi, hi, rim_zero, rim_pole R hn]

theorem flux_rotate (R : ℝ) (hn : 2 ≤ n) (i : Fin n) :
    flux R n (finRotate n i).val = flux R n (i.val+1) := by
  rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hi | hi
  · rw [next_val i hi]
  · rw [last_val i hi, hi, flux, flux, rim_zero, rim_pole R hn, zero_mul, zero_mul]

theorem flux_delta (R : ℝ) (i : Fin n) :
    flux R n (i.val+1) - flux R n i.val =
    chord R n * cos (halfAngle n) * (1 - 2 * sin (midAngle i)^2) := by
  unfold flux rim chord
  rw [(midpoint i).1, (midpoint i).2, sin_add, sin_sub, cos_add, cos_sub]
  linear_combination 2*R*sin (halfAngle n)*cos (halfAngle n) * sin_sq_add_cos_sq (midAngle i)

/-- The R ≥ 1 hypothesis permits a uniform constant in the lower order term. -/
theorem chord_flux (hR : 1 ≤ R) (hn : 2 ≤ n) (i : Fin n) :
    chord R n ≤ 2 * (flux R n (i.val+1) - flux R n i.val) + 4 * weight R i := by
  obtain ⟨hx,hy⟩ := half_bounds hn
  have hc : 1/2 ≤ cos (halfAngle n) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) (by linarith [pi_pos])
  have hp := chord_pos (zero_lt_one.trans_le hR) hn
  have hs : 0 ≤ sin (midAngle i) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [(mid_bounds i).1]) (by linarith [(mid_bounds i).2])
  have he : cos (halfAngle n) * sin (midAngle i)^2 ≤ R * sin (midAngle i) :=
    (mul_le_mul_of_nonneg_right (cos_le_one _) (sq_nonneg _)).trans (by
      rw [one_mul, sq]
      exact mul_le_mul_of_nonneg_right ((sin_le_one _).trans hR) hs)
  rw [flux_delta, weight_eq]
  change _ ≤ _ + 4 * (chord R n * (R * sin (midAngle i)))
  linarith [mul_le_mul_of_nonneg_left he hp.le, mul_le_mul_of_nonneg_left hc hp.le]

end Latitude

end Ordered.Charts
