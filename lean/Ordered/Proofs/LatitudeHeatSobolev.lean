-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatSlices
public import Ordered.Proofs.ChartsEnergy

/-!
# A discrete two-dimensional Sobolev inequality
Use longitude and
meridian slices and the exact factorization of the spherical weights.
-/

@[expose] public section
noncomputable section

open Real

namespace Ordered.Charts

namespace Latitude

variable {R : ℝ} {n m : ℕ} [NeZero m]

def merTV (R : ℝ) (u : Sites n m → ℝ) :=
  ∑ j : ZMod m, longitude m * south R (fun i => u (i,j))

def lonTV (R : ℝ) (u : Sites n m → ℝ) :=
  ∑ i : Fin n, chord R n * east (fun j => u (i,j))

def flat (R : ℝ) (u : Sites n m → ℝ) :=
  ∑ j : ZMod m, longitude m * flatMass R (fun i => u (i,j))

theorem longitude_pos (m : ℕ) [NeZero m] : 0 < longitude m :=
  div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos _))

theorem flat_le (hR : 1 ≤ R) (hn : 2 ≤ n) {u : Sites n m → ℝ} (hu : ∀ x, 0 ≤ u x) :
    flat R u ≤ 2 * merTV R u + 4 * (sphere R n m).mass u := by
  have hm : (sphere R n m).mass u =
      ∑ j : ZMod m, longitude m * areaMass R (fun i => u (i,j)) := by
    rw [Mesh.mass, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sphere, areaMass, Finset.mul_sum, mul_assoc]
  rw [hm, flat, merTV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (flat_bound hR hn (u := fun i => u (i,j))
    (fun i => hu _)) (longitude_pos m).le
  convert h using 1
  ring

theorem merTV_nonneg (hR : 0 < R) (u : Sites n m → ℝ) : 0 ≤ merTV R u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (longitude_pos m).le
    (Finset.sum_nonneg fun i _ => mul_nonneg (rim_nonneg hR i).2 (abs_nonneg _))

theorem lonTV_nonneg (hR : 0 < R) (hn : 2 ≤ n) (u : Sites n m → ℝ) :
    0 ≤ lonTV R u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (chord_pos hR hn).le
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem flat_nonneg (hR : 0 < R) (hn : 2 ≤ n) {u : Sites n m → ℝ} (hu : ∀ x, 0 ≤ u x) :
    0 ≤ flat R u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (longitude_pos m).le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (chord_pos hR hn).le (hu _))

/-- The two factors are the integrals of the meridian and longitude
supremum bounds. The second factor uses the unweighted meridian sum. -/
theorem slices (hR : 0 < R) (hn : 2 ≤ n) {u : Sites n m → ℝ} (hu : ∀ x, 0 ≤ u x) :
    (sphere R n m).L2sq u ≤ (3 * flat R u + merTV R u) * (flat R u + lonTV R u) := by
  let a (i : Fin n) := (∑ j : ZMod m, longitude m * u (i,j)) + east (fun j => u (i,j))
  let b (j : ZMod m) := 3 * flatMass R (fun i => u (i,j)) + south R (fun i => u (i,j))
  have ha (i : Fin n) (j : ZMod m) : u (i,j) ≤ a i :=
    longitude_bound (u := fun t => u (i,t)) (fun t => hu _) j
  have hb (i : Fin n) (j : ZMod m) : radius R i * u (i,j) ≤ b j :=
    column_bound hR hn (u := fun t => u (t,j)) (fun t => hu _) i
  have hs : (∑ i, chord R n * a i) = flat R u + lonTV R u := by
    simp only [a, mul_add, Finset.sum_add_distrib, lonTV]
    congr 1
    simp only [flat, flatMass, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have ht : (∑ j, longitude m * b j) = 3 * flat R u + merTV R u := by
    simp only [b, mul_add, Finset.sum_add_distrib, merTV, flat]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hs, ← ht, Mesh.L2sq, Mesh.mass, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hp := longitude_pos m
  have hq := chord_pos hR hn
  have hr := radius_pos hR hn i
  calc
    _ = (longitude m * (radius R i * u (i,j))) * (chord R n * u (i,j)) := by
      simp only [sphere, weight_eq]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hb i j) hp.le)
      (mul_le_mul_of_nonneg_left (ha i j) hq.le) (mul_nonneg hq.le (hu _))
      (mul_nonneg hp.le ((mul_nonneg hr.le (hu _)).trans (hb i j)))

/-- Uniform graph BV inequality. It holds with no relation between n and m. -/
theorem sobolev (hR : 1 ≤ R) (hn : 2 ≤ n) {u : Sites n m → ℝ} (hu : ∀ x, 0 ≤ u x) :
    (sphere R n m).L2sq u ≤ 48 * ((sphere R n m).mass u + merTV R u + lonTV R u)^2 := by
  have hp := zero_lt_one.trans_le hR
  have hf := flat_le hR hn hu
  have hf0 := flat_nonneg hp hn hu
  have hm := merTV_nonneg hp u
  have hl := lonTV_nonneg hp hn u
  have hq := (sphere_valid hp n m).mass_nn hu
  let A := (sphere R n m).mass u + merTV R u + lonTV R u
  have h1 : 3 * flat R u + merTV R u ≤ 12 * A := by unfold A; linarith
  have h2 : flat R u + lonTV R u ≤ 4 * A := by unfold A; linarith
  have h3 : 0 ≤ A := by unfold A; positivity
  exact (slices hp hn hu).trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
    (by change 12*A * (4*A) = 48 * A^2; ring))

end Latitude

end Ordered.Charts
