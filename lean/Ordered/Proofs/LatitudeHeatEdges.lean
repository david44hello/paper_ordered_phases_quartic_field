-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatSobolev
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The two actual families of latitude edges
The rotated south
edge at the last cell is a bookkeeping device with zero conductance.
-/

@[expose] public section
noncomputable section

open Real

namespace Ordered.Charts

variable {ι : Type*} [Fintype ι]

def edgeEnergy (c : ι → ℝ) (σ : Equiv.Perm ι) (x : ι → ℝ) :=
  ∑ i, c i * (x i - x (σ i))^2

theorem edge_energy_nn {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (σ : Equiv.Perm ι) (x : ι → ℝ) :
    0 ≤ edgeEnergy c σ x := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

theorem Mesh.energy_forward (G : Mesh ι) (q : ι → ι → ℝ)
    (h : ∀ i j, G.c i j = q i j + q j i) (x : ι → ℝ) :
    G.energy x = ∑ i, ∑ j, q i j * (x i - x j)^2 := by
  let a (i j : ι) := q i j * (x i - x j)^2
  have he : (∑ i, ∑ j, a i j) = ∑ i, ∑ j, a j i := Finset.sum_comm
  change _ = ∑ i, ∑ j, a i j
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  conv_rhs => rw [two_mul]; rhs; rw [he]
  simp only [energy, form, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  unfold a
  ring

/-- Cauchy on an oriented edge family, with a charge to both endpoints.
The quantity A is the area (length in two dimensions) of the face. -/
theorem edge_square {G : Mesh ι} (hg : G.Valid) (σ : Equiv.Perm ι)
    (A c : ι → ℝ) {D : ℝ} (hd : 0 ≤ D) (hc : ∀ i, 0 ≤ c i)
    (hl : ∀ i, A i ^ 2 ≤ D * c i * G.w i)
    (hr : ∀ i, A i ^ 2 ≤ D * c i * G.w (σ i)) (x : ι → ℝ) :
    (∑ i, A i * |x i ^ 2 - x (σ i) ^ 2|)^2 ≤ 4 * D * G.L2sq x * edgeEnergy c σ x := by
  let u (i : ι) := G.w i * x i ^ 2
  have hu (i : ι) : 0 ≤ u i := mul_nonneg (hg.pos i).le (sq_nonneg _)
  have he : 4 * D * G.L2sq x = ∑ i, 2 * D * (u i + u (σ i)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp σ u]
    change 4 * D * (∑ i, u i) = _
    ring
  rw [he]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (by positivity) (add_nonneg (hu i) (hu _)))
    (fun i _ => mul_nonneg (hc i) (sq_nonneg _)) ?_
  intro i _
  have h1 : A i ^ 2 * (x i + x (σ i))^2 ≤ 2 * D * (u i + u (σ i)) * c i := by
    have h2 := mul_le_mul_of_nonneg_right (hl i) (sq_nonneg (x i))
    have h3 := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (x (σ i)))
    unfold u
    linarith [mul_nonneg (sq_nonneg (A i)) (sq_nonneg (x i - x (σ i)))]
  rw [mul_pow, sq_abs]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (x i - x (σ i)))]

namespace Latitude

variable {n m : ℕ} [NeZero m] {R : ℝ}

def down (n m : ℕ) : Equiv.Perm (Sites n m) := Equiv.prodCongr (finRotate n) (Equiv.refl _)

def right (n m : ℕ) : Equiv.Perm (Sites n m) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

def merC (R : ℝ) (x : Sites n m) :=
  longitude m * (rim R n (x.1.val + 1) / width R n)
def lonC (R : ℝ) (x : Sites n m) :=
  weight R x.1 / (longitude m * radius R x.1 ^ 2)
def merArea (R : ℝ) (x : Sites n m) := longitude m * rim R n (x.1.val+1)

lemma merC_nn (hR : 0 < R) (hn : 2 ≤ n) (x : Sites n m) : 0 ≤ merC R x :=
  mul_nonneg (longitude_pos m).le (div_nonneg (rim_nonneg hR x.1).2 (width_pos hR hn).le)

lemma lonC_nn (hR : 0 < R) (x : Sites n m) : 0 ≤ lonC R x :=
  div_nonneg (weight_pos hR x.1).le (mul_nonneg (longitude_pos m).le (sq_nonneg _))

lemma meridian_eq (R : ℝ) (hn : 2 ≤ n) (i j : Fin n) :
    meridian R i j =
      if finRotate n i = j then rim R n (i.val + 1) / width R n else 0 := by
  rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hi | hi
  · have he : finRotate n i = j ↔ i.val + 1 = j.val := by
      rw [Fin.ext_iff, next_val i hi]
    by_cases hij : i.val + 1 = j.val
    · rw [ite_eq_left (he.mpr hij), hij]
      simp only [meridian, ite_eq_left hij, rim]
    · simp only [meridian, ite_eq_right hij, ite_eq_right (mt he.mp hij)]
  · simp [meridian, hi, rim_pole R hn, (show n ≠ j.val by omega)]

omit [NeZero m] in
theorem forward_eq (R : ℝ) (hn : 2 ≤ n) (x y : Sites n m) :
    forward R x y = (if down n m x = y then merC R x else 0) +
      (if right n m x = y then lonC R x else 0) := by
  rcases x with ⟨i,t⟩
  rcases y with ⟨j,u⟩
  simp only [forward, meridian_eq R hn, merC, lonC, down, right,
    Equiv.prodCongr_apply, Equiv.coe_addRight]
  split_ifs <;> simp_all

theorem energy_eq (R : ℝ) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    (sphere R n m).energy x =
      edgeEnergy (merC R) (down n m) x + edgeEnergy (lonC R) (right n m) x := by
  rw [Mesh.energy_forward _ (forward R) (fun _ _ => rfl)]
  simp only [forward_eq R hn, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, edgeEnergy]

theorem merTV_eq (R : ℝ) (x : Sites n m → ℝ) :
    merTV R (fun i => x i ^ 2) =
      ∑ i, merArea R i * |x i ^ 2 - x (down n m i) ^ 2| := by
  rw [Fintype.sum_prod_type, merTV, Finset.sum_comm]
  simp only [merArea, south, Finset.mul_sum, down, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, mul_assoc]

theorem lonTV_eq (R : ℝ) (x : Sites n m → ℝ) :
    lonTV R (fun i => x i ^ 2) =
      ∑ i, chord R n * |x i ^ 2 - x (right n m i) ^ 2| := by
  rw [Fintype.sum_prod_type]
  simp only [lonTV, east, right, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.coe_addRight, Finset.mul_sum]

/-- The meridian charge is bounded by 6 site volumes at either end,
including the first and last nonzero edges. -/
lemma mer_charge (hR : 0 < R) (hn : 2 ≤ n) (x y : Sites n m)
    (he : |rim R n (x.1.val+1) - radius R y.1| ≤ chord R n) :
    merArea R x ^ 2 ≤ 6 * merC R x * (sphere R n m).w y := by
  have hu := width_le hR hn
  have hl := chord_le hR hn y.1
  have hv : rim R n (x.1.val+1) ≤ 3 * radius R y.1 := by linarith [(abs_le.mp he).2]
  have hp := width_pos hR hn
  have hm := longitude_pos m
  have hs := (rim_nonneg hR x.1).2
  have hr := radius_pos hR hn y.1
  have ht := mul_le_mul hv hu hp.le (by positivity)
  simp only [merArea, merC, sphere, weight_eq]
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht hs]

lemma lon_charge (hR : 0 < R) (hn : 2 ≤ n) (x : Sites n m) :
    chord R n ^ 2 = lonC R x * (sphere R n m).w x := by
  have hr := radius_pos hR hn x.1
  have hm := longitude_pos m
  simp only [lonC, sphere, weight_eq]
  field_simp

theorem merTV_square (hR : 0 < R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    merTV R (fun i => x i ^ 2) ^ 2 ≤
      4 * 6 * (sphere R n m).L2sq x * edgeEnergy (merC R) (down n m) x := by
  rw [merTV_eq]
  apply edge_square (sphere_valid hR n m) _ _ _ (by norm_num) (merC_nn hR hn)
  · exact fun i => mer_charge hR hn _ _ (rim_close hR hn i.1).2
  · intro i
    apply mer_charge hR hn
    rw [← rim_rotate R hn]
    exact (rim_close hR hn (finRotate n i.1)).1

theorem lonTV_square (hR : 0 < R) (hn : 2 ≤ n) (x : Sites n m → ℝ) :
    lonTV R (fun i => x i ^ 2) ^ 2 ≤
      4 * 1 * (sphere R n m).L2sq x * edgeEnergy (lonC R) (right n m) x := by
  rw [lonTV_eq]
  apply edge_square (sphere_valid hR n m) _ _ _ (by norm_num) (lonC_nn hR)
  · intro i; rw [one_mul]; exact (lon_charge hR hn i).le
  · intro i; rw [one_mul]; exact (lon_charge hR hn i).le

end Latitude

end Ordered.Charts
