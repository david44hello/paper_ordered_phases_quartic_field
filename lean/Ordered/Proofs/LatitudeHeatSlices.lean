-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatGeometry

/-!
# One-dimensional estimates in both directions
Telescoping the
radial flux controls the polar rings without extending over the caps.
-/

@[expose] public section
noncomputable section

open Real

namespace Ordered.Charts

namespace Latitude

variable {R : ℝ} {n m : ℕ}

private lemma path_bound {α : Type*} [Fintype α] (p : ℕ → α) (σ : α → α) (u : α → ℝ)
    (hs : ∀ j, p (j+1) = σ (p j)) {k : ℕ}
    (hi : Set.InjOn p ↑(Finset.range k)) :
    u (p k) ≤ u (p 0) + ∑ j, |u j - u (σ j)| := by
  classical
  have he := Finset.sum_range_sub (fun j => u (p j)) k
  have ht := Finset.abs_sum_le_sum_abs (fun j => u (p (j+1)) - u (p j)) (Finset.range k)
  rw [he] at ht
  have h1 := (le_abs_self _).trans ht
  apply sub_le_iff_le_add'.mp
  refine h1.trans ?_
  calc
    _ = ∑ j ∈ (Finset.range k).image p, |u j - u (σ j)| := by
      rw [Finset.sum_image hi]
      exact Finset.sum_congr rfl fun j _ => by rw [hs, abs_sub_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)

open Fin.NatCast in
theorem along_latitude [NeZero n] (u : Fin n → ℝ) (i : Fin n) :
    u i ≤ u 0 + ∑ j, |u j - u (finRotate n j)| := by
  have hi : Set.InjOn (fun k : ℕ => (k : Fin n)) ↑(Finset.range i.val) := by
    intro a ha b hb he
    have ha' := (Finset.mem_range.mp ha).trans i.isLt
    have hb' := (Finset.mem_range.mp hb).trans i.isLt
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using
      congrArg Fin.val he
  have h := path_bound _ (finRotate n) u
    (fun j => by simp only [Nat.cast_succ, finRotate_apply]) hi
  simpa using h

theorem along_longitude [NeZero m] (u : ZMod m → ℝ) (a b : ZMod m) :
    u a ≤ u b + ∑ j, |u j - u (j+1)| := by
  let p := fun k : ℕ => b + (k : ZMod m)
  have hi : Set.InjOn p ↑(Finset.range (a-b).val) := by
    intro r hr s hs he
    have hr' := (Finset.mem_range.mp hr).trans (ZMod.val_lt _)
    have hs' := (Finset.mem_range.mp hs).trans (ZMod.val_lt _)
    have he' : (r : ZMod m) = (s : ZMod m) := add_left_cancel he
    simpa only [ZMod.val_natCast_of_lt hr', ZMod.val_natCast_of_lt hs'] using
      congrArg ZMod.val he'
  have h := path_bound p (fun j => j+1) u (fun j => by simp [p, add_assoc]) hi
  simpa [p] using h

def east [NeZero m] (u : ZMod m → ℝ) := ∑ j, |u j - u (j+1)|

theorem longitude_bound [NeZero m] {u : ZMod m → ℝ} (hu : ∀ i, 0 ≤ u i) (a : ZMod m) :
    u a ≤ (∑ b, longitude m * u b) + east u := by
  obtain ⟨b, -, hb⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
  refine (along_longitude u a b).trans (add_le_add ?_ le_rfl)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : 0 < longitude m := by unfold longitude; positivity
  calc
    _ ≤ (2*π) * u b := le_mul_of_one_le_left (hu b) (by linarith [pi_gt_three])
    _ = ∑ _j : ZMod m, longitude m * u b := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, longitude]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j (Finset.mem_univ _)) hp.le

def south (R : ℝ) (u : Fin n → ℝ) :=
  ∑ i, rim R n (i.val+1) * |u i - u (finRotate n i)|

def flatMass (R : ℝ) (u : Fin n → ℝ) := ∑ i, chord R n * u i
def areaMass (R : ℝ) (u : Fin n → ℝ) := ∑ i, weight R i * u i

theorem summation_by_parts (R : ℝ) (hn : 2 ≤ n) (u : Fin n → ℝ) :
    (∑ i, (flux R n (i.val+1) - flux R n i.val) * u i) =
      ∑ i, flux R n (i.val+1) * (u i - u (finRotate n i)) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  have he := Equiv.sum_comp (finRotate n) (fun i => flux R n i.val * u i)
  simpa only [flux_rotate R hn] using he.symm

theorem flat_bound (hR : 1 ≤ R) (hn : 2 ≤ n) {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    flatMass R u ≤ 2 * south R u + 4 * areaMass R u := by
  have hp := zero_lt_one.trans_le hR
  have h1 (i : Fin n) :
      flux R n (i.val+1) * (u i - u (finRotate n i)) ≤
        rim R n (i.val+1) * |u i - u (finRotate n i)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, flux, abs_mul, abs_of_nonneg (rim_nonneg hp i).2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (rim_nonneg hp i).2 (abs_cos_le_one _)) (abs_nonneg _)
  calc
    _ ≤ ∑ i, (2 * (flux R n (i.val+1) - flux R n i.val) + 4 * weight R i) * u i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (chord_flux hR hn i) (hu i)
    _ = 2 * (∑ i, flux R n (i.val+1) * (u i - u (finRotate n i))) + 4 * areaMass R u := by
      rw [← summation_by_parts R hn]
      simp only [areaMass, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i)
      (by norm_num)) le_rfl

theorem column_bound (hR : 0 < R) (hn : 2 ≤ n) {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (i : Fin n) : radius R i * u i ≤ 3 * flatMass R u + south R u := by
  have : NeZero n := ⟨by omega⟩
  let z := fun j : Fin n => rim R n j.val * u j
  have h0 : z 0 = 0 := by simp [z, rim_zero]
  have h1 (j : Fin n) :
      |z j - z (finRotate n j)| ≤ 2 * (chord R n * u j) +
        rim R n (j.val+1) * |u j - u (finRotate n j)| := by
    have hd : |rim R n j.val - rim R n (j.val+1)| ≤ 2 * chord R n := by
      have h := abs_sub_le (rim R n j.val) (radius R j) (rim R n (j.val+1))
      rw [abs_sub_comm (radius R j)] at h
      linarith [(rim_close hR hn j).1, (rim_close hR hn j).2]
    have he : z j - z (finRotate n j) =
        (rim R n j.val - rim R n (j.val+1)) * u j +
        rim R n (j.val+1) * (u j - u (finRotate n j)) := by
      unfold z; rw [rim_rotate R hn]; ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hu j), abs_of_nonneg (rim_nonneg hR j).2, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hd (hu j)) le_rfl
  have hz : z i ≤ 2 * flatMass R u + south R u := by
    have h := along_latitude z i
    rw [h0, zero_add] at h
    refine h.trans ?_
    rw [flatMass, south, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => h1 j
  have hle : chord R n * u i ≤ flatMass R u :=
    Finset.single_le_sum (f := fun j => chord R n * u j)
      (fun j _ => mul_nonneg (chord_pos hR hn).le (hu j)) (Finset.mem_univ i)
  have he : radius R i - rim R n i.val ≤ chord R n :=
    (le_abs_self _).trans ((abs_sub_comm ..).trans_le (rim_close hR hn i).1)
  unfold z at hz
  linarith [mul_le_mul_of_nonneg_right he (hu i)]

end Latitude

end Ordered.Charts
