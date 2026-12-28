-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoBlocksWalk

/-! Moves inside the annulus. From any point one axis direction leads away from both spheres, and
the same direction can be used at all nearby points. -/
@[expose] public section
noncomputable section
open Real Set QuarticField
open scoped Classical
namespace Ordered.Charts.Physical

theorem signedAxis_sq (z : E) (t : ℝ) (k : Fin 3) (b : Bool) :
    ‖z + t • signedAxis (k,b)‖^2 = ‖z‖^2 + 2*t*((if b then 1 else -1) * z k) + t^2 := by
  rw [norm_sq, norm_sq]
  fin_cases k <;> cases b <;> simp [signedAxis] <;> ring

theorem coordinate_le (z : E) (k : Fin 3) : |z k| ≤ ‖z‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

theorem largest (z : E) : ∃ (k : Fin 3) (b : Bool), ‖z‖/2 ≤ (if b then (1:ℝ) else -1) * z k := by
  obtain ⟨k,-,hk⟩ := Finset.exists_max_image Finset.univ (fun k => |z k|) Finset.univ_nonempty
  have h : ‖z‖/2 ≤ |z k| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [div_pow, norm_sq, sq_abs]
    have aux : ∀ j, z j ^ 2 ≤ z k ^ 2 := fun j => sq_le_sq.mpr (hk j (Finset.mem_univ j))
    linarith [aux 0, aux 1, aux 2, sq_nonneg (z k)]
  rcases le_total 0 (z k) with h0 | h0
  · exact ⟨k,true,by simpa [abs_of_nonneg h0] using h⟩
  · exact ⟨k,false,by simpa [abs_of_nonpos h0] using h⟩

variable (P : Physical)

theorem inward {z : E} (hz : z ∈ P.shell) : ∃ p, ∀ t, 0 ≤ t → t ≤ P.R →
    (P.R + t/4 ≤ ‖z + t • signedAxis p‖ ∧ ‖z + t • signedAxis p‖ ≤ 5*P.R - t/4) ∧
      ∀ y ∈ P.shell, ‖y-z‖ ≤ P.R/50 → y + t • signedAxis p ∈ P.shell := by
  have hR := P.radius_pos
  obtain ⟨k,b,hk⟩ := largest z
  have hz1 := hz.1
  have hz2 := hz.2
  have hlen : ∀ (w : E) (p) (t : ℝ), 0 ≤ t → ‖w + t • signedAxis p‖ ≤ ‖w‖ + t ∧ ‖w‖ - t ≤ ‖w + t • signedAxis p‖ := by
    intro w p t ht
    have ha : ‖t • signedAxis p‖ = t := by rw [norm_smul, signedAxis_norm, mul_one, Real.norm_of_nonneg ht]
    refine ⟨(norm_add_le _ _).trans_eq (by rw [ha]),?_⟩
    have := norm_sub_le (w + t • signedAxis p) (t • signedAxis p)
    rw [add_sub_cancel_right, ha] at this
    linarith
  have hdiff : ∀ y : E, ‖y-z‖ ≤ P.R/50 → |y k - z k| ≤ P.R/50 := fun y hy =>
    (coordinate_le (y-z) k).trans hy
  by_cases h3 : ‖z‖ ≤ 3*P.R
  · refine ⟨(k,b),fun t ht htR => ⟨⟨?_,?_⟩,fun y hy hyz => ⟨?_,?_⟩⟩⟩
    · have : ‖z‖ + t/4 ≤ ‖z + t • signedAxis (k,b)‖ := by
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [signedAxis_sq]
        nlinarith [mul_le_mul_of_nonneg_left hk ht, mul_nonneg ht (norm_nonneg z), sq_nonneg t]
      linarith
    · linarith [(hlen z (k,b) t ht).1]
    · refine hy.1.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [signedAxis_sq]
      have hd := abs_le.mp (hdiff y hyz)
      have hs : 0 ≤ (if b then (1:ℝ) else -1) * y k := by
        cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hk ⊢ <;> linarith [hd.1, hd.2]
      nlinarith [mul_nonneg ht hs, sq_nonneg t]
    · have h1 := (hlen y (k,b) t ht).1
      have h2 := norm_sub_norm_le y z
      linarith
  · push Not at h3
    refine ⟨(k,!b),fun t ht htR => ⟨⟨?_,?_⟩,fun y hy hyz => ⟨?_,?_⟩⟩⟩
    · linarith [(hlen z (k,!b) t ht).2]
    · have : ‖z + t • signedAxis (k,!b)‖ ≤ ‖z‖ - t/4 := by
        apply le_of_sq_le_sq _ (by linarith)
        rw [signedAxis_sq]
        have hs : (if !b then (1:ℝ) else -1) * z k ≤ -(‖z‖/2) := by
          cases b <;> simp at hk ⊢ <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left hs ht, mul_le_mul_of_nonneg_left (htR.trans hz1) ht]
      linarith
    · have h1 := (hlen y (k,!b) t ht).2
      have h2 := norm_sub_norm_le z y
      rw [norm_sub_rev] at h2
      linarith
    · refine (le_of_sq_le_sq ?_ (norm_nonneg y)).trans hy.2
      rw [signedAxis_sq]
      have hd := abs_le.mp (hdiff y hyz)
      have hs : (if !b then (1:ℝ) else -1) * y k ≤ -P.R := by
        cases b <;> simp at hk ⊢ <;> linarith [hd.1, hd.2]
      nlinarith [mul_le_mul_of_nonneg_left hs ht, mul_le_mul_of_nonneg_left htR ht]

/-- Two nearby sites are joined by an inward move, a box path and an outward move. -/
theorem good_of_near {n N : ℕ} {r : ℝ} (hr : r ≤ P.R/300) (hN : 24*r ≤ N * mesh n)
    (hN' : N * mesh n ≤ 25*r) {S : Finset Site} (hS : ∀ w, lattice n w ∈ P.shell → w ∈ S)
    {z y : Site} (hz : lattice n z ∈ P.shell) (hy : lattice n y ∈ P.shell)
    (hd : ‖lattice n z - lattice n y‖ ≤ 6*r) : ∃ p, Good S p N (y-z) z := by
  have hR := P.radius_pos
  have hm := mesh_pos n
  rw [norm_sub_rev] at hd
  obtain ⟨p,hp⟩ := P.inward hz
  have hj : ∀ j ≤ N, 0 ≤ j * mesh n ∧ j * mesh n ≤ P.R := by
    intro j hj
    have : (j:ℝ) * mesh n ≤ N * mesh n := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hm.le
    exact ⟨by positivity,by linarith⟩
  refine ⟨p,fun j hjN => hS _ ?_,fun j hjN => hS _ ?_,fun t ht => hS _ ?_⟩
  · rw [lattice_add, lattice_steps]
    exact (hp _ (hj j hjN).1 (hj j hjN).2).2 _ hz (by rw [sub_self, norm_zero]; positivity)
  · rw [add_sub_cancel, lattice_add, lattice_steps]
    exact (hp _ (hj j hjN).1 (hj j hjN).2).2 _ hy (by linarith)
  · rw [lattice_add, lattice_add, lattice_steps]
    have ht' : ‖lattice n t‖ ≤ 6*r := by
      refine (lattice_mono n ht).trans ?_
      rw [lattice_sub]
      exact hd
    obtain ⟨h1,h2⟩ := (hp _ (hj N le_rfl).1 (hj N le_rfl).2).1
    have h3 := norm_add_le (lattice n z + (N * mesh n) • signedAxis p) (lattice n t)
    have h4 := norm_sub_le (lattice n z + (N * mesh n) • signedAxis p + lattice n t) (lattice n t)
    rw [add_sub_cancel_right] at h4
    exact ⟨by linarith,by linarith⟩

end Ordered.Charts.Physical
end
