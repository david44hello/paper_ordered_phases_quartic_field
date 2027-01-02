-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatApplication
public import Ordered.Proofs.LatitudeRingHeatChain

/-! Averages over coarse product blocks on the ring graph. The error is controlled by the graph energy, uniformly in all three meshes and up to the poles. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ordered.Charts.RingHeat
open Latitude

/-- The number of equally spaced points in one coarse interval. -/
theorem card_block {n : ℕ} {δ o η : ℝ} (hδ : 0 < δ) (ho : 0 ≤ o) (hη : 0 < η) (i : Fin n) :
    ((block (fun j : Fin n => ⌊(j.val * δ + o)/η⌋₊) i).card : ℝ) ≤ η/δ + 1 := by
  set S := block (fun j : Fin n => ⌊(j.val * δ + o)/η⌋₊) i with hS
  have hi : i ∈ S := (mem_block _).mpr rfl
  let a := S.min' ⟨i,hi⟩
  let z := S.max' ⟨i,hi⟩
  have ha := (mem_block _).mp (S.min'_mem ⟨i,hi⟩)
  have hz := (mem_block _).mp (S.max'_mem ⟨i,hi⟩)
  have haz : a.val ≤ z.val := Fin.le_def.mp (S.min'_le_max' ⟨i,hi⟩)
  have h1 : (z.val * δ + o)/η < (a.val * δ + o)/η + 1 := by
    have e : ⌊(a.val * δ + o)/η⌋₊ = ⌊(z.val * δ + o)/η⌋₊ := ha.trans hz.symm
    have l := Nat.floor_le (show 0 ≤ (a.val * δ + o)/η by positivity)
    have r := Nat.lt_floor_add_one ((z.val * δ + o)/η)
    rw [← e] at r
    linarith
  have h2 : (z.val : ℝ) - a.val < η/δ := by
    rw [lt_div_iff₀ hδ]
    rw [div_add_one hη.ne', div_lt_div_iff_of_pos_right hη] at h1
    linarith
  have hsub : S ⊆ Icc a z := fun j hj => mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩
  have h3 := card_le_card hsub
  rw [Fin.card_Icc] at h3
  have h4 : (S.card : ℝ) ≤ z.val + 1 - a.val := by
    have : S.card + a.val ≤ z.val + 1 := by omega
    have : ((S.card + a.val : ℕ) : ℝ) ≤ ((z.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at this
    linarith
  linarith

theorem floor_convex {n : ℕ} {δ o η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (i l j : Fin n)
    (h1 : i ≤ l) (h2 : l ≤ j) (h : ⌊(i.val * δ + o)/η⌋₊ = ⌊(j.val * δ + o)/η⌋₊) :
    ⌊(l.val * δ + o)/η⌋₊ = ⌊(i.val * δ + o)/η⌋₊ := by
  have m (a b : Fin n) (hab : a ≤ b) : ⌊(a.val * δ + o)/η⌋₊ ≤ ⌊(b.val * δ + o)/η⌋₊ := by
    apply Nat.floor_le_floor
    have : (a.val : ℝ) ≤ b.val := Nat.cast_le.mpr hab
    gcongr
  exact le_antisymm ((m l j h2).trans h.symm.le) (m i l h1)

/-- Uniform weights on an interval or a circle. -/
theorem uniform_chain {n : ℕ} {σ : Fin n → Fin n}
    (hσ : ∀ i : Fin n, i.val + 1 < n → (σ i).val = i.val + 1) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (u : Fin n → ℝ) :
    ∑ i, (u i - avg (fun _ => 1) (fun j : Fin n => ⌊(j.val * δ + 0)/η⌋₊) u i) ^ 2 ≤
      (η/δ + 1)^2 * ∑ i, (u i - u (σ i))^2 := by
  have h := chain (w := fun _ => 1) (c := fun _ => 1) (u := u) (k := 1) hσ (fun _ => one_pos)
    (fun _ => zero_le_one) (fun i l j h1 h2 h => floor_convex (o := 0) hδ.le hη.le i l j h1 h2 h)
    zero_le_one (card_block hδ le_rfl hη) (fun _ _ _ _ _ _ => by norm_num)
  simp only [one_mul] at h
  refine h.trans_eq ?_
  congr 1
  exact sum_congr rfl fun i _ => by ring

variable {N : ℕ} [NeZero N]

theorem cyclic_chain {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (u : ZMod N → ℝ) :
    ∑ i, (u i - avg (fun _ => 1) (fun j : ZMod N => ⌊(j.val * δ + 0)/η⌋₊) u i) ^ 2 ≤
      (η/δ + 1)^2 * ∑ i, (u i - u (i+1))^2 := by
  obtain ⟨k,rfl⟩ : ∃ k, N = k + 1 := ⟨N-1, by have := NeZero.pos N; omega⟩
  refine uniform_chain (n := k+1) (σ := fun i => i + 1) ?_ hδ hη u
  intro i hi
  rw [Fin.val_add_one_of_lt' hi]

theorem sin_between {x y z : ℝ} (hx : 0 ≤ x) (hz : z ≤ π) (h1 : x ≤ y) (h2 : y ≤ z) :
    sin x * sin z ≤ (sin x + sin z) * sin y := by
  have sx := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have sy := sin_nonneg_of_nonneg_of_le_pi (hx.trans h1) (by linarith)
  have sz := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ z) hz
  rcases le_total y (π/2) with h | h
  · have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h h1
    nlinarith
  · have : sin z ≤ sin y := by
      rw [← sin_pi_sub z, ← sin_pi_sub y]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
    nlinarith

theorem chord_width {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 2 ≤ n) : chord R n ≤ width R n := by
  have h1 := (half_bounds hn).1
  rw [show width R n = 2 * R * halfAngle n by unfold width halfAngle; ring, chord]
  exact mul_le_mul_of_nonneg_left (sin_le h1.le) (by positivity)

theorem meridian_chain {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η)
    (u : Fin n → ℝ) :
    let b := fun j : Fin n => ⌊(j.val * width R n + width R n / 2)/η⌋₊
    ∑ i, weight R i * (u i - avg (weight R) b u i) ^ 2 ≤
      (η + width R n)^2 * ∑ i : Fin n, rim R n (i.val+1) / width R n * (u i - u (finRotate n i))^2 := by
  intro b
  have hw := width_pos hR hn
  have hc := chord_pos hR hn
  have h := chain (w := weight R) (c := fun i : Fin n => rim R n (i.val+1) / width R n) (u := u)
    (b := b) (σ := finRotate n) (k := (width R n)^2)
    (fun i hi => next_val i hi) (fun i => weight_pos hR i)
    (fun i => div_nonneg (rim_nonneg hR i).2 hw.le)
    (fun i l j h1 h2 h => floor_convex hw.le hη.le i l j h1 h2 h) (sq_nonneg _)
    (card_block hw (half_pos hw).le hη) (by
      intro i l j h1 h2 _
      rw [weight_eq, weight_eq]
      have e1 : Charts.Latitude.radius R i * Charts.Latitude.radius R j ≤ (Charts.Latitude.radius R i + Charts.Latitude.radius R j) * rim R n (l.val+1) := by
        have hs : sin (midAngle i) * sin (midAngle j) ≤
            (sin (midAngle i) + sin (midAngle j)) * sin (angle n (l.val+1)) := by
          have hh := (half_bounds hn).1
          have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have mono {a b : ℕ} (hab : a ≤ b) : angle n a ≤ angle n b := by
            unfold angle
            have : (a:ℝ) ≤ b := Nat.cast_le.mpr hab
            gcongr
          apply sin_between (hh.le.trans (mid_bounds i).1) (by linarith [(mid_bounds j).2])
          · have m1 := mono (Nat.succ_le_succ (Fin.le_def.mp h1))
            have m2 := (midpoint i).2
            simp only [Nat.succ_eq_add_one] at m1
            linarith
          · have m1 := mono (Nat.succ_le_of_lt (Fin.lt_def.mp h2))
            have m2 := (midpoint j).1
            simp only [Nat.succ_eq_add_one] at m1
            linarith
        change R * sin (midAngle i) * (R * sin (midAngle j)) ≤
          (R * sin (midAngle i) + R * sin (midAngle j)) * (R * sin (angle n (l.val+1)))
        nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg R)]
      have e2 := (rim_nonneg hR l).2
      have r1 := radius_pos hR hn i
      have r2 := radius_pos hR hn j
      calc _ = chord R n * chord R n * (Charts.Latitude.radius R i * Charts.Latitude.radius R j) := by ring
        _ ≤ chord R n * width R n * ((Charts.Latitude.radius R i + Charts.Latitude.radius R j) * rim R n (l.val+1)) := by
          gcongr
          exact chord_width hR hn
        _ = _ := by field_simp)
  refine h.trans_eq ?_
  rw [← mul_pow, mul_add, mul_div_cancel₀ _ hw.ne', mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The energy of the unmodified ring, as a sum over the three edge families. -/
theorem product_split {ι τ : Type*} [Fintype ι] [Fintype τ] {G : Mesh ι} (hs : G.Symmetric)
    (σ : Equiv.Perm τ) (ε : ℝ) (u : τ × ι → ℝ) :
    (G.product σ ε).energy u = (∑ t, ε * G.energy fun i => u (t,i)) +
      ∑ i, G.w i / ε * ∑ t, (u (t,i) - u (σ t,i))^2 := by
  rw [Mesh.energy_forward _ (fun x y => (if x.1 = y.1 then ε * G.c x.2 y.2 / 2 else 0) +
    (if x.2 = y.2 then (if σ x.1 = y.1 then G.w x.2 / ε else 0) else 0))]
  · have e (t a : τ) (i j : ι) : ((if t = a then ε * G.c i j / 2 else 0) +
        (if i = j then (if σ t = a then G.w i / ε else 0) else 0)) * (u (t,i) - u (a,j))^2 =
        (if t = a then ε * (G.c i j * (u (t,i) - u (t,j)) * (u (t,i) - u (t,j)) / 2) else 0) +
        (if i = j then (if σ t = a then G.w i / ε * (u (t,i) - u (σ t,i))^2 else 0) else 0) := by
      split_ifs <;> simp_all <;> ring
    simp only [Fintype.sum_prod_type, e, sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      simp only [Mesh.energy, Mesh.form, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      simp
  · intro x y
    simp only [Mesh.product, hs x.2 y.2]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;>
      simp only [h1, h2, eq_comm, ite_true, ite_false] <;> grind

end Ordered.Charts.RingHeat
end
