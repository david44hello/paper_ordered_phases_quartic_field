-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TimeWalkFlow

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! ## One-dimensional dissipation and the diagonal estimate

For a nonnegative row of weighted mass one and circle length at least
one, the total variation of its square controls its maximum. Applied
at a maximum of `s * q(s)^2`, where `q` is the squared L² norm, this
gives the uniform heat bound without selecting Fourier representatives.
-/

variable {N : ℕ} [NeZero N] {ε : ℝ}

def energy (ε : ℝ) (f : ZMod N → ℝ) := ∑ i, (f (i+1) - f i)^2 / ε

def normSq (ε : ℝ) (f : ZMod N → ℝ) := ∑ i, ε * f i ^ 2

theorem energy_nonneg (he : 0 < ε) (f : ZMod N → ℝ) : 0 ≤ energy ε f :=
  sum_nonneg fun _ _ => by positivity

theorem normSq_nonneg (he : 0 < ε) (f : ZMod N → ℝ) : 0 ≤ normSq ε f :=
  sum_nonneg fun _ _ => by positivity

theorem sum_shift (f : ZMod N → ℝ) : (∑ i, f (i+1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight 1) f

theorem dissipation (he : 0 < ε) (f : ZMod N → ℝ) :
    (∑ i, ε * f i * generator N ε f i) = -energy ε f := by
  let h (i : ZMod N) := (f i ^ 2 - f i * f (i-1)) / ε
  have hid (i : ZMod N) : ε * f i * generator N ε f i =
      (h (i+1) - h i) - (f (i+1) - f i)^2 / ε := by
    unfold h
    rw [generator_apply, add_sub_cancel_right]
    field_simp
    ring
  simp_rw [hid, sum_sub_distrib, sum_shift h, sub_self, zero_sub, energy]

theorem Evolves.normSq_deriv {u : ℝ → ZMod N → ℝ} (hu : Evolves ε u) (he : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t => normSq ε (u t)) (-2 * energy ε (u s)) s := by
  have hh : -2 * energy ε (u s) = ∑ i, ε * (2 * u s i * generator N ε (u s) i) := by
    rw [show -2 * energy ε (u s) = 2 * -energy ε (u s) by ring, ← dissipation he, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  refine HasDerivAt.fun_sum fun i _ => ?_
  simpa using! ((hu s i).pow 2).const_mul ε

/-- Variation on one oriented arc is dominated by variation on the cycle. -/
theorem arc_le (f : ZMod N → ℝ) (x y : ZMod N) :
    f y - f x ≤ ∑ i, |f (i+1) - f i| := by
  let l := (y-x).val
  let p (j : ℕ) := x + (j : ZMod N)
  have hi : Set.InjOn p (range l) := by
    intro j hj k hk heq
    have hj' := (mem_range.mp hj).trans (y-x).val_lt
    have hk' := (mem_range.mp hk).trans (y-x).val_lt
    have hh := congrArg ZMod.val (add_left_cancel heq : (j : ZMod N) = k)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hk'] using hh
  have hx : p 0 = x := by simp [p]
  have hy : p l = y := by simp [p,l]
  have ht : f y - f x = ∑ j ∈ range l, (f (p (j+1)) - f (p j)) := by
    rw [sum_range_sub (fun j => f (p j)), hx, hy]
  rw [ht]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((range l).image p)) (fun _ _ _ => abs_nonneg _))
  rw [sum_image hi]
  refine sum_le_sum fun j _ => ?_
  rw [show p (j+1) = p j + 1 by simp [p,add_assoc]]
  exact le_abs_self _

theorem variation_sq (he : 0 < ε) (f : ZMod N → ℝ) :
    (∑ i, |f (i+1)^2 - f i^2|)^2 ≤ 4 * energy ε f * normSq ε f := by
  let a (i : ZMod N) := |f (i+1)-f i|
  let b (i : ZMod N) := |f (i+1)+f i|
  have hu (i : ZMod N) : |f (i+1)^2 - f i^2| = a i * b i := by
    rw [sq_sub_sq, abs_mul, mul_comm]
  have ha : ∑ i, a i ^ 2 = ε * energy ε f := by
    unfold a energy
    simp_rw [sq_abs, mul_sum, mul_div_cancel₀ _ he.ne']
  have hb : ε * ∑ i, b i ^ 2 ≤ 4 * normSq ε f := by
    have h (i : ZMod N) : b i ^ 2 ≤ 2 * f (i+1)^2 + 2 * f i^2 := by
      unfold b
      rw [sq_abs]
      linarith [sq_nonneg (f (i+1) - f i)]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => h i)) he.le).trans
    rw [sum_add_distrib, sum_shift (fun i => 2 * f i^2), ← mul_sum, normSq, ← mul_sum]
    exact le_of_eq (by ring)
  simp_rw [hu]
  refine (sum_mul_sq_le_sq_mul_sq univ a b).trans ?_
  rw [ha]
  linarith [mul_le_mul_of_nonneg_left hb (energy_nonneg he f)]

theorem row_nash (he : 0 < ε) (hp : 1 ≤ N * ε) (f : ZMod N → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, ε * f i = 1) (hq : 2 ≤ normSq ε f) :
    normSq ε f ^ 3 ≤ 16 * energy ε f := by
  obtain ⟨x,_,hx⟩ := univ.exists_min_image f univ_nonempty
  obtain ⟨y,_,hy⟩ := univ.exists_max_image f univ_nonempty
  have hlo : f x ≤ 1 := by
    have hm : ∑ i : ZMod N, ε * f x ≤ ∑ i, ε * f i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) he.le
    rw [h1, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hm
    linarith [mul_le_mul_of_nonneg_right hp (h0 x)]
  have hhi : normSq ε f ≤ f y := by
    calc
      _ ≤ ∑ i, ε * f i * f y := by
        refine sum_le_sum fun i hi => ?_
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hy i hi) (mul_nonneg he.le (h0 i))
      _ = f y := by rw [← sum_mul, h1, one_mul]
  let V := ∑ i, |f (i+1)^2 - f i^2|
  have hk : normSq ε f ^ 2 / 2 ≤ V := by
    have ha : f y ^ 2 - f x ^ 2 ≤ V := arc_le (fun i => f i^2) x y
    nlinarith [pow_le_pow_left₀ (h0 x) hlo 2, pow_le_pow_left₀ (normSq_nonneg he f) hhi 2]
  apply le_of_mul_le_mul_right _ (show 0 < normSq ε f by linarith)
  have hh : V ^ 2 ≤ 4 * energy ε f * normSq ε f := variation_sq he f
  linarith [pow_le_pow_left₀ (by positivity) hk 2]

/-- At a positive maximum of `s q(s)^2`, dissipation bounds the energy
by `q(s)/(4s)`. The large-q branch of the cycle inequality suffices. -/
theorem normSq_decay (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ N * ε)
    {t : ℝ} (ht : 0 < t) (y : ZMod N) :
    t * normSq ε (fun i => heat ε t i y) ^ 2 ≤ 4 * max 1 t := by
  let f (u : ℝ) (i : ZMod N) := heat ε u i y
  let q (u : ℝ) := normSq ε (f u)
  let e (u : ℝ) := energy ε (f u)
  let F (u : ℝ) := u * q u ^ 2
  have hd (u : ℝ) : HasDerivAt q (-2 * e u) u :=
    (heat_evolves ε y).normSq_deriv he u
  have hd' (u : ℝ) : HasDerivAt F (q u ^ 2 + u * (2 * q u * (-2*e u))) u := by
    simpa [F] using! (hasDerivAt_id' u).mul ((hd u).pow 2)
  have hct : Continuous F := continuous_iff_continuousAt.mpr (fun u => (hd' u).continuousAt)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr ht.le) hct.continuousOn
  refine (hmax (Set.right_mem_Icc.mpr ht.le)).trans ?_
  change u * q u ^ 2 ≤ _
  have hq : 0 ≤ q u := normSq_nonneg he _
  have h₀ := hu.1
  rcases le_total (q u) 2 with hsmall|hlarge
  · have hq' := pow_le_pow_left₀ hq hsmall 2
    linarith [mul_le_mul_of_nonneg_left hq' h₀, hu.2, le_max_right (1:ℝ) t]
  rcases h₀.eq_or_lt with hz|hu'
  · rw [← hz, zero_mul]
    positivity
  have hm := slope_at_max (f := F) hu' hu.2 (fun _ h => hmax h) (hd' u)
  have hmass : ∑ i, ε * f u i = 1 := by
    unfold f
    simp_rw [heat_symm hN he u _ y]
    exact markov hN he u y
  have hn : q u ^ 3 ≤ 16 * e u :=
    row_nash he hp (f u) (fun i => heat_nonneg he hu'.le i y) hmass hlarge
  have hqe : u * e u ≤ q u / 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * q u by linarith)
    linarith
  have hh : u * q u ^ 2 ≤ 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < q u by linarith)
    linarith [mul_le_mul_of_nonneg_left hn hu'.le]
  exact hh.trans (le_mul_of_one_le_right (by norm_num) (le_max_left _ _))

theorem heat_sq_bound (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ N * ε)
    {s : ℝ} (hs : 0 < s) (x y : ZMod N) :
    s * heat ε s x y ^ 2 ≤ 8 * max 1 s := by
  let t := s/2
  have ht : 0 < t := by unfold t; positivity
  let q (z : ZMod N) := normSq ε (fun i => heat ε t i z)
  have hq (z : ZMod N) : t * q z ^ 2 ≤ 4 * max 1 s := by
    apply (normSq_decay hN he hp ht z).trans
    gcongr
    unfold t
    linarith
  have hx : heat ε s x y ≤ (q x + q y) / 2 := by
    have hxy := semigroup hN he t t x y
    rw [show t + t = s by unfold t; ring] at hxy
    rw [← hxy, le_div_iff₀ (by norm_num : (0:ℝ) < 2), sum_mul]
    unfold q normSq
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [heat_symm hN he t x i]
    linarith [mul_nonneg he.le (sq_nonneg (heat ε t i x - heat ε t i y))]
  have hh : heat ε s x y ^ 2 ≤ (q x ^ 2 + q y ^ 2) / 2 := by
    linarith [pow_le_pow_left₀ (heat_nonneg he hs.le x y) hx 2, sq_nonneg (q x - q y)]
  have hs' : s = 2*t := by unfold t; ring
  calc
    _ ≤ s * ((q x ^ 2 + q y ^ 2)/2) := mul_le_mul_of_nonneg_left hh hs.le
    _ = t * q x^2 + t * q y^2 := by rw [hs']; ring
    _ ≤ _ := by linarith [hq x, hq y]

theorem diagonal (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ N * ε)
    {s : ℝ} (hs : 0 < s) (x y : ZMod N) :
    heat ε s x y ≤ 3 * (1 + (√s)⁻¹) := by
  have hh := heat_sq_bound hN he hp hs x y
  rcases le_total s 1 with h|h
  · rw [max_eq_left h] at hh
    have h₁ : heat ε s x y * √s ≤ 3 := by
      have ht : (heat ε s x y * √s)^2 ≤ 8 := by
        rw [mul_pow, sq_sqrt hs.le]
        linarith
      nlinarith
    have hu := (le_div_iff₀ (sqrt_pos.mpr hs)).mpr h₁
    rw [div_eq_mul_inv] at hu
    linarith
  · rw [max_eq_right h] at hh
    have h₁ : heat ε s x y^2 ≤ 8 := le_of_mul_le_mul_left (by linarith) hs
    nlinarith [show 0 ≤ (√s)⁻¹ by positivity]

theorem half_time_bound (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ N * ε)
    {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (x y : ZMod N) :
    heat ε (s/2) x y ≤ 4 * (√s)⁻¹ := by
  have hh := heat_sq_bound hN he hp (half_pos hs) x y
  rw [max_eq_left (by linarith : s/2 ≤ 1)] at hh
  rw [← div_eq_mul_inv, le_div_iff₀ (sqrt_pos.mpr hs)]
  have ht : (heat ε (s/2) x y * √s)^2 ≤ 16 := by
    rw [mul_pow, sq_sqrt hs.le]
    linarith
  nlinarith

end Ordered.TimeWalk
