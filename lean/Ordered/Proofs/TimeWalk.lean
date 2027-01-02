-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TimeWalkFlow
public import Ordered.Proofs.TimeWalkDistance
public import Ordered.Proofs.TimeWalkFold
public import Ordered.Proofs.TimeWalkEnergy
public import Ordered.Proofs.TimeWalkMoment

@[expose] public section
noncomputable section

namespace Ordered.TimeWalk

open Filter Topology Finset Real

/-! # The finite periodic time walk

`periodicTimeHeat` uses a common constant 16 for all cycle lengths
in [1,4]. `periodDoublingFolding` is the corresponding data for periods
`b` and `2*b`. Both statements allow arbitrary positive mesh size and
at least two sites on the shorter circle.
-/

open Thermal

variable {N : ℕ} [NeZero N] {ε s b C : ℝ}

/-- The small-time bound with the mesh ceiling retained, as in §4.1. -/
theorem displacement_min (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ N * ε)
    (hs : 0 < s) (hu : s ≤ 1) (x y : ZMod N) (hd : 0 < circle ε x y) :
    heat ε s x y ≤ 16 * min (√s)⁻¹ ε⁻¹ * min 1 (s / circle ε x y ^ 2) := by
  let B := min (√s)⁻¹ ε⁻¹
  have hb : 0 ≤ B := by unfold B; positivity
  have hhalf : ∀ i j : ZMod N, heat ε (s/2) i j ≤ 4 * B := by
    intro i j
    unfold B
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact le_min (half_time_bound hN he hp hs hu i j)
      ((heat_le_inv hN he (half_pos hs).le i j).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hsplit := split_displacement hN he (half_pos hs).le
    (mul_nonneg (by norm_num) hb) hhalf x y
  rw [add_halves] at hsplit
  have ht : heat ε s x y ≤ 4 * B := by
    rw [← add_halves s, ← semigroup hN he]
    have hh := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hhalf i y)
        (mul_nonneg he.le (heat_nonneg he (half_pos hs).le x i))
    rw [← sum_mul, markov hN he, one_mul] at hh
    exact hh
  change heat ε s x y ≤ 16 * B * _
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 16 * B)]
  refine le_min (by linarith) ?_
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hd)]
  linarith

theorem displacement (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ N * ε)
    (hs : 0 < s) (hu : s ≤ 1) (x y : ZMod N) (hd : 0 < circle ε x y) :
    heat ε s x y ≤ 16 * (√s)⁻¹ * (s / circle ε x y ^ 2) := by
  refine (displacement_min hN he hp hs hu x y hd).trans ?_
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem half_moment_le (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 < s) (x : ZMod N) :
    (∑ y, ε * heat ε s x y * √(circle ε x y)) ≤ 16 * √(√s) := by
  refine (half_moment hN he hs.le x).trans ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  rw [sqrt_le_iff]
  exact ⟨by norm_num, by rw [sqrt_le_iff]; norm_num⟩

/-- The density of `exp(-s timeLapMat)` relative to per-site measure ε. -/
theorem periodicTimeHeat_of_le (hN : 2 ≤ N) (he : 0 < ε)
    (hp : 1 ≤ N * ε) (hq : (N:ℝ) * ε ≤ 4) (hc : 16 ≤ C) :
    PeriodicTimeHeat (N := N) ε (heat ε) (circle ε) C where
  hε := he
  hN := hN
  hCt := by linarith
  dist_nonneg := circle_nonneg he
  dist_self := circle_self ε
  dist_symm := circle_symm ε
  dist_le_two x y := (circle_half he x y).trans (by linarith)
  p_zero := heat_zero ε
  nonneg _ hs := heat_nonneg he hs
  symm s _ := heat_symm hN he s
  markov s _ := markov hN he s
  semi s _ t _ := semigroup hN he s t
  hasDeriv := heat_deriv ε
  diag_bound _ hs x y := (diagonal hN he hp hs x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  disp_bound _ hs hu x y hd := (displacement hN he hp hs hu x y hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
  half_moment _ hs x := (half_moment_le hN he hs x).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

theorem periodicTimeHeat (hN : 2 ≤ N) (he : 0 < ε)
    (hP : (N:ℝ) * ε ∈ Set.Icc 1 4) :
    PeriodicTimeHeat (N := N) ε (heat ε) (circle ε) 16 :=
  periodicTimeHeat_of_le hN he hP.1 hP.2 le_rfl

def periodDoublingFolding_of_le (hN : 2 ≤ N) (he : 0 < ε) (hb : b ∈ Set.Icc 1 2)
    (hbe : b = (N:ℝ) * ε) (hc : 16 ≤ C) :
    PeriodDoublingFolding (N := N) ε b (heat ε) (circle ε) (heat ε) (circle ε) C where
  hb := hb
  hb_eq := hbe
  hpt1 := periodicTimeHeat_of_le hN he (by linarith [hb.1]) (by linarith [hb.2]) hc
  hpt2 := periodicTimeHeat_of_le (by omega) he
    (by push_cast; linarith [hb.1]) (by push_cast; linarith [hb.2]) hc
  rep := rep
  rep_zero := rep_zero
  rep_inj := rep_injective
  rep_antipode_disj := rep_disjoint
  heat_fold s _ t := by simpa only [map_zero] using fold hN he s 0 t
  antipode_dist_lb t := by rw [hbe]; exact antipode_dist he t
  trans_inv1 s _ := trans_inv hN he s
  trans_inv2 s _ := trans_inv (by omega) he s

def periodDoublingFolding (hN : 2 ≤ N) (he : 0 < ε) (hb : b ∈ Set.Icc 1 2)
    (hbe : b = (N:ℝ) * ε) :
    PeriodDoublingFolding (N := N) ε b (heat ε) (circle ε) (heat ε) (circle ε) 16 :=
  periodDoublingFolding_of_le hN he hb hbe le_rfl

/-- In the paper's mesh regime, positivity of the spacing and the
minimal cycle size follow just from the period and the upper mesh bound. -/
theorem mesh_size (N : ℕ) (hb : 1 ≤ b) (hbe : b = (N:ℝ) * ε) (hs : ε ≤ 1 / 16) :
    16 ≤ N ∧ 0 < ε := by
  have hp : 0 < (N:ℝ)*ε := by linarith
  have he : 0 < ε := pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  have hn : (16:ℝ) ≤ N := by
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) N)]
  exact ⟨by exact_mod_cast hn, he⟩

/-- Specialization to the normalization in §§4–8. -/
def paperFolding (N : ℕ) [NeZero N] (hb : b ∈ Set.Icc 1 2)
    (hbe : b = (N:ℝ) * ε) (hs : ε ≤ 1 / 16) :
    PeriodDoublingFolding (N := N) ε b (heat ε) (circle ε) (heat ε) (circle ε) 16 :=
  let h := mesh_size N hb.1 hbe hs
  periodDoublingFolding (by have := h.1; omega) h.2 hb hbe

end Ordered.TimeWalk
