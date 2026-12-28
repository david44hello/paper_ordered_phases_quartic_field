-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBoundTime
public import Ordered.Proofs.LongitudeModes

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## A summable time envelope for the periodic scalar modes -/

open MeasureTheory Module

namespace Row

variable {b R P : ℝ}

private theorem cell_range (g : Grid b R) {t : ℝ} (ht : t ∈ Set.Icc 0 P) :
    Cube.cell g.e t ∈ Set.Icc 0 P :=
  ⟨mul_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ht.1 g.he.le)) g.he.le,
    (Cube.cell_bounds g.he t).2.trans ht.2⟩

theorem cell_lag (g : Grid b R) (P t u : ℝ) :
    lag P t u ≤ lag P (Cube.cell g.e t) (Cube.cell g.e u) + g.e := by
  obtain ⟨ht,ht'⟩ := Cube.cell_bounds g.he t
  obtain ⟨hu,hu'⟩ := Cube.cell_bounds g.he u
  have hd : |(t-u) - (Cube.cell g.e t - Cube.cell g.e u)| ≤ g.e :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ := (abs_sub_abs_le_abs_sub _ _).trans hd
  rw [abs_sub_comm] at hd
  have h₂ := (abs_sub_abs_le_abs_sub _ _).trans hd
  unfold lag
  rw [← min_add_add_right]
  exact le_min (by linarith [min_le_left |t-u| (P - |t-u|)])
    (by linarith [min_le_right |t-u| (P - |t-u|)])

theorem width_step (g : Grid b R) {k : ℤ} (hk : k ∈ basic g.m) :
    Cube.width k * g.e ≤ 4 * π * R := by
  have h₁ : g.e * g.m ≤ R * (2 * π) := by
    rw [← le_div_iff₀ (Nat.cast_pos.mpr g.hm), mul_div_assoc]
    exact g.aspect
  have h₂ : |(k:ℝ)| ≤ g.m := by
    rw [mem_basic] at hk
    have h' : |k| ≤ (g.m:ℤ) := by rw [abs_le]; omega
    exact_mod_cast h'
  have hm : 1 ≤ (g.m:ℝ) := by exact_mod_cast g.hm
  have hk' : Cube.width k ≤ 2 * g.m := by unfold Cube.width; linarith
  linarith [mul_le_mul_of_nonneg_right hk' g.he.le]

def factor (P R d : ℝ) := exp (d * (4 * π * R)) / d / (1 - exp (-(P*d)))

theorem factor_pos {d : ℝ} (hp : 0 < P) (hd : 0 < d) (R : ℝ) : 0 < factor P R d :=
  div_pos (div_pos (exp_pos _) hd) (sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos hp hd))))

private theorem scalar (g : Grid b R) (hP : 0 < P) {d v A : ℝ} (hd : 0 < d) {k : ℤ}
    (hk : k ∈ basic g.m) (hv : d * Cube.width k ≤ v) (hA : 2 * v ≤ A)
    {t u : ℝ} (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) :
    ‖loop v A P |Cube.cell g.e t - Cube.cell g.e u|‖ ≤
      factor P R d / Cube.width k * exp (-(d * Cube.width k * lag P t u)) := by
  let a := Cube.cell g.e t
  let c := Cube.cell g.e u
  have hw := Cube.width_pos k
  have hdv : d ≤ v := (le_mul_of_one_le_right hd.le
    (by unfold Cube.width; simp)).trans hv
  have hv' := hd.trans_le hdv
  have ha : 0 < A := by linarith
  have hq : 0 < 1 - exp (-(P*d)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP hd)))
  have hq' : 1 - exp (-(P*d)) ≤ 1 - exp (-(P*v)) := by gcongr
  have hqv := hq.trans_le hq'
  let H := exp (d * (4 * π * R)) * exp (-(d * Cube.width k * lag P t u))
  have hH : 0 < H := by unfold H; positivity
  have he (y : ℝ) (hy : lag P a c ≤ y) : exp (-(v * y)) ≤ H := by
    have h₀ := (lag_nonneg (cell_range g ht) (cell_range g hu)).trans hy
    have h₁ : lag P t u ≤ y + g.e := (cell_lag g P t u).trans (by gcongr)
    unfold H
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hv h₀,
      mul_le_mul_of_nonneg_left (width_step g hk) hd.le,
      mul_le_mul_of_nonneg_left h₁ (mul_pos hd hw).le]
  rw [loop, Real.norm_of_nonneg (by positivity)]
  refine le_trans (b := (2*H)/(2*d*Cube.width k)/(1-exp (-(P*d)))) ?_ ?_
  · apply div_le_div₀ (by positivity) _ hq hq'
    apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
    rw [two_mul]
    exact add_le_add (he _ (min_le_left _ _)) (he _ (min_le_right _ _))
  · unfold factor H
    exact le_of_eq (by ring)

theorem band (f : Band) (g : Grid b R) (hP : 0 < P) {k : ℤ} (hk : k ∈ basic g.m)
    {t u : ℝ} (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) :
    ‖loop (f.rate g k) (amplitude g.e (f.freq (wave g.m k))) P
      |Cube.cell g.e t - Cube.cell g.e u|‖ ≤
      factor P R (f.slope R) / Cube.width k *
        exp (-(f.slope R * Cube.width k * lag P t u)) := by
  have hw := f.freq_pos (wave_nonneg g.hm hk)
  exact scalar g hP (f.slope_pos g.R_pos) hk (f.rate_lower g hk)
    ((mul_le_mul_of_nonneg_left (eta_le g.he hw.le) two_pos.le).trans
      (amplitude_le g.e hw.le)) ht hu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Meridian E)

/-- Contribution of a single signed mode. In particular the Nyquist
representative is counted exactly once. -/
def term (g : Grid b R) (P t u θ : ℝ) (x y : E) (k : ℤ) :=
  if k ∈ basic g.m then cos (k * θ) * M.gridLoop g P k
    |Cube.cell g.e t - Cube.cell g.e u| x y else 0

def size (P R C : ℝ) := (finrank ℝ E : ℝ) * C * C * factor P R (M.decay R)

theorem size_nonneg (hP : 0 < P) (hR : 0 < R) (C : ℝ) : 0 ≤ size M P R C := by
  rw [size, mul_assoc _ C C, ← sq]
  exact mul_nonneg (by positivity) (factor_pos hP (M.decay_pos hR) R).le

theorem term_bound (g : Grid b R) (hP : 0 < P) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) (θ : ℝ) {x y : E} {C : ℝ}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) (k : ℤ) {L : ℝ} (hL : 0 < L) (hw : L ≤ Cube.width k) :
    ‖term M g P t u θ x y k‖ ≤
      size M P R C / L * exp (-(M.decay R * L * lag P t u)) := by
  have hd := M.decay_pos g.R_pos
  have hc := (norm_nonneg _).trans hx
  have hf := factor_pos hP hd R
  have h₀ := Cube.width_pos k
  have hlag := lag_nonneg ht hu
  have hs := size_nonneg M hP g.R_pos C
  rw [term]
  split
  next hk =>
    rw [norm_mul, Real.norm_eq_abs (cos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans ?_
    let A := factor P R (M.decay R) / Cube.width k * exp (-(M.decay R * Cube.width k * lag P t u))
    refine (M.entry_bound _ _ _ _ (B := fun _ => A)
      (fun j => band (M.band j) g hP hk ht hu)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_trans (b := (finrank ℝ E : ℝ) * (A * C * C))
    · have hA : 0 ≤ A := by unfold A; positivity
      gcongr
    unfold A
    calc
      _ = size M P R C / Cube.width k * exp (-(M.decay R * Cube.width k * lag P t u)) := by
        unfold size
        ring
      _ ≤ _ := by gcongr
  · rw [norm_zero]
    positivity

theorem sum_bound (g : Grid b R) (hP : 0 < P) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) (θ : ℝ) {x y : E} {C : ℝ}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) (S : Finset ℤ) {L : ℝ} (hL : 0 < L)
    (hw : ∀ k ∈ S, L ≤ Cube.width k) (hc : (#S:ℝ) ≤ 33*L) :
    |∑ k ∈ S, term M g P t u θ x y k| ≤
      33 * size M P R C * exp (-(M.decay R * L * lag P t u)) := by
  rw [← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum fun k hk => term_bound M g hP ht hu θ hx hy k hL (hw k hk)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hs := size_nonneg M hP g.R_pos C
  apply (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ size M P R C / L * exp (-(M.decay R * L * lag P t u)))).trans
  exact le_of_eq (by field_simp)

theorem base_bound (g : Grid b R) (hP : 0 < P) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) (θ : ℝ) {x y : E} {C : ℝ}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) :
    |M.gridCov g P 0 (Cube.cell g.e t - Cube.cell g.e u) θ x y| ≤ 33 * size M P R C := by
  have hd := M.decay_pos g.R_pos
  have hs := size_nonneg M hP g.R_pos C
  have hl := lag_nonneg ht hu
  refine (sum_bound M g hP ht hu θ hx hy (low 0) (L := 1) one_pos
    (fun _ _ => by simp [Cube.width]) (by rw [low, card_basic]; norm_num)).trans ?_
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem step_bound (g : Grid b R) (hP : 0 < P) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 P) (hu : u ∈ Set.Icc 0 P) (θ : ℝ) {x y : E} {C : ℝ}
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) (n : ℕ) :
    |M.gridCov g P (n+1) (Cube.cell g.e t - Cube.cell g.e u) θ x y -
      M.gridCov g P n (Cube.cell g.e t - Cube.cell g.e u) θ x y| ≤
      33 * size M P R C * exp (-(M.decay R * 16^n * lag P t u)) := by
  have hs : low n ⊆ low (n+1) := by
    intro k hk
    rw [mem_low] at hk ⊢
    exact hk.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.le_succ n))
  unfold Meridian.gridCov
  rw [← sum_sdiff_eq_sub hs]
  refine sum_bound M g hP ht hu θ hx hy _ (by positivity) ?_ ?_
  · intro k hk
    have hh := (mem_sdiff.mp hk).2
    rw [mem_low, not_le] at hh
    have : (16:ℝ)^n < |(k:ℝ)| := by exact_mod_cast hh
    unfold Cube.width
    linarith
  · have hh := card_le_card (sdiff_subset (s := low (n+1)) (t := low n))
    rw [low, card_basic] at hh
    have h' : (#(low (n+1) \ low n):ℝ) ≤ 2 * (16:ℝ)^(n+1) + 1 := by exact_mod_cast hh
    rw [pow_succ] at h'
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 16 by norm_num) (n := n)]

end Row

end Ordered.Longitude
