-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.Foundations
public import Ordered.Proofs.Thermal.PairBootstrap
public import Mathlib.RingTheory.PiTensorProduct

@[expose] public section
noncomputable section
namespace Ordered.Thermal

open scoped BigOperators
open MeasureTheory Filter Topology

section ProductGraphDefs

/-- Space-time site weight `ω_{(t,i)} = ε w_i` on `ZMod N × I`. -/
def prodWeight {I : Type*} (N : ℕ) (ε : ℝ) (w : I → ℝ) (x : ZMod N × I) : ℝ :=
  ε * w x.2

lemma prodWeight_pos {I : Type*} {N : ℕ} {ε : ℝ} {w : I → ℝ}
    (hε : 0 < ε) (hw : ∀ i, 0 < w i) (x : ZMod N × I) :
    0 < prodWeight N ε w x :=
  mul_pos hε (hw x.2)

theorem prodWeight_total {I : Type*} [Fintype I] (N : ℕ) [NeZero N] (ε : ℝ) (w : I → ℝ) :
    (∑ x : ZMod N × I, prodWeight N ε w x) = ((N : ℝ) * ε) * (∑ i : I, w i) := by
  unfold prodWeight
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Discrete periodic time Laplacian `-Δ_ε` matrix on `ZMod N` (`N ≥ 2`), normalized relative to `ε`:
`(matAct (timeLapMat N ε) f) t = (2 f(t) - f(t+1) - f(t-1)) / ε^2`. -/
def timeLapMat (N : ℕ) [NeZero N] (ε : ℝ) (t₁ t₂ : ZMod N) : ℝ :=
  ((if t₁ = t₂ then (2 : ℝ) else 0) -
   (if t₂ = t₁ + 1 then (1 : ℝ) else 0) -
   (if t₂ = t₁ - 1 then (1 : ℝ) else 0)) / ε ^ 2

theorem timeLapMat_is_GraphLaplacian {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε : ℝ} :
    GraphLaplacian (fun _ : ZMod N => ε) (timeLapMat N ε) := by
  have h10 : (1 : ZMod N) ≠ 0 := by
    intro h1
    have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
    have hle := Nat.le_of_dvd one_pos hdvd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂
    unfold timeLapMat
    have h0 : (if t₁ = t₂ then (2 : ℝ) else 0) = if t₂ = t₁ then 2 else 0 := by
      by_cases h : t₁ = t₂
      · have h' : t₂ = t₁ := h.symm
        split_ifs <;> first | rfl | contradiction
      · have h' : t₂ ≠ t₁ := Ne.symm h
        split_ifs <;> first | rfl | contradiction
    have h1 : (if t₂ = t₁ + 1 then (1 : ℝ) else 0) = if t₁ = t₂ - 1 then 1 else 0 := by
      by_cases h : t₂ = t₁ + 1
      · have h' : t₁ = t₂ - 1 := by rw [h, add_sub_cancel_right]
        split_ifs <;> first | rfl | contradiction
      · have h' : t₁ ≠ t₂ - 1 := fun hc => h (by rw [hc, sub_add_cancel])
        split_ifs <;> first | rfl | contradiction
    have h2 : (if t₂ = t₁ - 1 then (1 : ℝ) else 0) = if t₁ = t₂ + 1 then 1 else 0 := by
      by_cases h : t₂ = t₁ - 1
      · have h' : t₁ = t₂ + 1 := by rw [h, sub_add_cancel]
        split_ifs <;> first | rfl | contradiction
      · have h' : t₁ ≠ t₂ + 1 := fun hc => h (by rw [hc, add_sub_cancel_right])
        split_ifs <;> first | rfl | contradiction
    rw [h0, h1, h2]; ring
  · intro t₁ t₂ hne
    unfold timeLapMat
    rw [if_neg hne]
    have hpos1 : (0 : ℝ) ≤ if t₂ = t₁ + 1 then 1 else 0 := by split_ifs <;> norm_num
    have hpos2 : (0 : ℝ) ≤ if t₂ = t₁ - 1 then 1 else 0 := by split_ifs <;> norm_num
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ε)
  · intro t₁
    unfold timeLapMat
    simp only [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
    have hs : ∀ a : ZMod N, ∀ c : ℝ, (∑ t₂ : ZMod N, if t₂ = a then c else 0) = c := by
      intro a c
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; rw [if_neg hba]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hs' : (∑ t₂ : ZMod N, if t₁ = t₂ then (2 : ℝ) else 0) = 2 := by
      have : (fun t₂ : ZMod N => if t₁ = t₂ then (2 : ℝ) else 0) =
          (fun t₂ : ZMod N => if t₂ = t₁ then (2 : ℝ) else 0) := by
        ext t₂; by_cases h : t₁ = t₂
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h)]
      rw [this]; exact hs t₁ 2
    rw [hs', hs (t₁ + 1) 1, hs (t₁ - 1) 1]
    ring

/-- Product Laplacian `L = L_x - Δ_ε` on `ZMod N × I`. -/
def prodLapMat {I : Type*} [DecidableEq I] (N : ℕ) [NeZero N] (ε : ℝ)
    (L_x : I → I → ℝ) (x y : ZMod N × I) : ℝ :=
  (if x.1 = y.1 then L_x x.2 y.2 else 0) +
  (if x.2 = y.2 then timeLapMat N ε x.1 y.1 else 0)

theorem prodLapMat_is_GraphLaplacian {I : Type*} [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε : ℝ} {w : I → ℝ} {L_x : I → I → ℝ}
    (hLx : GraphLaplacian w L_x) :
    GraphLaplacian (prodWeight N ε w) (prodLapMat N ε L_x) := by
  have hLt := timeLapMat_is_GraphLaplacian (N := N) (ε := ε) hN
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold prodWeight prodLapMat
    have h1 : ε * w x.2 * (if x.1 = y.1 then L_x x.2 y.2 else 0) =
        ε * w y.2 * (if y.1 = x.1 then L_x y.2 x.2 else 0) := by
      by_cases ht : x.1 = y.1
      · rw [if_pos ht, if_pos ht.symm]
        have := hLx.symm x.2 y.2
        calc ε * w x.2 * L_x x.2 y.2 = ε * (w x.2 * L_x x.2 y.2) := by ring
          _ = ε * (w y.2 * L_x y.2 x.2) := by rw [this]
          _ = ε * w y.2 * L_x y.2 x.2 := by ring
      · rw [if_neg ht, if_neg (Ne.symm ht), mul_zero, mul_zero]
    have h2 : ε * w x.2 * (if x.2 = y.2 then timeLapMat N ε x.1 y.1 else 0) =
        ε * w y.2 * (if y.2 = x.2 then timeLapMat N ε y.1 x.1 else 0) := by
      by_cases hi : x.2 = y.2
      · rw [if_pos hi, if_pos hi.symm, hi]
        have := hLt.symm x.1 y.1
        calc ε * w y.2 * timeLapMat N ε x.1 y.1 = w y.2 * (ε * timeLapMat N ε x.1 y.1) := by ring
          _ = w y.2 * (ε * timeLapMat N ε y.1 x.1) := by rw [this]
          _ = ε * w y.2 * timeLapMat N ε y.1 x.1 := by ring
      · rw [if_neg hi, if_neg (Ne.symm hi), mul_zero, mul_zero]
    linarith
  · intro x y hxy
    unfold prodLapMat
    have h1 : (if x.1 = y.1 then L_x x.2 y.2 else 0) ≤ 0 := by
      by_cases ht : x.1 = y.1
      · rw [if_pos ht]
        have hi : x.2 ≠ y.2 := fun hi => hxy (Prod.ext ht hi)
        exact hLx.off_diag_nonpos x.2 y.2 hi
      · rw [if_neg ht]
    have h2 : (if x.2 = y.2 then timeLapMat N ε x.1 y.1 else 0) ≤ 0 := by
      by_cases hi : x.2 = y.2
      · rw [if_pos hi]
        have ht : x.1 ≠ y.1 := fun ht => hxy (Prod.ext ht hi)
        exact hLt.off_diag_nonpos x.1 y.1 ht
      · rw [if_neg hi]
    linarith
  · intro x
    unfold prodLapMat
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ t₂ : ZMod N, ∑ i₂ : I, if x.1 = t₂ then L_x x.2 i₂ else 0) = 0 := by
      rw [Finset.sum_eq_single x.1]
      · simp [hLx.row_sum_zero x.2]
      · intro t₂ _ hne; simp [if_neg (Ne.symm hne)]
      · intro hx; exact False.elim (hx (Finset.mem_univ x.1))
    have h2 : (∑ t₂ : ZMod N, ∑ i₂ : I, if x.2 = i₂ then timeLapMat N ε x.1 t₂ else 0) = 0 := by
      rw [Finset.sum_comm, Finset.sum_eq_single x.2]
      · simp [hLt.row_sum_zero x.1]
      · intro i₂ _ hne; simp [if_neg (Ne.symm hne)]
      · intro hx; exact False.elim (hx (Finset.mem_univ x.2))
    linarith

end ProductGraphDefs

/-! ### Product Heat Semigroup and Section 4.1 Free Resolvent & Period Bounds -/

/-- Hypothesis bundle for the 1D periodic lattice time heat kernel on `ZMod N` (Section 4.1):
encapsulates the 1D Fourier / random-walk dispersion bounds `C_t (1 + s^{-1/2})`,
off-diagonal displacement decay `C_t s^{-1/2} min(1, s / d^2)` for `0 < s ≤ 1`, and
half-moment `∫ p_s(t₁,t₂) d(t₁,t₂)^{1/2} dt₂ ≤ C_t s^{1/4}`. -/
structure PeriodicTimeHeat {N : ℕ} [NeZero N] (ε : ℝ)
    (p_t : ℝ → ZMod N → ZMod N → ℝ) (circDist : ZMod N → ZMod N → ℝ) (C_t : ℝ) : Prop where
  hε : 0 < ε
  hN : 2 ≤ N
  hCt : 0 < C_t
  dist_nonneg : ∀ t₁ t₂, 0 ≤ circDist t₁ t₂
  dist_self : ∀ t, circDist t t = 0
  dist_symm : ∀ t₁ t₂, circDist t₁ t₂ = circDist t₂ t₁
  dist_le_two : ∀ t₁ t₂, circDist t₁ t₂ ≤ 2
  p_zero : ∀ t₁ t₂, p_t 0 t₁ t₂ = if t₁ = t₂ then ε⁻¹ else 0
  nonneg : ∀ s ≥ 0, ∀ t₁ t₂, 0 ≤ p_t s t₁ t₂
  symm : ∀ s ≥ 0, ∀ t₁ t₂, p_t s t₁ t₂ = p_t s t₂ t₁
  markov : ∀ s ≥ 0, ∀ t₁, ∑ t₂, ε * p_t s t₁ t₂ = 1
  semi : ∀ s ≥ 0, ∀ u ≥ 0, ∀ t₁ t₂, ∑ r, ε * p_t s t₁ r * p_t u r t₂ = p_t (s + u) t₁ t₂
  hasDeriv : ∀ t₁ t₂ s, HasDerivAt (fun r => p_t r t₁ t₂)
    (- matAct (timeLapMat N ε) (fun u => p_t s u t₂) t₁) s
  diag_bound : ∀ s > 0, ∀ t₁ t₂, p_t s t₁ t₂ ≤ C_t * (1 + (Real.sqrt s)⁻¹)
  disp_bound : ∀ s, 0 < s → s ≤ 1 → ∀ t₁ t₂, 0 < circDist t₁ t₂ →
    p_t s t₁ t₂ ≤ C_t * (Real.sqrt s)⁻¹ * (s / (circDist t₁ t₂) ^ 2)
  half_moment : ∀ s > 0, ∀ t₁,
    ∑ t₂, ε * p_t s t₁ t₂ * Real.sqrt (circDist t₁ t₂) ≤ C_t * Real.sqrt (Real.sqrt s)

/-- Hypothesis bundle for the 2D spatial heat kernel on `(I, w, L_x)` satisfying `0 ≤ p_s^x ≤ C₀(1 + s⁻¹)`
(verified on latitude rings by `nash_semigroup_to_heat_bound` in Section 6). -/
structure SpatialGraphHeat {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (L_x : I → I → ℝ) (p_x : ℝ → I → I → ℝ) (C₀ : ℝ) : Prop where
  hw : ∀ i, 0 < w i
  hLx : GraphLaplacian w L_x
  hC₀ : 0 < C₀
  p_zero : ∀ i j, p_x 0 i j = if i = j then (w i)⁻¹ else 0
  nonneg : ∀ s ≥ 0, ∀ i j, 0 ≤ p_x s i j
  symm : ∀ s ≥ 0, ∀ i j, p_x s i j = p_x s j i
  markov : ∀ s ≥ 0, ∀ i, ∑ j, w j * p_x s i j = 1
  semi : ∀ s ≥ 0, ∀ u ≥ 0, ∀ i j, ∑ k, w k * p_x s i k * p_x u k j = p_x (s + u) i j
  hasDeriv : ∀ i j s, HasDerivAt (fun r => p_x r i j)
    (- matAct L_x (fun k => p_x s k j) i) s
  heat_bound : ∀ s > 0, ∀ i j, p_x s i j ≤ C₀ * (1 + s⁻¹)

/-- Product space-time heat kernel `p_s((t₁,i₁),(t₂,i₂)) = p_s^time(t₁,t₂) p_s^x(i₁,i₂)`. -/
def prodHeat {I : Type*} {N : ℕ}
    (p_t : ℝ → ZMod N → ZMod N → ℝ) (p_x : ℝ → I → I → ℝ)
    (s : ℝ) (x y : ZMod N × I) : ℝ :=
  p_t s x.1 y.1 * p_x s x.2 y.2

section ProductHeatTheorems

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : ℕ} [NeZero N]

/-- The product of a 1D periodic time heat kernel (`C_t (1 + s^{-1/2})`) and a 2D spatial heat
kernel (`C₀ (1 + s^{-1})`) forms a 3D `MarkovHeatSemigroup` with `A₀ = 4 C_t C₀`. -/
theorem prodHeat_is_MarkovHeatSemigroup
    {ε C_t C₀ : ℝ} {w : I → ℝ} {L_x : I → I → ℝ}
    {p_t : ℝ → ZMod N → ZMod N → ℝ} {circDist : ZMod N → ZMod N → ℝ}
    {p_x : ℝ → I → I → ℝ}
    (hpt : PeriodicTimeHeat ε p_t circDist C_t)
    (hpx : SpatialGraphHeat w L_x p_x C₀) :
    MarkovHeatSemigroup (prodWeight N ε w) (prodLapMat N ε L_x)
      (prodHeat p_t p_x) (4 * C_t * C₀) := by
  have hCt : 0 < C_t := hpt.hCt
  have hC₀ : 0 < C₀ := hpx.hC₀
  refine
    { hω := prodWeight_pos hpt.hε hpx.hw
      hL := prodLapMat_is_GraphLaplacian hpt.hN hpx.hLx
      hA₀ := by positivity
      p_zero := ?_
      nonneg := fun s hs x y => mul_nonneg (hpt.nonneg s hs x.1 y.1) (hpx.nonneg s hs x.2 y.2)
      symm := fun s hs x y => by unfold prodHeat; rw [hpt.symm s hs, hpx.symm s hs]
      markov := ?_
      semi := ?_
      hasDeriv := ?_
      heat_bound := ?_ }
  · intro x y
    unfold prodHeat prodWeight
    rw [hpt.p_zero, hpx.p_zero]
    by_cases ht : x.1 = y.1 <;> by_cases hi : x.2 = y.2
    · rw [if_pos ht, if_pos hi, if_pos (Prod.ext ht hi), mul_inv]
    · have hne : x ≠ y := fun h => hi (congrArg Prod.snd h)
      rw [if_pos ht, if_neg hi, if_neg hne, mul_zero]
    · have hne : x ≠ y := fun h => ht (congrArg Prod.fst h)
      rw [if_neg ht, if_pos hi, if_neg hne, zero_mul]
    · have hne : x ≠ y := fun h => ht (congrArg Prod.fst h)
      rw [if_neg ht, if_neg hi, if_neg hne, zero_mul]
  · intro s hs x
    unfold prodHeat prodWeight
    rw [Fintype.sum_prod_type]
    have : (∑ t₂ : ZMod N, ∑ i₂ : I, ε * w i₂ * (p_t s x.1 t₂ * p_x s x.2 i₂)) =
        (∑ t₂ : ZMod N, ε * p_t s x.1 t₂) * (∑ i₂ : I, w i₂ * p_x s x.2 i₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => by ring
    rw [this, hpt.markov s hs x.1, hpx.markov s hs x.2, mul_one]
  · intro s hs u hu x y
    unfold prodHeat prodWeight
    rw [Fintype.sum_prod_type]
    have : (∑ r : ZMod N, ∑ k : I,
        ε * w k * (p_t s x.1 r * p_x s x.2 k) * (p_t u r y.1 * p_x u k y.2)) =
        (∑ r : ZMod N, ε * p_t s x.1 r * p_t u r y.1) *
        (∑ k : I, w k * p_x s x.2 k * p_x u k y.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hpt.semi s hs u hu x.1 y.1, hpx.semi s hs u hu x.2 y.2]
  · intro x y s
    unfold prodHeat
    have hd := (hpt.hasDeriv x.1 y.1 s).mul (hpx.hasDeriv x.2 y.2 s)
    refine hd.congr_deriv ?_
    unfold matAct prodLapMat
    rw [Fintype.sum_prod_type]
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ t₂ : ZMod N, ∑ i₂ : I,
        (if x.1 = t₂ then L_x x.2 i₂ else 0) * (p_t s t₂ y.1 * p_x s i₂ y.2)) =
        p_t s x.1 y.1 * (∑ i₂ : I, L_x x.2 i₂ * p_x s i₂ y.2) := by
      rw [Finset.sum_eq_single x.1]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => by ring
      · intro t₂ _ hne; simp [if_neg (Ne.symm hne)]
      · intro hx; exact False.elim (hx (Finset.mem_univ x.1))
    have h2 : (∑ t₂ : ZMod N, ∑ i₂ : I,
        (if x.2 = i₂ then timeLapMat N ε x.1 t₂ else 0) * (p_t s t₂ y.1 * p_x s i₂ y.2)) =
        (∑ t₂ : ZMod N, timeLapMat N ε x.1 t₂ * p_t s t₂ y.1) * p_x s x.2 y.2 := by
      rw [Finset.sum_comm, Finset.sum_eq_single x.2]
      · simp only [↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t₂ _ => by ring
      · intro i₂ _ hne; simp [if_neg (Ne.symm hne)]
      · intro hx; exact False.elim (hx (Finset.mem_univ x.2))
    rw [h1, h2]; ring
  · intro s hs x y
    unfold prodHeat
    have hbt := hpt.diag_bound s hs x.1 y.1
    have hbx := hpx.heat_bound s hs x.2 y.2
    have hprod : p_t s x.1 y.1 * p_x s x.2 y.2 ≤
        (C_t * C₀) * ((1 + (Real.sqrt s)⁻¹) * (1 + s⁻¹)) := by
      calc p_t s x.1 y.1 * p_x s x.2 y.2
          ≤ (C_t * (1 + (Real.sqrt s)⁻¹)) * (C₀ * (1 + s⁻¹)) :=
            mul_le_mul hbt hbx (hpx.nonneg s hs.le x.2 y.2) (by positivity)
        _ = (C_t * C₀) * ((1 + (Real.sqrt s)⁻¹) * (1 + s⁻¹)) := by ring
    refine hprod.trans ?_
    have hCtC₀ : 0 < C_t * C₀ := mul_pos hpt.hCt hpx.hC₀
    have hr32 : 0 ≤ s ^ (- (3 : ℝ) / 2) := Real.rpow_nonneg hs.le _
    by_cases hs1 : 1 ≤ s
    · have h1 : (Real.sqrt s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hs1)
      have h2 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
      have h4 : (1 + (Real.sqrt s)⁻¹) * (1 + s⁻¹) ≤ 4 * (1 + s ^ (- (3 : ℝ) / 2)) := by
        nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg s), inv_nonneg.mpr hs.le]
      nlinarith
    · have hs1' : s < 1 := lt_of_not_ge hs1
      have h1 : 1 ≤ (Real.sqrt s)⁻¹ :=
        one_le_inv₀ (Real.sqrt_pos.mpr hs) |>.mpr (Real.sqrt_le_one.mpr hs1'.le)
      have h2 : 1 ≤ s⁻¹ := one_le_inv₀ hs |>.mpr hs1'.le
      have heq32 : (Real.sqrt s)⁻¹ * s⁻¹ = s ^ (- (3 : ℝ) / 2) := by
        rw [rpow_neg_three_halves_eq hs, mul_comm, mul_inv]
      have h4 : (1 + (Real.sqrt s)⁻¹) * (1 + s⁻¹) ≤ 4 * (1 + s ^ (- (3 : ℝ) / 2)) := by
        calc (1 + (Real.sqrt s)⁻¹) * (1 + s⁻¹)
            ≤ (2 * (Real.sqrt s)⁻¹) * (2 * s⁻¹) :=
              mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          _ = 4 * ((Real.sqrt s)⁻¹ * s⁻¹) := by ring
          _ = 4 * s ^ (- (3 : ℝ) / 2) := by rw [heq32]
          _ ≤ 4 * (1 + s ^ (- (3 : ℝ) / 2)) := by linarith
      nlinarith

/-- Section 4.1 off-diagonal free resolvent bound (`(4.3 / fr:free)`):
for circular time distance `d = circDist x.1 y.1 > 0` and `v ≥ 1`,
`C_{P,v}(x,y) ≤ (26 C_t C₀) / d`. -/
theorem fr_free_off_diag
    {ε C_t C₀ v : ℝ} {w : I → ℝ} {L_x : I → I → ℝ}
    {p_t : ℝ → ZMod N → ZMod N → ℝ} {circDist : ZMod N → ZMod N → ℝ}
    {p_x : ℝ → I → I → ℝ}
    (hpt : PeriodicTimeHeat ε p_t circDist C_t)
    (hpx : SpatialGraphHeat w L_x p_x C₀)
    (hv : 1 ≤ v) {x y : ZMod N × I} (hd : 0 < circDist x.1 y.1) :
    freeResolvent (prodHeat p_t p_x) v x y ≤ (26 * C_t * C₀) / circDist x.1 y.1 := by
  have hCt : 0 < C_t := hpt.hCt
  have hC₀ : 0 < C₀ := hpx.hC₀
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hp := prodHeat_is_MarkovHeatSemigroup hpt hpx
  let d := circDist x.1 y.1
  have hd2 : d ≤ 2 := hpt.dist_le_two x.1 y.1
  let s₀ := (d / 2) ^ 2
  have hs₀_pos : 0 < s₀ := sq_pos_of_pos (half_pos hd)
  have hs₀_le1 : s₀ ≤ 1 := by
    dsimp [s₀]; have : d / 2 ≤ 1 := by linarith
    nlinarith [half_pos hd]
  let f : ℝ → ℝ := fun s => Real.exp (-v * s) * prodHeat p_t p_x s x y
  have hf_int : IntegrableOn f (Set.Ioi 0) := hp.integrableOn_exp_p hv0 x y le_rfl
  -- Split (0, ∞) = (0, s₀] ∪ (s₀, ∞)
  have hunion : Set.Ioc (0 : ℝ) s₀ ∪ Set.Ioi s₀ = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi hs₀_pos.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s₀) (Set.Ioi s₀) := Set.Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn f (Set.Ioc 0 s₀) := hf_int.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn f (Set.Ioi s₀) := hp.integrableOn_exp_p hv0 x y hs₀_pos.le
  unfold freeResolvent
  change ∫ s in Set.Ioi (0 : ℝ), f s ≤ (26 * C_t * C₀) / d
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  -- Piece 1: On (0, s₀] ⊆ (0, 1], f(s) ≤ (2 C_t C₀ / d^2) * (√s)⁻¹
  have hpiece1 : ∫ s in Set.Ioc (0 : ℝ) s₀, f s ≤ (2 * C_t * C₀) / d := by
    have hderiv1 : ∀ s ∈ Set.Ioo (0 : ℝ) s₀,
        HasDerivAt (fun u => 2 * Real.sqrt u) ((Real.sqrt s)⁻¹) s := by
      intro s hs
      have h1 := (Real.hasDerivAt_sqrt hs.1.ne').const_mul 2
      convert h1 using 1
      field_simp [(Real.sqrt_pos.mpr hs.1).ne']
    have hcont1 : ContinuousOn (fun u => 2 * Real.sqrt u) (Set.Icc 0 s₀) :=
      (continuous_const.mul Real.continuous_sqrt).continuousOn
    have hmaj_base : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Set.Ioc 0 s₀) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hcont1 hderiv1
        (fun s _ => inv_nonneg.mpr (Real.sqrt_nonneg s))
    have hval_base : ∫ s in Set.Ioc (0 : ℝ) s₀, (Real.sqrt s)⁻¹ = d := by
      rw [← intervalIntegral.integral_of_le hs₀_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₀_pos.le hcont1 hderiv1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_pos.le).mpr hmaj_base)]
      dsimp [s₀]
      rw [Real.sqrt_sq (half_pos hd).le, Real.sqrt_zero]
      ring
    have hpt1 : ∀ s ∈ Set.Ioc (0 : ℝ) s₀,
        f s ≤ ((2 * C_t * C₀) / d ^ 2) * (Real.sqrt s)⁻¹ := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hs1 : s ≤ 1 := hs.2.trans hs₀_le1
      have hbt := hpt.disp_bound s hs.1 hs1 x.1 y.1 hd
      have hbx := hpx.heat_bound s hs.1 x.2 y.2
      have hsinv : 1 + s⁻¹ ≤ 2 * s⁻¹ := by
        have : 1 ≤ s⁻¹ := one_le_inv₀ hs.1 |>.mpr hs1
        linarith
      have hbx' : p_x s x.2 y.2 ≤ 2 * C₀ * s⁻¹ := by
        calc p_x s x.2 y.2 ≤ C₀ * (1 + s⁻¹) := hbx
          _ ≤ C₀ * (2 * s⁻¹) := mul_le_mul_of_nonneg_left hsinv hpx.hC₀.le
          _ = 2 * C₀ * s⁻¹ := by ring
      have hexp1 : Real.exp (-v * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      dsimp [f, prodHeat]
      calc Real.exp (-v * s) * (p_t s x.1 y.1 * p_x s x.2 y.2)
          ≤ 1 * ((C_t * (Real.sqrt s)⁻¹ * (s / d ^ 2)) * (2 * C₀ * s⁻¹)) := by
            refine mul_le_mul hexp1 ?_
              (mul_nonneg (hpt.nonneg s hs.1.le _ _) (hpx.nonneg s hs.1.le _ _)) zero_le_one
            exact mul_le_mul hbt hbx' (hpx.nonneg s hs.1.le _ _) (by dsimp [d]; positivity)
        _ = ((2 * C_t * C₀) / d ^ 2) * (Real.sqrt s)⁻¹ * (s * s⁻¹) := by ring
        _ = ((2 * C_t * C₀) / d ^ 2) * (Real.sqrt s)⁻¹ := by
            rw [mul_inv_cancel₀ hs.1.ne', mul_one]
    calc ∫ s in Set.Ioc (0 : ℝ) s₀, f s
        ≤ ∫ s in Set.Ioc (0 : ℝ) s₀, ((2 * C_t * C₀) / d ^ 2) * (Real.sqrt s)⁻¹ :=
          setIntegral_mono_on hint1 (hmaj_base.const_mul _) measurableSet_Ioc hpt1
      _ = ((2 * C_t * C₀) / d ^ 2) * d := by rw [integral_const_mul, hval_base]
      _ = (2 * C_t * C₀) / d := by field_simp [hd.ne']
  -- Piece 2: On (s₀, ∞), tailResolvent bound gives ≤ 4 C_t C₀ (1/v + 2 / √s₀) ≤ 24 C_t C₀ / d
  have hpiece2 : ∫ s in Set.Ioi s₀, f s ≤ (24 * C_t * C₀) / d := by
    have htb := tailResolvent_le_heat hp hv hs₀_pos x y
    have hsq_s₀ : (Real.sqrt s₀)⁻¹ = 2 / d := by
      dsimp [s₀, d]
      have hd_ne : circDist x.1 y.1 ≠ 0 := hd.ne'
      rw [Real.sqrt_sq (half_pos hd).le]
      field_simp [hd_ne]
    have h1v : 1 / v ≤ 2 / d := by
      have h1 : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv0.le
      have h2 : 1 ≤ 2 / d := (one_le_div hd).mpr hd2
      exact h1.trans h2
    calc ∫ s in Set.Ioi s₀, f s
        = tailResolvent (prodHeat p_t p_x) v s₀ x y := rfl
      _ ≤ (4 * C_t * C₀) * (1 / v + 2 * (Real.sqrt s₀)⁻¹) := htb
      _ ≤ (4 * C_t * C₀) * (2 / d + 2 * (2 / d)) := by
          rw [hsq_s₀]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (24 * C_t * C₀) / d := by ring
  calc (∫ s in Set.Ioc (0 : ℝ) s₀, f s) + (∫ s in Set.Ioi s₀, f s)
      ≤ (2 * C_t * C₀) / d + (24 * C_t * C₀) / d := add_le_add hpiece1 hpiece2
    _ = (26 * C_t * C₀) / d := by ring

/-- Section 4.1 weighted time-displacement cube bound (`(4.4 / fr:jump)`):
`sup_x ∫ C_{P,v}(x,y)^3 d(x,y)^{1/2} dy ≤ C_jump` uniformly for `v ≥ 1`. -/
theorem fr_jump_time_half
    {ε C_t C₀ v : ℝ} {w : I → ℝ} {L_x : I → I → ℝ}
    {p_t : ℝ → ZMod N → ZMod N → ℝ} {circDist : ZMod N → ZMod N → ℝ}
    {p_x : ℝ → I → I → ℝ}
    (hpt : PeriodicTimeHeat ε p_t circDist C_t)
    (hpx : SpatialGraphHeat w L_x p_x C₀)
    (hv : 1 ≤ v) (x : ZMod N × I) :
    ∑ y : ZMod N × I, prodWeight N ε w y *
      (freeResolvent (prodHeat p_t p_x) v x y) ^ 3 * Real.sqrt (circDist x.1 y.1) ≤
      3024 * C_t ^ 3 * C₀ ^ 2 := by
  have hCt : 0 < C_t := hpt.hCt
  have hC₀ : 0 < C₀ := hpx.hC₀
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hp := prodHeat_is_MarkovHeatSemigroup hpt hpx
  let A₀ := 4 * C_t * C₀
  -- Use hm_cube_bound for y ≠ x; for y = x, circDist x.1 x.1 = 0!
  let K_s : ℝ → (ZMod N × I) → ℝ := fun s y =>
    if x = y then 0 else
      Real.exp (-v * s) * (1 + s⁻¹) * prodHeat p_t p_x s x y
  have hK_int : ∀ y, IntegrableOn (fun s => K_s s y) (Set.Ioi 0) := by
    intro y; dsimp [K_s]
    by_cases hxy : x = y
    · subst hxy; simp
    · simpa [hxy] using (hm_cube_bound hp hv hxy).1
  have hle_int : (∑ y : ZMod N × I, prodWeight N ε w y *
      (freeResolvent (prodHeat p_t p_x) v x y) ^ 3 * Real.sqrt (circDist x.1 y.1)) ≤
      27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ),
        ∑ y : ZMod N × I, (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) * K_s s y := by
    rw [setIntegral_finset_sum_fn _ fun y _ => (hK_int y).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [integral_const_mul]
    by_cases hxy : x = y
    · subst hxy
      simp [hpt.dist_self]
    · have hc := (hm_cube_bound hp hv hxy).2
      dsimp [K_s]; simp only [hxy, ↓reduceIte]
      have hw0 : 0 ≤ prodWeight N ε w y * Real.sqrt (circDist x.1 y.1) :=
        mul_nonneg (prodWeight_pos hpt.hε hpx.hw y).le (Real.sqrt_nonneg _)
      calc prodWeight N ε w y * (freeResolvent (prodHeat p_t p_x) v x y) ^ 3 *
            Real.sqrt (circDist x.1 y.1)
          = (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) *
              (freeResolvent (prodHeat p_t p_x) v x y) ^ 3 := by ring
        _ ≤ (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) *
              (27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ),
                Real.exp (-v * s) * (1 + s⁻¹) * prodHeat p_t p_x s x y) :=
            mul_le_mul_of_nonneg_left hc hw0
        _ = 27 * A₀ ^ 2 * ((prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) *
              ∫ s in Set.Ioi (0 : ℝ),
                Real.exp (-v * s) * (1 + s⁻¹) * prodHeat p_t p_x s x y) := by ring
  refine hle_int.trans ?_
  -- Pointwise bound on the sum over y for s > 0: ≤ C_t * e^{-vs} (1 + s⁻¹) s^(1/4)
  have hsum_pt : ∀ s > 0,
      (∑ y : ZMod N × I, (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) * K_s s y) ≤
        C_t * (Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4))) := by
    intro s hs
    have hle_full : (∑ y : ZMod N × I, (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) * K_s s y) ≤
        Real.exp (-v * s) * (1 + s⁻¹) *
          ∑ y : ZMod N × I, prodWeight N ε w y * prodHeat p_t p_x s x y *
            Real.sqrt (circDist x.1 y.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      dsimp [K_s]
      by_cases hxy : x = y
      · subst hxy
        simp [hpt.dist_self]
      · rw [if_neg hxy]; ring_nf; rfl
    have hfac : (∑ y : ZMod N × I, prodWeight N ε w y * prodHeat p_t p_x s x y *
        Real.sqrt (circDist x.1 y.1)) =
        (∑ t₂ : ZMod N, ε * p_t s x.1 t₂ * Real.sqrt (circDist x.1 t₂)) *
        (∑ i₂ : I, w i₂ * p_x s x.2 i₂) := by
      unfold prodWeight prodHeat
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ => by ring
    rw [hfac, hpx.markov s hs.le x.2, mul_one] at hle_full
    have hhm := hpt.half_moment s hs x.1
    have hs14 : Real.sqrt (Real.sqrt s) = s ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; norm_num
    have hsplit : (1 + s⁻¹) * s ^ ((1 : ℝ) / 4) = s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4) := by
      rw [add_mul, one_mul]; congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; norm_num
    refine hle_full.trans ?_
    calc Real.exp (-v * s) * (1 + s⁻¹) *
          (∑ t₂ : ZMod N, ε * p_t s x.1 t₂ * Real.sqrt (circDist x.1 t₂))
        ≤ Real.exp (-v * s) * (1 + s⁻¹) * (C_t * s ^ ((1 : ℝ) / 4)) := by
          rw [← hs14]
          exact mul_le_mul_of_nonneg_left hhm
            (mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (inv_nonneg.mpr hs.le)))
      _ = C_t * (Real.exp (-v * s) * ((1 + s⁻¹) * s ^ ((1 : ℝ) / 4))) := by ring
      _ = C_t * (Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4))) := by rw [hsplit]
  -- Bound ∫_{(0, ∞)} e^{-vs} (s^(1/4) + s^(-3/4)) ds ≤ 7 (splitting at s = 1)
  have hint_14 : IntegrableOn
      (fun s : ℝ => Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4))) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4))) ≤ 7 := by
    have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => (4 : ℝ) / 5 * u ^ ((5 : ℝ) / 4) + 4 * u ^ ((1 : ℝ) / 4))
          (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) s := by
      intro s hs
      have h1 := ((hasDerivAt_id s).rpow_const (p := (5 : ℝ) / 4) (Or.inl hs.1.ne')).const_mul ((4 : ℝ) / 5)
      have h2 := ((hasDerivAt_id s).rpow_const (p := (1 : ℝ) / 4) (Or.inl hs.1.ne')).const_mul 4
      convert h1.add h2 using 1
      · ext u; simp
      · have ha1 : (5 : ℝ) / 4 - 1 = (1 : ℝ) / 4 := by norm_num
        have ha2 : (1 : ℝ) / 4 - 1 = - (3 : ℝ) / 4 := by norm_num
        dsimp; rw [ha1, ha2]; ring
    have hc1 : ContinuousOn (fun u : ℝ => (4 : ℝ) / 5 * u ^ ((5 : ℝ) / 4) + 4 * u ^ ((1 : ℝ) / 4))
        (Set.Icc 0 1) :=
      ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).add
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).continuousOn
    have hmaj1 : IntegrableOn (fun s : ℝ => s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) (Set.Ioc 0 1) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hc1 hd1
        (fun s hs => add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hs.1.le _))
    have hval1_maj : ∫ s in Set.Ioc (0 : ℝ) 1, (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) ≤ 5 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc1 hd1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hmaj1)]
      rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.one_rpow, Real.one_rpow]
      norm_num
    have hmeas : ∀ S : Set ℝ, AEStronglyMeasurable
        (fun s : ℝ => Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)))
        (volume.restrict S) := fun _ =>
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        ((measurable_id.pow_const _).add (measurable_id.pow_const _))).aestronglyMeasurable
    have hint1 : IntegrableOn
        (fun s : ℝ => Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)))
        (Set.Ioc 0 1) := by
      refine Integrable.mono' hmaj1 (hmeas _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hp0 : 0 ≤ s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4) :=
        add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hs.1.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
      exact mul_le_of_le_one_left hp0 (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have hval1 : ∫ s in Set.Ioc (0 : ℝ) 1,
        Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) ≤ 5 :=
      (setIntegral_mono_on hint1 hmaj1 measurableSet_Ioc fun s hs =>
        mul_le_of_le_one_left (add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hs.1.le _))
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans hval1_maj
    -- On (1, ∞): s^(1/4) ≤ s, s^(-3/4) ≤ 1; even simpler: e^{-vs} (s + 1) ≤ e^{-v s / 2} * ...
    -- Directly: s^(1/4) ≤ s, and e^{-(v/2) s} * (s + 1) ≤ (4/v) * ... or use FTC on - (s + 1/v + 1) e^{-vs} / v!
    have hd2 : ∀ s ∈ Set.Ici (1 : ℝ),
        HasDerivAt (fun u => - ((u + 1 + 1 / v) / v) * Real.exp (-v * u))
          ((s + 1) * Real.exp (-v * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun u => - ((u + 1 + 1 / v) / v)) (- (1 / v)) s := by
        have := (((hasDerivAt_id s).add_const 1).add_const (1 / v)).div_const v |>.neg
        convert this using 1
        · ext u; simp
      have h2 : HasDerivAt (fun u => Real.exp (-v * u)) (-v * Real.exp (-v * s)) s := by
        have hd : HasDerivAt (fun u => -v * u) (-v) s := by
          simpa using (hasDerivAt_id s).const_mul (-v)
        convert hd.exp using 1
        ring
      convert h1.mul h2 using 1
      field_simp [hv0.ne']; ring
    have ht2 : Tendsto (fun u => - ((u + 1 + 1 / v) / v) * Real.exp (-v * u)) atTop (𝓝 0) := by
      have hv2 : 0 < v / 2 := half_pos hv0
      refine squeeze_zero_norm' ?_
        (by rw [show (0 : ℝ) = ((2 / v + 2) / v) * 0 by ring]; exact tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop hv2))
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := zero_lt_one.trans_le hu
      have hexp_split : Real.exp (-v * u) = Real.exp (-(v / 2) * u) * Real.exp (-(v / 2) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hu_exp : u * Real.exp (-(v / 2) * u) ≤ 2 / v := by
        have h1 : (v / 2) * u ≤ Real.exp ((v / 2) * u) :=
          (le_add_of_nonneg_left zero_le_one).trans
            (by simpa [add_comm] using Real.add_one_le_exp ((v / 2) * u))
        have h2 : (v / 2) * u * Real.exp (-(v / 2) * u) ≤ 1 := by
          calc (v / 2) * u * Real.exp (-(v / 2) * u)
              ≤ Real.exp ((v / 2) * u) * Real.exp (-(v / 2) * u) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        rw [le_div_iff₀ hv0]
        linarith
      have h1_exp : (1 + 1 / v) * Real.exp (-(v / 2) * u) ≤ 2 := by
        have h1v : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv0.le
        have he1 : Real.exp (-(v / 2) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [Real.exp_pos (-(v / 2) * u)]
      rw [neg_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le), hexp_split]
      calc (u + 1 + 1 / v) / v * (Real.exp (-(v / 2) * u) * Real.exp (-(v / 2) * u))
          = ((u * Real.exp (-(v / 2) * u) + (1 + 1 / v) * Real.exp (-(v / 2) * u)) / v) *
              Real.exp (-(v / 2) * u) := by ring
        _ ≤ ((2 / v + 2) / v) * Real.exp (-(v / 2) * u) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact div_le_div_of_nonneg_right (by linarith) hv0.le
    have hmaj2 := integrableOn_Ioi_deriv_of_nonneg' hd2
      (fun s hs => mul_nonneg (by linarith [hs.out]) (Real.exp_pos _).le) ht2
    have hftc2 := integral_Ioi_of_hasDerivAt_of_nonneg' hd2
      (fun s hs => mul_nonneg (by linarith [hs.out]) (Real.exp_pos _).le) ht2
    have hpt2 : ∀ s ∈ Set.Ioi (1 : ℝ),
        Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) ≤
          (s + 1) * Real.exp (-v * s) := by
      intro s hs
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Real.exp_pos _).le
      · calc s ^ ((1 : ℝ) / 4) ≤ s ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hs.out.le (by norm_num)
          _ = s := Real.rpow_one s
      · exact Real.rpow_le_one_of_one_le_of_nonpos hs.out.le (by norm_num)
    have hint2 : IntegrableOn
        (fun s : ℝ => Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)))
        (Set.Ioi 1) := by
      refine Integrable.mono' hmaj2 (hmeas _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := zero_lt_one.trans hs.out
      have hp0 : 0 ≤ s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4) :=
        add_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs0.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp0)]
      exact hpt2 s hs
    have hval2 : ∫ s in Set.Ioi (1 : ℝ),
        Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) ≤ 2 := by
      refine (setIntegral_mono_on hint2 hmaj2 measurableSet_Ioi hpt2).trans ?_
      rw [hftc2]
      have hexp_v : Real.exp (-v * 1) ≤ (1 : ℝ) / 2 := by
        -- e^{-v} ≤ e^{-1} = (e^1)⁻¹ ≤ 2⁻¹ since e ≥ 1 + 1 = 2!
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1; linarith
        have heinv : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ zero_lt_two he2
        exact (Real.exp_le_exp.mpr (by linarith)).trans heinv
      have h1v : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv0.le
      have h3v : (1 + 1 + 1 / v) / v ≤ 3 := by
        have : 1 + 1 + 1 / v ≤ 3 * v := by linarith
        exact (div_le_iff₀ hv0).mpr this
      nlinarith [Real.exp_pos (-v * 1)]
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi_same
    refine ⟨by rw [← hunion]; exact hint1.union hint2, ?_⟩
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    linarith
  have hint_sum : IntegrableOn
      (fun s => ∑ y : ZMod N × I, (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) * K_s s y)
      (Set.Ioi 0) :=
    integrableOn_finset_sum_fn _ fun y _ => (hK_int y).const_mul _
  calc 27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ),
        ∑ y : ZMod N × I, (prodWeight N ε w y * Real.sqrt (circDist x.1 y.1)) * K_s s y
      ≤ 27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ),
          C_t * (Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint_sum (hint_14.1.const_mul C_t) measurableSet_Ioi fun s hs =>
            hsum_pt s hs)
          (by dsimp [A₀]; positivity)
    _ = 27 * A₀ ^ 2 * C_t *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) := by
        rw [integral_const_mul]; ring
    _ ≤ 27 * A₀ ^ 2 * C_t * 7 :=
        mul_le_mul_of_nonneg_left hint_14.2 (by dsimp [A₀]; positivity)
    _ = 3024 * C_t ^ 3 * C₀ ^ 2 := by dsimp [A₀]; ring

/-! ### Free Resolvent Mass Variation and Period Comparison (`(4.5 / fr:common)`) -/

/-- Uniform bound on the change of `freeResolvent` between two masses `1 ≤ v ≤ v'`:
`0 ≤ C_v(x,y) - C_{v'}(x,y) ≤ A₀ (1 + 4 √v')`. -/
theorem freeResolvent_mass_diff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ω : Ω → ℝ} {L : Ω → Ω → ℝ} {p : ℝ → Ω → Ω → ℝ} {A₀ : ℝ}
    (hp : MarkovHeatSemigroup ω L p A₀)
    {v v' : ℝ} (hv : 1 ≤ v) (hvv' : v ≤ v') (x y : Ω) :
    0 ≤ freeResolvent p v x y - freeResolvent p v' x y ∧
    freeResolvent p v x y - freeResolvent p v' x y ≤ A₀ * (1 + 4 * Real.sqrt v') := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hv'0 : 0 < v' := hv0.trans_le hvv'
  have hsub : freeResolvent p v x y - freeResolvent p v' x y =
      ∫ s in Set.Ioi (0 : ℝ), (Real.exp (-v * s) - Real.exp (-v' * s)) * p s x y := by
    unfold freeResolvent
    rw [← integral_sub (hp.integrableOn_exp_p hv0 x y le_rfl)
      (hp.integrableOn_exp_p hv'0 x y le_rfl)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
  rw [hsub]
  have hnonneg_fn : ∀ s > 0, 0 ≤ (Real.exp (-v * s) - Real.exp (-v' * s)) * p s x y := by
    intro s hs
    refine mul_nonneg (sub_nonneg.mpr ?_) (hp.nonneg s hs.le x y)
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun s hs => hnonneg_fn s hs, ?_⟩
  -- Split at s₁ = (v')⁻¹ > 0
  let s₁ := (v')⁻¹
  have hs₁_pos : 0 < s₁ := inv_pos.mpr hv'0
  let g : ℝ → ℝ := fun s => (Real.exp (-v * s) - Real.exp (-v' * s)) * p s x y
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (hp.integrableOn_exp_p hv0 x y le_rfl).sub (hp.integrableOn_exp_p hv'0 x y le_rfl) |>.congr_fun
      (fun s _ => by dsimp [g]; ring) measurableSet_Ioi
  have hunion : Set.Ioc (0 : ℝ) s₁ ∪ Set.Ioi s₁ = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hs₁_pos.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s₁) (Set.Ioi s₁) := Set.Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn g (Set.Ioc 0 s₁) := hg_int.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn g (Set.Ioi s₁) := hg_int.mono_set (Set.Ioi_subset_Ioi hs₁_pos.le)
  -- Separate the "+ 1" and "+ s^{-3/2}" contributions or bound g(s) ≤ A₀ (e^{-vs} + ...)
  -- Cleanest: g(s) ≤ A₀ e^{-vs} + A₀ v' s^{-1/2} on (0, s₁], and g(s) ≤ A₀ e^{-vs} + A₀ s^{-3/2} on (s₁, ∞)!
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  -- On (0, s₁]: e^{-vs} - e^{-v's} ≤ 1 - e^{-v's} ≤ v' s
  have h1_bound : ∫ s in Set.Ioc (0 : ℝ) s₁, g s ≤
      (∫ s in Set.Ioc (0 : ℝ) s₁, A₀ * Real.exp (-v * s)) + 2 * A₀ * Real.sqrt v' := by
    have hd_sq : ∀ s ∈ Set.Ioo (0 : ℝ) s₁,
        HasDerivAt (fun u => 2 * Real.sqrt u) ((Real.sqrt s)⁻¹) s := by
      intro s hs
      have hd := (Real.hasDerivAt_sqrt hs.1.ne').const_mul 2
      convert hd using 1; field_simp [(Real.sqrt_pos.mpr hs.1).ne']
    have hc_sq : ContinuousOn (fun u => 2 * Real.sqrt u) (Set.Icc 0 s₁) :=
      (continuous_const.mul Real.continuous_sqrt).continuousOn
    have hmaj_sq : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Set.Ioc 0 s₁) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hc_sq hd_sq
        (fun s _ => inv_nonneg.mpr (Real.sqrt_nonneg s))
    have hval_sq : ∫ s in Set.Ioc (0 : ℝ) s₁, (Real.sqrt s)⁻¹ = 2 * (Real.sqrt v')⁻¹ := by
      rw [← intervalIntegral.integral_of_le hs₁_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₁_pos.le hc_sq hd_sq
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁_pos.le).mpr hmaj_sq)]
      dsimp [s₁]; simp [Real.sqrt_inv]
    have hint_exp1 : IntegrableOn (fun s => A₀ * Real.exp (-v * s)) (Set.Ioc 0 s₁) :=
      ((integrableOn_exp_neg_mul_Ioi hv0 0).mono_set Set.Ioc_subset_Ioi_self).const_mul A₀
    have hpt1 : ∀ s ∈ Set.Ioc (0 : ℝ) s₁,
        g s ≤ A₀ * Real.exp (-v * s) + (A₀ * v') * (Real.sqrt s)⁻¹ := by
      intro s hs
      dsimp [g]
      have hb := hp.heat_bound s hs.1 x y
      have hdiff1 : Real.exp (-v * s) - Real.exp (-v' * s) ≤ Real.exp (-v * s) :=
        sub_le_self _ (Real.exp_pos _).le
      have hdiff2 : Real.exp (-v * s) - Real.exp (-v' * s) ≤ v' * s := by
        have he1 : Real.exp (-v * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have he2 : 1 - v' * s ≤ Real.exp (-v' * s) := by
          have := Real.add_one_le_exp (-v' * s); linarith
        linarith
      have hdiff0 : 0 ≤ Real.exp (-v * s) - Real.exp (-v' * s) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hs.1]))
      have hs_canc : (v' * s) * s ^ (- (3 : ℝ) / 2) = v' * (Real.sqrt s)⁻¹ := by
        rw [rpow_neg_three_halves_eq hs.1]
        field_simp [hs.1.ne', (Real.sqrt_pos.mpr hs.1).ne']
      calc (Real.exp (-v * s) - Real.exp (-v' * s)) * p s x y
          ≤ (Real.exp (-v * s) - Real.exp (-v' * s)) * (A₀ * (1 + s ^ (- (3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hb hdiff0
        _ = A₀ * (Real.exp (-v * s) - Real.exp (-v' * s)) +
              A₀ * ((Real.exp (-v * s) - Real.exp (-v' * s)) * s ^ (- (3 : ℝ) / 2)) := by ring
        _ ≤ A₀ * Real.exp (-v * s) + A₀ * ((v' * s) * s ^ (- (3 : ℝ) / 2)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hdiff1 hp.hA₀.le)
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiff2 (Real.rpow_nonneg hs.1.le _)) hp.hA₀.le)
        _ = A₀ * Real.exp (-v * s) + (A₀ * v') * (Real.sqrt s)⁻¹ := by rw [hs_canc]; ring
    calc ∫ s in Set.Ioc (0 : ℝ) s₁, g s
        ≤ ∫ s in Set.Ioc (0 : ℝ) s₁, (A₀ * Real.exp (-v * s) + (A₀ * v') * (Real.sqrt s)⁻¹) :=
          setIntegral_mono_on hint1 (hint_exp1.add (hmaj_sq.const_mul _)) measurableSet_Ioc hpt1
      _ = (∫ s in Set.Ioc (0 : ℝ) s₁, A₀ * Real.exp (-v * s)) +
            (A₀ * v') * (2 * (Real.sqrt v')⁻¹) := by
          rw [integral_add hint_exp1 (hmaj_sq.const_mul _),
            integral_const_mul (A₀ * v') (fun s : ℝ => (Real.sqrt s)⁻¹), hval_sq]
      _ = (∫ s in Set.Ioc (0 : ℝ) s₁, A₀ * Real.exp (-v * s)) + 2 * A₀ * Real.sqrt v' := by
          congr 1
          have hv'_eq : v' = Real.sqrt v' * Real.sqrt v' := (Real.mul_self_sqrt hv'0.le).symm
          have hsq' : 0 < Real.sqrt v' := Real.sqrt_pos.mpr hv'0
          nth_rw 1 [hv'_eq]
          field_simp [hsq'.ne']
  -- On (s₁, ∞): g(s) ≤ A₀ e^{-vs} + A₀ s^{-3/2}
  have h2_bound : ∫ s in Set.Ioi s₁, g s ≤
      (∫ s in Set.Ioi s₁, A₀ * Real.exp (-v * s)) + 2 * A₀ * Real.sqrt v' := by
    have hint_exp2 : IntegrableOn (fun s => A₀ * Real.exp (-v * s)) (Set.Ioi s₁) :=
      (integrableOn_exp_neg_mul_Ioi hv0 s₁).const_mul A₀
    have hint_r32 := integrableOn_rpow_neg_three_halves_Ioi hs₁_pos
    have hpt2 : ∀ s ∈ Set.Ioi s₁, g s ≤ A₀ * Real.exp (-v * s) + A₀ * s ^ (- (3 : ℝ) / 2) := by
      intro s hs
      have hs0 : 0 < s := hs₁_pos.trans hs.out
      dsimp [g]
      have hb := hp.heat_bound s hs0 x y
      have hdiff1 : Real.exp (-v * s) - Real.exp (-v' * s) ≤ Real.exp (-v * s) :=
        sub_le_self _ (Real.exp_pos _).le
      have hdiff_le1 : Real.exp (-v * s) - Real.exp (-v' * s) ≤ 1 :=
        hdiff1.trans (Real.exp_le_one_iff.mpr (by nlinarith))
      have hdiff0 : 0 ≤ Real.exp (-v * s) - Real.exp (-v' * s) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      calc (Real.exp (-v * s) - Real.exp (-v' * s)) * p s x y
          ≤ (Real.exp (-v * s) - Real.exp (-v' * s)) * (A₀ * (1 + s ^ (- (3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hb hdiff0
        _ = A₀ * (Real.exp (-v * s) - Real.exp (-v' * s)) +
              A₀ * ((Real.exp (-v * s) - Real.exp (-v' * s)) * s ^ (- (3 : ℝ) / 2)) := by ring
        _ ≤ A₀ * Real.exp (-v * s) + A₀ * (1 * s ^ (- (3 : ℝ) / 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hdiff1 hp.hA₀.le)
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiff_le1 (Real.rpow_nonneg hs0.le _)) hp.hA₀.le)
        _ = A₀ * Real.exp (-v * s) + A₀ * s ^ (- (3 : ℝ) / 2) := by ring
    calc ∫ s in Set.Ioi s₁, g s
        ≤ ∫ s in Set.Ioi s₁, (A₀ * Real.exp (-v * s) + A₀ * s ^ (- (3 : ℝ) / 2)) :=
          setIntegral_mono_on hint2 (hint_exp2.add (hint_r32.const_mul A₀)) measurableSet_Ioi hpt2
      _ = (∫ s in Set.Ioi s₁, A₀ * Real.exp (-v * s)) +
            A₀ * (2 * (Real.sqrt s₁)⁻¹) := by
          rw [integral_add hint_exp2 (hint_r32.const_mul A₀),
            integral_const_mul A₀ (fun s : ℝ => s ^ (- (3 : ℝ) / 2)),
            integral_rpow_neg_three_halves_Ioi hs₁_pos]
      _ = (∫ s in Set.Ioi s₁, A₀ * Real.exp (-v * s)) + 2 * A₀ * Real.sqrt v' := by
          dsimp [s₁]; rw [Real.sqrt_inv, inv_inv]; ring
  -- Combine the two pieces of ∫ A₀ e^{-v s} = A₀ / v ≤ A₀
  have hexp_sum : (∫ s in Set.Ioc (0 : ℝ) s₁, A₀ * Real.exp (-v * s)) +
      (∫ s in Set.Ioi s₁, A₀ * Real.exp (-v * s)) ≤ A₀ := by
    rw [← setIntegral_union hdisj measurableSet_Ioi
      (((integrableOn_exp_neg_mul_Ioi hv0 0).mono_set Set.Ioc_subset_Ioi_self).const_mul A₀)
      ((integrableOn_exp_neg_mul_Ioi hv0 s₁).const_mul A₀),
      hunion, integral_const_mul, integral_exp_neg_mul_Ioi hv0 0]
    simp only [mul_zero, Real.exp_zero]
    have : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv0.le
    nlinarith [hp.hA₀]
  linarith

/-- Reference bare mass `r_{P,v}` of equation `(4.1 / fr:bare)` (with `d_x = 0` and time-independent `λ_i`). -/
def prodRefBareMass (N : ℕ) [NeZero N] (ε : ℝ) (w lam : I → ℝ)
    (p_t : ℝ → ZMod N → ZMod N → ℝ) (p_x : ℝ → I → I → ℝ)
    (v : ℝ) (x : ZMod N × I) : ℝ :=
  refBareMass (prodWeight N ε w) (freeResolvent (prodHeat p_t p_x) v) v
    (fun z => lam z.2) (fun _ => 0) x

/-- Period-doubling folding structure between period `b = N ε` (`ZMod N`) and `2b = 2N ε` (`ZMod (2 * N)`),
representing projection of the time walk from the double circle onto the base circle (Section 4.1). -/
structure PeriodDoublingFolding {N : ℕ} [NeZero N] (ε b : ℝ)
    (p_t1 : ℝ → ZMod N → ZMod N → ℝ) (d1 : ZMod N → ZMod N → ℝ)
    (p_t2 : ℝ → ZMod (2 * N) → ZMod (2 * N) → ℝ) (d2 : ZMod (2 * N) → ZMod (2 * N) → ℝ)
    (C_t : ℝ) where
  hb : 1 ≤ b ∧ b ≤ 2
  hb_eq : b = (N : ℝ) * ε
  hpt1 : PeriodicTimeHeat ε p_t1 d1 C_t
  hpt2 : PeriodicTimeHeat ε p_t2 d2 C_t
  /-- Representative lift `rep : ZMod N → ZMod (2 * N)` into `[-b/2, b/2)`, with `rep 0 = 0`,
  covering `ZMod (2 * N)` disjointly with its antipodal shift `rep t + (N : ZMod (2 * N))`. -/
  rep : ZMod N → ZMod (2 * N)
  rep_zero : rep 0 = 0
  rep_inj : Function.Injective rep
  rep_antipode_disj : ∀ t₁ t₂, rep t₁ ≠ rep t₂ + (N : ZMod (2 * N))
  /-- Folding of the time heat kernel onto `ZMod N`. -/
  heat_fold : ∀ s ≥ 0, ∀ t : ZMod N,
    p_t1 s 0 t = p_t2 s 0 (rep t) + p_t2 s 0 (rep t + (N : ZMod (2 * N)))
  /-- Circular distance from `0` to any shifted representative `rep t + N` in period `2b` is `≥ b / 2`. -/
  antipode_dist_lb : ∀ t : ZMod N, b / 2 ≤ d2 0 (rep t + (N : ZMod (2 * N)))
  /-- Time-translation invariance on both circles (`p_t s t₁ t₂ = p_t s 0 (t₂ - t₁)`). -/
  trans_inv1 : ∀ s ≥ 0, ∀ t₁ t₂ : ZMod N, p_t1 s t₁ t₂ = p_t1 s 0 (t₂ - t₁)
  trans_inv2 : ∀ s ≥ 0, ∀ t₁ t₂ : ZMod (2 * N), p_t2 s t₁ t₂ = p_t2 s 0 (t₂ - t₁)

lemma PeriodDoublingFolding.sum_split {N : ℕ} [NeZero N] {ε b C_t : ℝ}
    {p_t1 : ℝ → ZMod N → ZMod N → ℝ} {d1 : ZMod N → ZMod N → ℝ}
    {p_t2 : ℝ → ZMod (2 * N) → ZMod (2 * N) → ℝ} {d2 : ZMod (2 * N) → ZMod (2 * N) → ℝ}
    (hf : PeriodDoublingFolding ε b p_t1 d1 p_t2 d2 C_t)
    (g : ZMod (2 * N) → ℝ) :
    (∑ u : ZMod (2 * N), g u) =
      (∑ t : ZMod N, g (hf.rep t)) + (∑ t : ZMod N, g (hf.rep t + (N : ZMod (2 * N)))) := by
  let S1 : Finset (ZMod (2 * N)) := Finset.univ.image hf.rep
  let S2 : Finset (ZMod (2 * N)) := Finset.univ.image (fun t => hf.rep t + (N : ZMod (2 * N)))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨t₂, _, h2⟩ := Finset.mem_image.mp hu2
    exact hf.rep_antipode_disj t₁ t₂ h2.symm
  have hcard1 : S1.card = N := by
    rw [Finset.card_image_of_injective _ hf.rep_inj, Finset.card_univ, ZMod.card]
  have hinj2 : Function.Injective (fun t => hf.rep t + (N : ZMod (2 * N))) :=
    fun t₁ t₂ h => hf.rep_inj (add_right_cancel h)
  have hcard2 : S2.card = N := by
    rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, ZMod.card]
  have huniv : S1 ∪ S2 = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, ZMod.card]
    omega
  rw [← huniv, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => hf.rep_inj h),
    Finset.sum_image (fun _ _ _ _ h => hinj2 h)]

/-- **Section 4.1 Period Comparison & Mass Shift Theorem (`(4.5 / fr:common)`)**:
1. Both `r_{b,v}` and `r_{2b,v}` are independent of the time coordinate.
2. Free resolvent folding: `C_{b,v}((0,i),(t,j)) = C_{2b,v}((0,i),(rep t, j)) + C_{2b,v}((0,i),(rep t + N, j))`,
   and diagonal comparison `|C_{b,v}((t,i),(t,i)) - C_{2b,v}((u,i),(u,i))| ≤ 52 C_t C₀`.
3. Equal-`v` reference bare mass period comparison:
   `|r_{b,v}((t,i)) - r_{2b,v}((u,i))| ≤ C_per` uniformly in `v ≥ 1`, `b ∈ [1,2]`, `ε`, and `(I, w)`.
4. Reference mass variation `(4.5 / fr:common)`: for `v ≥ v₀ ≥ 1`,
   `|(r_{b,v}((t,i)) - r_{b,v₀}((t,i))) - (v - v₀)| ≤ C_com (1 + √v)` and likewise for `r_{2b,v}`. -/
theorem fr_period_and_mass_comparison
    {ε b C_t C₀ lam_max : ℝ} {w lam : I → ℝ} {L_x : I → I → ℝ}
    {p_t1 : ℝ → ZMod N → ZMod N → ℝ} {d1 : ZMod N → ZMod N → ℝ}
    {p_t2 : ℝ → ZMod (2 * N) → ZMod (2 * N) → ℝ} {d2 : ZMod (2 * N) → ZMod (2 * N) → ℝ}
    {p_x : ℝ → I → I → ℝ}
    [NeZero (2 * N)]
    (hf : PeriodDoublingFolding ε b p_t1 d1 p_t2 d2 C_t)
    (hpx : SpatialGraphHeat w L_x p_x C₀)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam_max : ∀ i, lam i ≤ lam_max) (hlam_pos : 0 ≤ lam_max) :
    let C_diag_per := 52 * C_t * C₀
    let C_per := 12 * lam_max * C_diag_per +
                 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀))
    let A₀ := 4 * C_t * C₀
    let C_com := C_per + 12 * lam_max * (5 * A₀) +
                 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))
    (∀ v ≥ 1, ∀ (t : ZMod N) (u : ZMod (2 * N)) (i : I),
      prodRefBareMass N ε w lam p_t1 p_x v (t, i) =
        prodRefBareMass N ε w lam p_t1 p_x v (0, i) ∧
      prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) =
        prodRefBareMass (2 * N) ε w lam p_t2 p_x v (0, i) ∧
      |freeResolvent (prodHeat p_t1 p_x) v (t, i) (t, i) -
       freeResolvent (prodHeat p_t2 p_x) v (u, i) (u, i)| ≤ C_diag_per ∧
      |prodRefBareMass N ε w lam p_t1 p_x v (t, i) -
       prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i)| ≤ C_per) ∧
    (∀ v₀ ≥ 1, ∀ v ≥ v₀, ∀ (t : ZMod N) (u : ZMod (2 * N)) (i : I),
      |(prodRefBareMass N ε w lam p_t1 p_x v (t, i) -
        prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀)| ≤
          C_com * (1 + Real.sqrt v) ∧
      |(prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) -
        prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀)| ≤
          C_com * (1 + Real.sqrt v)) := by
  intro C_diag_per C_per A₀ C_com
  have hCt : 0 < C_t := hf.hpt1.hCt
  have hC₀ : 0 < C₀ := hpx.hC₀
  have hp1 := prodHeat_is_MarkovHeatSemigroup hf.hpt1 hpx
  have hp2 := prodHeat_is_MarkovHeatSemigroup hf.hpt2 hpx
  -- Time-translation invariance of freeResolvent and prodRefBareMass on both periods
  have hC1_ti : ∀ v (t₁ t₂ : ZMod N) (i j : I),
      freeResolvent (prodHeat p_t1 p_x) v (t₁, i) (t₂, j) =
      freeResolvent (prodHeat p_t1 p_x) v (0, i) (t₂ - t₁, j) := by
    intro v t₁ t₂ i j; unfold freeResolvent prodHeat
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hf.trans_inv1 s hs.out.le t₁ t₂, hf.trans_inv1 s hs.out.le 0 (t₂ - t₁), sub_zero]
  have hC2_ti : ∀ v (u₁ u₂ : ZMod (2 * N)) (i j : I),
      freeResolvent (prodHeat p_t2 p_x) v (u₁, i) (u₂, j) =
      freeResolvent (prodHeat p_t2 p_x) v (0, i) (u₂ - u₁, j) := by
    intro v u₁ u₂ i j; unfold freeResolvent prodHeat
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hf.trans_inv2 s hs.out.le u₁ u₂, hf.trans_inv2 s hs.out.le 0 (u₂ - u₁), sub_zero]
  have hr1_ti : ∀ v (t : ZMod N) (i : I),
      prodRefBareMass N ε w lam p_t1 p_x v (t, i) =
      prodRefBareMass N ε w lam p_t1 p_x v (0, i) := by
    intro v t i; unfold prodRefBareMass refBareMass prodWeight
    dsimp
    have hd : freeResolvent (prodHeat p_t1 p_x) v (t, i) (t, i) =
        freeResolvent (prodHeat p_t1 p_x) v (0, i) (0, i) := by
      rw [hC1_ti, sub_self]
    rw [hd]
    congr 3
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    -- Reindex t₂ ↦ t₂ - t on ZMod N
    refine Finset.sum_bij (fun t₂ _ => t₂ - t) (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => sub_left_injective h)
      (fun b _ => ⟨b + t, Finset.mem_univ _, add_sub_cancel_right b t⟩) ?_
    intro t₂ _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hC1_ti v t t₂ i j]
  have hr2_ti : ∀ v (u : ZMod (2 * N)) (i : I),
      prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) =
      prodRefBareMass (2 * N) ε w lam p_t2 p_x v (0, i) := by
    intro v u i; unfold prodRefBareMass refBareMass prodWeight
    dsimp
    have hd : freeResolvent (prodHeat p_t2 p_x) v (u, i) (u, i) =
        freeResolvent (prodHeat p_t2 p_x) v (0, i) (0, i) := by
      rw [hC2_ti, sub_self]
    rw [hd]
    congr 3
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_bij (fun u₂ _ => u₂ - u) (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => sub_left_injective h)
      (fun b _ => ⟨b + u, Finset.mem_univ _, add_sub_cancel_right b u⟩) ?_
    intro u₂ _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hC2_ti v u u₂ i j]
  -- Resolvent folding identity and antipode bound
  have hfold_res : ∀ v > 0, ∀ (t : ZMod N) (i j : I),
      freeResolvent (prodHeat p_t1 p_x) v (0, i) (t, j) =
      freeResolvent (prodHeat p_t2 p_x) v (0, i) (hf.rep t, j) +
      freeResolvent (prodHeat p_t2 p_x) v (0, i) (hf.rep t + (N : ZMod (2 * N)), j) := by
    intro v hv0 t i j
    unfold freeResolvent
    rw [← integral_add (hp2.integrableOn_exp_p hv0 (0, i) (hf.rep t, j) le_rfl)
      (hp2.integrableOn_exp_p hv0 (0, i) (hf.rep t + (N : ZMod (2 * N)), j) le_rfl)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    unfold prodHeat; dsimp
    rw [hf.heat_fold s hs.out.le t]; ring
  have hantipode_le : ∀ v ≥ 1, ∀ (t : ZMod N) (i j : I),
      freeResolvent (prodHeat p_t2 p_x) v (0, i) (hf.rep t + (N : ZMod (2 * N)), j) ≤
      C_diag_per := by
    intro v hv t i j
    have hd_lb : (1 : ℝ) / 2 ≤ d2 0 (hf.rep t + (N : ZMod (2 * N))) := by
      have := hf.antipode_dist_lb t; linarith [hf.hb.1]
    have hd_pos : 0 < d2 0 (hf.rep t + (N : ZMod (2 * N))) := by linarith
    have hfree := fr_free_off_diag hf.hpt2 hpx hv (x := (0, i))
      (y := (hf.rep t + (N : ZMod (2 * N)), j)) hd_pos
    dsimp at hfree
    refine hfree.trans ?_
    dsimp [C_diag_per]
    rw [div_le_iff₀ hd_pos]
    have : 26 * C_t * C₀ = (52 * C_t * C₀) * ((1 : ℝ) / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hd_lb (by positivity)
  have hpart1 : ∀ v ≥ 1, ∀ (t : ZMod N) (u : ZMod (2 * N)) (i : I),
      prodRefBareMass N ε w lam p_t1 p_x v (t, i) =
        prodRefBareMass N ε w lam p_t1 p_x v (0, i) ∧
      prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) =
        prodRefBareMass (2 * N) ε w lam p_t2 p_x v (0, i) ∧
      |freeResolvent (prodHeat p_t1 p_x) v (t, i) (t, i) -
       freeResolvent (prodHeat p_t2 p_x) v (u, i) (u, i)| ≤ C_diag_per ∧
      |prodRefBareMass N ε w lam p_t1 p_x v (t, i) -
       prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i)| ≤ C_per := by
    intro v hv t u i
    have hv0 : 0 < v := zero_lt_one.trans_le hv
    have hdiag_diff : |freeResolvent (prodHeat p_t1 p_x) v (t, i) (t, i) -
        freeResolvent (prodHeat p_t2 p_x) v (u, i) (u, i)| ≤ C_diag_per := by
      rw [hC1_ti v t t i i, sub_self, hC2_ti v u u i i, sub_self]
      have hf0 := hfold_res v hv0 0 i i
      rw [hf.rep_zero, zero_add] at hf0
      have hsub : freeResolvent (prodHeat p_t1 p_x) v (0, i) (0, i) -
          freeResolvent (prodHeat p_t2 p_x) v (0, i) (0, i) =
          freeResolvent (prodHeat p_t2 p_x) v (0, i) ((N : ZMod (2 * N)), i) := by linarith
      rw [hsub, abs_of_nonneg (freeResolvent_nonneg hp2 _ _)]
      simpa [hf.rep_zero] using hantipode_le v hv 0 i i
    refine ⟨hr1_ti v t i, hr2_ti v u i, hdiag_diff, ?_⟩
    rw [hr1_ti v t i, hr2_ti v u i]
    -- Compare r_{b,v}(0,i) - r_{2b,v}(0,i)
    unfold prodRefBareMass refBareMass
    dsimp
    -- Cube integral difference via PeriodDoublingFolding.sum_split and (a+c)^3 - a^3 - c^3 = 3 a c (a + c)
    let C1 := freeResolvent (prodHeat p_t1 p_x) v
    let C2 := freeResolvent (prodHeat p_t2 p_x) v
    have hcube_diff : |(∑ z : ZMod N × I, prodWeight N ε w z * lam z.2 * (C1 (0, i) z) ^ 3) -
        (∑ z : ZMod (2 * N) × I, prodWeight (2 * N) ε w z * lam z.2 * (C2 (0, i) z) ^ 3)| ≤
        lam_max * (3 * (2 * C_diag_per) * (42 * C_t * C₀)) := by
      have hsplit2 : (∑ z : ZMod (2 * N) × I, prodWeight (2 * N) ε w z * lam z.2 * (C2 (0, i) z) ^ 3) =
          ∑ t₂ : ZMod N, ∑ j : I, ε * w j * lam j *
            ((C2 (0, i) (hf.rep t₂, j)) ^ 3 + (C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3) := by
        unfold prodWeight
        rw [Fintype.sum_prod_type, hf.sum_split (fun u₂ => ∑ j : I, ε * w j * lam j * (C2 (0, i) (u₂, j)) ^ 3),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsplit1 : (∑ z : ZMod N × I, prodWeight N ε w z * lam z.2 * (C1 (0, i) z) ^ 3) =
          ∑ t₂ : ZMod N, ∑ j : I, ε * w j * lam j *
            (C2 (0, i) (hf.rep t₂, j) + C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3 := by
        unfold prodWeight
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp [C1, C2]
        rw [hfold_res v hv0 t₂ i j]
      rw [hsplit1, hsplit2, ← Finset.sum_sub_distrib]
      have hnonneg_diff : 0 ≤ ∑ t₂ : ZMod N,
          ((∑ j : I, ε * w j * lam j *
            (C2 (0, i) (hf.rep t₂, j) + C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3) -
           (∑ j : I, ε * w j * lam j *
            ((C2 (0, i) (hf.rep t₂, j)) ^ 3 + (C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3))) := by
        refine Finset.sum_nonneg fun t₂ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun j _ => ?_
        have ha0 : 0 ≤ C2 (0, i) (hf.rep t₂, j) := freeResolvent_nonneg hp2 _ _
        have hc0 : 0 ≤ C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j) := freeResolvent_nonneg hp2 _ _
        have h3 : (C2 (0, i) (hf.rep t₂, j) + C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3 -
            ((C2 (0, i) (hf.rep t₂, j)) ^ 3 + (C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3) =
            3 * C2 (0, i) (hf.rep t₂, j) * C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j) *
              (C2 (0, i) (hf.rep t₂, j) + C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) := by ring
        have hw0 : 0 ≤ ε * w j * lam j :=
          mul_nonneg (mul_nonneg hf.hpt1.hε.le (hpx.hw j).le) (hlam0 j)
        calc 0 ≤ (ε * w j * lam j) *
              (3 * C2 (0, i) (hf.rep t₂, j) * C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j) *
                (C2 (0, i) (hf.rep t₂, j) + C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j))) := by
              positivity
          _ = _ := by rw [← h3]; ring
      rw [abs_of_nonneg hnonneg_diff]
      -- Pointwise: 3 a c (a + c) ≤ 3 * C_diag_per * (3/2 * (a^2 + c^2)) ≤ 3 * (2 C_diag_per) * (a^2 + c^2)
      have hle_L2 : (∑ t₂ : ZMod N,
          ((∑ j : I, ε * w j * lam j *
            (C2 (0, i) (hf.rep t₂, j) + C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3) -
           (∑ j : I, ε * w j * lam j *
            ((C2 (0, i) (hf.rep t₂, j)) ^ 3 + (C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 3)))) ≤
          lam_max * (3 * (2 * C_diag_per)) *
            wL2Sq (prodWeight (2 * N) ε w) (C2 (0, i)) := by
        have hL2_split : wL2Sq (prodWeight (2 * N) ε w) (C2 (0, i)) =
            ∑ t₂ : ZMod N, ∑ j : I, ε * w j *
              ((C2 (0, i) (hf.rep t₂, j)) ^ 2 + (C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)) ^ 2) := by
          unfold wL2Sq prodWeight
          rw [Fintype.sum_prod_type, hf.sum_split (fun u₂ => ∑ j : I, ε * w j * (C2 (0, i) (u₂, j)) ^ 2),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hL2_split, Finset.mul_sum]
        refine Finset.sum_le_sum fun t₂ _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        let a := C2 (0, i) (hf.rep t₂, j)
        let c := C2 (0, i) (hf.rep t₂ + (N : ZMod (2 * N)), j)
        have ha0 : 0 ≤ a := freeResolvent_nonneg hp2 _ _
        have hc0 : 0 ≤ c := freeResolvent_nonneg hp2 _ _
        have hcle : c ≤ C_diag_per := hantipode_le v hv t₂ i j
        have halg : 3 * a * c * (a + c) ≤ 3 * (2 * C_diag_per) * (a ^ 2 + c ^ 2) := by
          have h1 : a * (a + c) ≤ 2 * (a ^ 2 + c ^ 2) := by
            nlinarith [sq_nonneg (a - c), sq_nonneg a, sq_nonneg c]
          calc 3 * a * c * (a + c) = 3 * c * (a * (a + c)) := by ring
            _ ≤ 3 * C_diag_per * (2 * (a ^ 2 + c ^ 2)) := by
                refine mul_le_mul (by linarith) h1 (by positivity) (by dsimp [C_diag_per]; positivity)
            _ = 3 * (2 * C_diag_per) * (a ^ 2 + c ^ 2) := by ring
        have hw0 : 0 ≤ ε * w j := mul_nonneg hf.hpt1.hε.le (hpx.hw j).le
        calc ε * w j * lam j * (a + c) ^ 3 - ε * w j * lam j * (a ^ 3 + c ^ 3)
            = (ε * w j * lam j) * (3 * a * c * (a + c)) := by ring
          _ ≤ (ε * w j * lam_max) * (3 * (2 * C_diag_per) * (a ^ 2 + c ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max j) hw0) halg
                (by positivity) (by positivity)
          _ = lam_max * (3 * (2 * C_diag_per)) * (ε * w j * (a ^ 2 + c ^ 2)) := by ring
      have hL2_2 : wL2Sq (prodWeight (2 * N) ε w) (C2 (0, i)) ≤ 28 * C_t * C₀ := by
        have := freeResolvent_row_L2 hp2 hv (0, i)
        have hinv1 : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv)
        have hCtC0 : 0 < C_t * C₀ := mul_pos hCt hC₀
        dsimp [C2] at *
        nlinarith
      refine hle_L2.trans ?_
      have : 28 * C_t * C₀ ≤ 42 * C_t * C₀ := by nlinarith [hf.hpt1.hCt, hpx.hC₀]
      calc lam_max * (3 * (2 * C_diag_per)) * wL2Sq (prodWeight (2 * N) ε w) (C2 (0, i))
          ≤ lam_max * (3 * (2 * C_diag_per)) * (42 * C_t * C₀) :=
            mul_le_mul_of_nonneg_left (hL2_2.trans this) (by dsimp [C_diag_per]; positivity)
        _ = lam_max * (3 * (2 * C_diag_per) * (42 * C_t * C₀)) := by ring
    have hdiag0 : |C1 (0, i) (0, i) - C2 (0, i) (0, i)| ≤ C_diag_per := by
      have := hdiag_diff
      rw [hC1_ti v t t i i, sub_self, hC2_ti v u u i i, sub_self] at this
      exact this
    have hexpr : (v - 12 * lam i * C1 (0, i) (0, i) +
        96 * lam i * (∑ z, prodWeight N ε w z * lam z.2 * (C1 (0, i) z) ^ 3) + 0) -
      (v - 12 * lam i * C2 (0, i) (0, i) +
        96 * lam i * (∑ z, prodWeight (2 * N) ε w z * lam z.2 * (C2 (0, i) z) ^ 3) + 0) =
      - 12 * lam i * (C1 (0, i) (0, i) - C2 (0, i) (0, i)) +
      96 * lam i * ((∑ z, prodWeight N ε w z * lam z.2 * (C1 (0, i) z) ^ 3) -
        (∑ z, prodWeight (2 * N) ε w z * lam z.2 * (C2 (0, i) z) ^ 3)) := by ring
    rw [hexpr]
    refine (abs_add_le _ _).trans ?_
    have hT1 : |-12 * lam i * (C1 (0, i) (0, i) - C2 (0, i) (0, i))| ≤
        12 * lam_max * C_diag_per := by
      have h12 : |(-12 : ℝ)| = 12 := by norm_num
      rw [abs_mul, abs_mul, h12, abs_of_nonneg (hlam0 i)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max i) (by norm_num)) hdiag0
        (abs_nonneg _) (by positivity)
    have hT2 : |96 * lam i * ((∑ z, prodWeight N ε w z * lam z.2 * (C1 (0, i) z) ^ 3) -
        (∑ z, prodWeight (2 * N) ε w z * lam z.2 * (C2 (0, i) z) ^ 3))| ≤
        96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 i)]
      calc 96 * lam i * |(∑ z, prodWeight N ε w z * lam z.2 * (C1 (0, i) z) ^ 3) -
            (∑ z, prodWeight (2 * N) ε w z * lam z.2 * (C2 (0, i) z) ^ 3)|
          ≤ (96 * lam_max) * (lam_max * (3 * (2 * C_diag_per) * (42 * C_t * C₀))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max i) (by norm_num)) hcube_diff
              (abs_nonneg _) (by positivity)
        _ = 96 * lam_max ^ 2 * (3 * (2 * C_diag_per) * (42 * C_t * C₀)) := by ring
    dsimp [C_per]; linarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: Mass variation (4.5 / fr:common) on period b, then transfer to 2b via Part 1
  intro v₀ hv₀ v hvv₀ t u i
  have hv1 : 1 ≤ v := hv₀.trans hvv₀
  have hmass_b : |(prodRefBareMass N ε w lam p_t1 p_x v (t, i) -
      prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀)| ≤
      (12 * lam_max * (5 * A₀) + 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀))) *
        (1 + Real.sqrt v) := by
    let Cv := freeResolvent (prodHeat p_t1 p_x) v
    let Cv₀ := freeResolvent (prodHeat p_t1 p_x) v₀
    have hmd : ∀ x y, 0 ≤ Cv₀ x y - Cv x y ∧ Cv₀ x y - Cv x y ≤ 5 * A₀ * (1 + Real.sqrt v) := by
      intro x y
      have h := freeResolvent_mass_diff hp1 hv₀ hvv₀ x y
      refine ⟨h.1, h.2.trans ?_⟩
      have : A₀ * (1 + 4 * Real.sqrt v) ≤ 5 * A₀ * (1 + Real.sqrt v) := by
        dsimp [A₀]; nlinarith [hf.hpt1.hCt, hpx.hC₀, Real.sqrt_nonneg v]
      exact this
    unfold prodRefBareMass refBareMass
    dsimp
    have hexpr : ((v - 12 * lam i * Cv (t, i) (t, i) +
        96 * lam i * (∑ z, prodWeight N ε w z * lam z.2 * (Cv (t, i) z) ^ 3) + 0) -
      (v₀ - 12 * lam i * Cv₀ (t, i) (t, i) +
        96 * lam i * (∑ z, prodWeight N ε w z * lam z.2 * (Cv₀ (t, i) z) ^ 3) + 0)) - (v - v₀) =
      12 * lam i * (Cv₀ (t, i) (t, i) - Cv (t, i) (t, i)) -
      96 * lam i * ((∑ z, prodWeight N ε w z * lam z.2 * (Cv₀ (t, i) z) ^ 3) -
        (∑ z, prodWeight N ε w z * lam z.2 * (Cv (t, i) z) ^ 3)) := by ring
    rw [hexpr]
    refine (abs_sub _ _).trans ?_
    have hT1 : |12 * lam i * (Cv₀ (t, i) (t, i) - Cv (t, i) (t, i))| ≤
        12 * lam_max * (5 * A₀) * (1 + Real.sqrt v) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 i),
        abs_of_nonneg (hmd (t, i) (t, i)).1]
      calc 12 * lam i * (Cv₀ (t, i) (t, i) - Cv (t, i) (t, i))
          ≤ (12 * lam_max) * (5 * A₀ * (1 + Real.sqrt v)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max i) (by norm_num))
              (hmd (t, i) (t, i)).2 (hmd (t, i) (t, i)).1 (by positivity)
        _ = 12 * lam_max * (5 * A₀) * (1 + Real.sqrt v) := by ring
    have hT2 : |96 * lam i * ((∑ z, prodWeight N ε w z * lam z.2 * (Cv₀ (t, i) z) ^ 3) -
        (∑ z, prodWeight N ε w z * lam z.2 * (Cv (t, i) z) ^ 3))| ≤
        96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀)) * (1 + Real.sqrt v) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 i),
        ← Finset.sum_sub_distrib]
      have hsum0 : 0 ≤ ∑ z : ZMod N × I,
          (prodWeight N ε w z * lam z.2 * (Cv₀ (t, i) z) ^ 3 -
           prodWeight N ε w z * lam z.2 * (Cv (t, i) z) ^ 3) := by
        refine Finset.sum_nonneg fun z _ => ?_
        have hle : Cv (t, i) z ≤ Cv₀ (t, i) z := sub_nonneg.mp (hmd (t, i) z).1
        have hc3 : (Cv (t, i) z) ^ 3 ≤ (Cv₀ (t, i) z) ^ 3 :=
          pow_le_pow_left₀ (freeResolvent_nonneg hp1 _ _) hle 3
        have hw0 : 0 ≤ prodWeight N ε w z * lam z.2 :=
          mul_nonneg (prodWeight_pos hf.hpt1.hε hpx.hw z).le (hlam0 z.2)
        nlinarith
      rw [abs_of_nonneg hsum0]
      have hsum_le : (∑ z : ZMod N × I,
          (prodWeight N ε w z * lam z.2 * (Cv₀ (t, i) z) ^ 3 -
           prodWeight N ε w z * lam z.2 * (Cv (t, i) z) ^ 3)) ≤
          lam_max * (3 * (5 * A₀ * (1 + Real.sqrt v))) *
            (wL2Sq (prodWeight N ε w) (Cv₀ (t, i)) + wL2Sq (prodWeight N ε w) (Cv (t, i))) := by
        unfold wL2Sq
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        let a := Cv₀ (t, i) z
        let c := Cv (t, i) z
        have ha0 : 0 ≤ a := freeResolvent_nonneg hp1 _ _
        have hc0 : 0 ≤ c := freeResolvent_nonneg hp1 _ _
        have had : a - c ≤ 5 * A₀ * (1 + Real.sqrt v) := (hmd (t, i) z).2
        have had0 : 0 ≤ a - c := (hmd (t, i) z).1
        have hcub : a ^ 3 - c ^ 3 ≤ 3 * (5 * A₀ * (1 + Real.sqrt v)) * (a ^ 2 + c ^ 2) := by
          have h1 : a ^ 2 + a * c + c ^ 2 ≤ 3 * (a ^ 2 + c ^ 2) := by
            nlinarith [sq_nonneg (a - c), sq_nonneg a, sq_nonneg c]
          calc a ^ 3 - c ^ 3 = (a - c) * (a ^ 2 + a * c + c ^ 2) := by ring
            _ ≤ (5 * A₀ * (1 + Real.sqrt v)) * (3 * (a ^ 2 + c ^ 2)) :=
                mul_le_mul had h1 (by positivity) (by dsimp [A₀]; positivity)
            _ = 3 * (5 * A₀ * (1 + Real.sqrt v)) * (a ^ 2 + c ^ 2) := by ring
        have hw0 : 0 ≤ prodWeight N ε w z := (prodWeight_pos hf.hpt1.hε hpx.hw z).le
        calc prodWeight N ε w z * lam z.2 * a ^ 3 - prodWeight N ε w z * lam z.2 * c ^ 3
            = (prodWeight N ε w z * lam z.2) * (a ^ 3 - c ^ 3) := by ring
          _ ≤ (prodWeight N ε w z * lam_max) *
                (3 * (5 * A₀ * (1 + Real.sqrt v)) * (a ^ 2 + c ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max z.2) hw0) hcub
                (by linarith [pow_le_pow_left₀ hc0 (sub_nonneg.mp had0) 3]) (by positivity)
          _ = lam_max * (3 * (5 * A₀ * (1 + Real.sqrt v))) *
                (prodWeight N ε w z * a ^ 2 + prodWeight N ε w z * c ^ 2) := by ring
      have hL2_sum : wL2Sq (prodWeight N ε w) (Cv₀ (t, i)) +
          wL2Sq (prodWeight N ε w) (Cv (t, i)) ≤ 14 * A₀ := by
        have h1 := freeResolvent_row_L2 hp1 hv₀ (t, i)
        have h2 := freeResolvent_row_L2 hp1 hv1 (t, i)
        have hi1 : (Real.sqrt v₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv₀)
        have hi2 : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv1)
        have hA0_pos : 0 < 4 * C_t * C₀ := by positivity
        dsimp [Cv₀, Cv, A₀] at *
        nlinarith
      calc 96 * lam i * ∑ z : ZMod N × I,
            (prodWeight N ε w z * lam z.2 * (Cv₀ (t, i) z) ^ 3 -
             prodWeight N ε w z * lam z.2 * (Cv (t, i) z) ^ 3)
          ≤ (96 * lam_max) * (lam_max * (3 * (5 * A₀ * (1 + Real.sqrt v))) * (14 * A₀)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max i) (by norm_num)) ?_
              hsum0 (by positivity)
            exact hsum_le.trans (mul_le_mul_of_nonneg_left hL2_sum
              (by dsimp [A₀]; positivity))
        _ = 96 * lam_max ^ 2 * (3 * (5 * A₀) * (14 * A₀)) * (1 + Real.sqrt v) := by ring
    linarith
  have hCper0 : 0 ≤ C_per := by dsimp [C_per, C_diag_per]; positivity
  refine ⟨hmass_b.trans ?_, ?_⟩
  · dsimp [C_com]
    have : 0 ≤ C_per * (1 + Real.sqrt v) := mul_nonneg hCper0 (by positivity)
    linarith
  · have hper := (hpart1 v hv1 t u i).2.2.2
    have htri : |(prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) -
        prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀)| ≤
        |prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) -
          prodRefBareMass N ε w lam p_t1 p_x v (t, i)| +
        |(prodRefBareMass N ε w lam p_t1 p_x v (t, i) -
          prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀)| := by
      have : (prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) -
          prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀) =
          (prodRefBareMass (2 * N) ε w lam p_t2 p_x v (u, i) -
            prodRefBareMass N ε w lam p_t1 p_x v (t, i)) +
          ((prodRefBareMass N ε w lam p_t1 p_x v (t, i) -
            prodRefBareMass N ε w lam p_t1 p_x v₀ (t, i)) - (v - v₀)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm] at hper
    refine htri.trans ?_
    have h1 : C_per ≤ C_per * (1 + Real.sqrt v) := by
      have : 0 ≤ C_per * Real.sqrt v := mul_nonneg hCper0 (Real.sqrt_nonneg v)
      linarith
    dsimp [C_com]; linarith

end ProductHeatTheorems

end Ordered.Thermal
end
end
