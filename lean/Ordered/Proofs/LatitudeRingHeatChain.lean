-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Weighted Poincaré inequality on blocks of a chain. The weights may degenerate at the ends. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ordered.Charts.RingHeat

variable {α β : Type*} [Fintype α] (w : α → ℝ) (b : α → β) (u : α → ℝ)

def block (x : α) : Finset α := univ.filter fun y => b y = b x
def avg (x : α) : ℝ := (∑ y ∈ block b x, w y * u y) / ∑ y ∈ block b x, w y

theorem mem_block {x y : α} : y ∈ block b x ↔ b y = b x := by simp [block]
theorem block_eq {x y : α} (h : b y = b x) : block b y = block b x := by
  unfold block; rw [h]
theorem avg_eq {x y : α} (h : b y = b x) : avg w b u y = avg w b u x := by
  unfold avg; rw [block_eq b h]

variable {w}

theorem total_pos (hw : ∀ x, 0 < w x) (x : α) : 0 < ∑ y ∈ block b x, w y :=
  sum_pos (fun y _ => hw y) ⟨x, (mem_block b).mpr rfl⟩

theorem avg_bound (hw : ∀ x, 0 < w x) {S : ℝ} (hS : ∀ x, |u x| ≤ S) (x : α) : |avg w b u x| ≤ S := by
  have hp := total_pos b hw x
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_pos (hw y), mul_comm]
  exact mul_le_mul_of_nonneg_right (hS y) (hw y).le

/-- Sum over a set of sites by blocks. -/
theorem sum_blocks (f : α → ℝ) : ∑ x, f x = ∑ z ∈ univ.image b, ∑ x with b x = z, f x :=
  (sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem b (mem_univ x)) f).symm

theorem avg_sq (hw : ∀ x, 0 < w x) : ∑ x, w x * avg w b u x ^ 2 ≤ ∑ x, w x * u x ^ 2 := by
  rw [sum_blocks b, sum_blocks b]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x,-,rfl⟩ := mem_image.mp hz
  have hp := total_pos b hw x
  change ∑ y ∈ block b x, _ ≤ ∑ y ∈ block b x, _
  have h1 : ∑ y ∈ block b x, w y * avg w b u y ^ 2 =
      (∑ y ∈ block b x, w y) * avg w b u x ^ 2 := by
    rw [sum_mul]
    exact sum_congr rfl fun y hy => by rw [avg_eq w b u ((mem_block b).mp hy)]
  have h2 : (∑ y ∈ block b x, w y) * avg w b u x = ∑ y ∈ block b x, w y * u y := by
    unfold avg; field_simp
  have h3 : 0 ≤ ∑ y ∈ block b x, w y * (u y - avg w b u x) ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg (hw y).le (sq_nonneg _)
  have h4 : ∑ y ∈ block b x, w y * (u y - avg w b u x) ^ 2 =
      ∑ y ∈ block b x, w y * u y ^ 2 - 2 * avg w b u x * (∑ y ∈ block b x, w y * u y) +
        (∑ y ∈ block b x, w y) * avg w b u x ^ 2 := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h1]
  rw [h4, ← h2] at h3
  nlinarith

theorem block_variance (hw : ∀ x, 0 < w x) (x : α) {D : ℝ}
    (hD : ∀ y ∈ block b x, ∀ z ∈ block b x, w y * w z * (u y - u z) ^ 2 ≤ (w y + w z) * D) :
    ∑ y ∈ block b x, w y * (u y - avg w b u x) ^ 2 ≤ (block b x).card * D := by
  have hp := total_pos b hw x
  set W := ∑ y ∈ block b x, w y with hW
  have h2 : W * avg w b u x = ∑ y ∈ block b x, w y * u y := by
    unfold avg; rw [← hW]; field_simp
  have h4 : ∑ y ∈ block b x, w y * (u y - avg w b u x) ^ 2 =
      ∑ y ∈ block b x, w y * u y ^ 2 - W * avg w b u x ^ 2 := by
    have : ∑ y ∈ block b x, w y * (u y - avg w b u x) ^ 2 =
      ∑ y ∈ block b x, w y * u y ^ 2 - 2 * avg w b u x * (∑ y ∈ block b x, w y * u y) +
        W * avg w b u x ^ 2 := by
      rw [mul_sum, hW, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [this, ← h2]; ring
  have h5 : ∑ y ∈ block b x, ∑ z ∈ block b x, w y * w z * (u y - u z) ^ 2 =
      2 * W * (∑ y ∈ block b x, w y * u y ^ 2) - 2 * (W * avg w b u x) ^ 2 := by
    have e (y z : α) : w y * w z * (u y - u z) ^ 2 =
        (w y * u y ^ 2) * w z + w y * (w z * u z ^ 2) - 2 * ((w y * u y) * (w z * u z)) := by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [h2, ← hW]; ring
  have h6 : ∑ y ∈ block b x, ∑ z ∈ block b x, w y * w z * (u y - u z) ^ 2 ≤
      2 * W * ((block b x).card * D) := by
    refine (sum_le_sum fun y hy => sum_le_sum fun z hz => hD y hy z hz).trans_eq ?_
    simp only [add_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    rw [← hW]; ring
  rw [h4]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * W by positivity)
  rw [h5] at h6
  linarith

section Chain
variable {n : ℕ} {w c u : Fin n → ℝ} {b : Fin n → β} {σ : Fin n → Fin n}

theorem telescope (hσ : ∀ i : Fin n, i.val + 1 < n → (σ i).val = i.val + 1) (u : Fin n → ℝ)
    (i : Fin n) : ∀ (d : ℕ) (j : Fin n), j.val = i.val + d →
      u j - u i = ∑ l ∈ Ico i j, (u (σ l) - u l) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have : j = i := Fin.ext (by simpa using hj)
    simp [this]
  | succ d ih =>
    intro j hj
    let k : Fin n := ⟨i.val + d, by have := j.2; omega⟩
    have hk : σ k = j := Fin.ext (by rw [hσ k (by have := j.2; simp [k]; omega)]; simp [k]; omega)
    have he : Ico i j = insert k (Ico i k) := by
      ext l
      simp only [mem_Ico, mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff, k]
      omega
    rw [he, sum_insert (by simp), ← ih k rfl, hk]
    ring

theorem chain (hσ : ∀ i : Fin n, i.val + 1 < n → (σ i).val = i.val + 1)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 ≤ c i)
    (hb : ∀ i l j, i ≤ l → l ≤ j → b i = b j → b l = b i) {K k : ℝ} (hk : 0 ≤ k)
    (hK : ∀ i, ((block b i).card : ℝ) ≤ K)
    (hr : ∀ i l j, i ≤ l → l < j → b i = b j → w i * w j ≤ k * (w i + w j) * c l) :
    ∑ i, w i * (u i - avg w b u i) ^ 2 ≤ k * K ^ 2 * ∑ i, c i * (u (σ i) - u i) ^ 2 := by
  rw [sum_blocks b, sum_blocks b (fun i => c i * (u (σ i) - u i) ^ 2), mul_sum]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨x,-,rfl⟩ := mem_image.mp hz
  change ∑ y ∈ block b x, _ ≤ _ * ∑ y ∈ block b x, _
  set D := ∑ y ∈ block b x, c y * (u (σ y) - u y) ^ 2
  have hD : 0 ≤ D := sum_nonneg fun y _ => mul_nonneg (hc y) (sq_nonneg _)
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans (hK x)
  have half (y z : Fin n) (hy : y ∈ block b x) (hz : z ∈ block b x) (hyz : y ≤ z) :
      w y * w z * (u y - u z) ^ 2 ≤ (w y + w z) * (K * k * D) := by
    have ey := (mem_block b).mp hy
    have ez := (mem_block b).mp hz
    have hsub : Ico y z ⊆ block b x := fun l hl => by
      obtain ⟨h1,h2⟩ := mem_Ico.mp hl
      exact (mem_block b).mpr ((hb y l z h1 h2.le (ey.trans ez.symm)).trans ey)
    have ht := telescope hσ u y (z.val - y.val) z (by have := Fin.le_def.mp hyz; omega)
    have hcard : ((Ico y z).card : ℝ) ≤ K :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hK x)
    have hww : 0 ≤ w y * w z := (mul_pos (hw y) (hw z)).le
    calc _ = w y * w z * (∑ l ∈ Ico y z, (u (σ l) - u l)) ^ 2 := by rw [← ht]; ring
      _ ≤ w y * w z * ((Ico y z).card * ∑ l ∈ Ico y z, (u (σ l) - u l) ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hww
      _ = (Ico y z).card * ∑ l ∈ Ico y z, w y * w z * (u (σ l) - u l) ^ 2 := by
        rw [← mul_sum]; ring
      _ ≤ K * ∑ l ∈ Ico y z, k * (w y + w z) * (c l * (u (σ l) - u l) ^ 2) := by
        apply mul_le_mul hcard _ (sum_nonneg fun l _ => mul_nonneg hww (sq_nonneg _)) hK0
        refine sum_le_sum fun l hl => ?_
        obtain ⟨h1,h2⟩ := mem_Ico.mp hl
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hr y l z h1 h2 (ey.trans ez.symm)) (sq_nonneg _)
      _ = K * (k * (w y + w z)) * ∑ l ∈ Ico y z, c l * (u (σ l) - u l) ^ 2 := by
        rw [← mul_sum]; ring
      _ ≤ K * (k * (w y + w z)) * D := by
        have hp := (hw y).le
        have hq := (hw z).le
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
          fun l _ _ => mul_nonneg (hc l) (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have hv := block_variance b u hw x (D := K * k * D) (by
    intro y hy z hz
    rcases le_total y z with h | h
    · exact half y z hy hz h
    · have h1 := half z y hz hy h
      calc _ = w z * w y * (u z - u y) ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring)
  calc _ = ∑ y ∈ block b x, w y * (u y - avg w b u x) ^ 2 :=
        sum_congr rfl fun y hy => by rw [avg_eq w b u ((mem_block b).mp hy)]
    _ ≤ _ := hv
    _ ≤ K * (K * k * D) := mul_le_mul_of_nonneg_right (hK x) (by positivity)
    _ = _ := by ring

end Chain

end Ordered.Charts.RingHeat
end
