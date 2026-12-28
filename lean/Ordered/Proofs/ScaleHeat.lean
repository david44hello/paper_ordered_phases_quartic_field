-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSlices
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

/-!
# From resolvent heat blocks to powers of kernels

Construction of the
slices of C², K², C³, C⁴ by assigning a product to its smallest scale.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ordered.Scale

def prefixSum (f : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, f k

def powerSlice (p : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  prefixSum f (n + 1) ^ p - prefixSum f n ^ p

lemma prefix_succ (f : ℕ → ℝ) (n : ℕ) : prefixSum f (n + 1) = prefixSum f n + f n :=
  Finset.sum_range_succ _ n

lemma prefix_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ prefixSum f n :=
  Finset.sum_nonneg fun i _ => hf i

theorem prefix_bound {f : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ n, f n ≤ d / radius n) (n : ℕ) : prefixSum f n ≤ d / radius n := by
  induction n with
  | zero => simpa [prefixSum, radius] using hd
  | succ n ih =>
    rw [prefix_succ]
    refine (add_le_add ih (hf n)).trans_eq ?_
    unfold radius
    rw [pow_succ]
    ring

theorem powerSlice_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (p n : ℕ) :
    0 ≤ powerSlice p f n := by
  unfold powerSlice
  rw [prefix_succ]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (prefix_nonneg hf n)
    (le_add_of_nonneg_right (hf n)) p)

theorem powerSlice_sum {f : ℕ → ℝ} {a : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : HasSum f a) {p : ℕ} (hp : 0 < p) :
    HasSum (powerSlice p f) (a ^ p) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (powerSlice_nonneg hf p)]
  have h (n : ℕ) : ∑ k ∈ Finset.range n, powerSlice p f k = prefixSum f n ^ p := by
    induction n with
    | zero => simp [prefixSum, zero_pow hp.ne']
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, powerSlice]
      ring
  simp_rw [h]
  exact hs.tendsto_sum_nat.pow p

theorem pow_increment {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hub : b ≤ u) (p : ℕ) :
    b ^ p - a ^ p ≤ p * u ^ (p - 1) * (b - a) := by
  have hb := ha.trans hab
  have hu := hb.trans hub
  induction p with
  | zero => simp
  | succ p ih =>
    have hi := mul_le_mul_of_nonneg_left ih ha
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hub p) (sub_nonneg.mpr hab)
    have hy : a * ((p : ℝ) * u ^ (p - 1) * (b - a)) ≤ (p : ℝ) * u ^ p * (b - a) := by
      refine (mul_le_mul_of_nonneg_right (hab.trans hub)
        (mul_nonneg (by positivity : 0 ≤ (p : ℝ) * u ^ (p - 1)) (sub_nonneg.mpr hab))).trans_eq ?_
      cases p with
      | zero => simp
      | succ p =>
        rw [Nat.succ_sub_one, pow_succ]
        ring
    rw [Nat.succ_sub_one, Nat.cast_succ, pow_succ b, pow_succ a]
    linarith only [hi, hx, hy]

theorem powerSlice_le {f : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n ≤ d / radius n) (p n : ℕ) :
    powerSlice p f n ≤ p * (2 * d / radius n) ^ (p - 1) * f n := by
  have ht : prefixSum f (n + 1) ≤ 2 * d / radius n := by
    rw [prefix_succ]
    exact (add_le_add (prefix_bound hd hb n) (hb n)).trans_eq (by ring)
  have he : prefixSum f n ≤ prefixSum f (n + 1) := by
    rw [prefix_succ]
    exact le_add_of_nonneg_right (hf n)
  refine (pow_increment (prefix_nonneg hf n) he ht p).trans_eq ?_
  rw [prefix_succ, add_sub_cancel_left]

namespace Graph
variable {ι : Type*} [Fintype ι]

/-- The base assumptions for the heat blocks at r = 2⁻ⁿ. In the manuscript
C₁ and K₁ integrate the heat kernel over the same time window, with K₁
carrying the extra factor exp(-qt). The first window extends to infinity.
The last three inequalities correspond to (vac:diff), (vac:Q), (vac:K). -/
structure HeatBlocks (g : Graph ι) (d : ℝ) where
  C₁ : ℕ → ι → ι → ℝ
  K₁ : ℕ → ι → ι → ℝ
  one : 1 ≤ d
  sizes : g.Bounds d
  sumC : ∀ i j, HasSum (fun n => C₁ n i j) (g.C i j)
  sumK : ∀ i j, HasSum (fun n => K₁ n i j) (g.K i j)
  small : ∀ n i j, 0 ≤ K₁ n i j
  le : ∀ n i j, K₁ n i j ≤ C₁ n i j
  symm : ∀ n i j, C₁ n j i = C₁ n i j
  sup : ∀ n i j, C₁ n i j ≤ d / radius n
  row : ∀ n i, single g.w (C₁ n i) ≤ d * radius n ^ 2
  loss : ∀ n i j, C₁ n i j - K₁ n i j ≤ d * radius n ^ 2 * C₁ n i j
  qBound : ∀ i j, g.Q i j ≤ d
  var : ∀ i j, 0 ≤ g.covDiff i j
  diff : ∀ n, pair g.w (fun i j => C₁ n i j * (g.lam i - g.lam j) ^ 2) ≤ d * radius n ^ 4
  qDiff : ∀ n, pair g.w (fun i j => C₁ n i j * g.covDiff i j) ≤ d * radius n ^ 3
  kDiff : ∀ n, triple g.w (fun i j k => C₁ n j k * (g.K i j - g.K i k) ^ 2) ≤ d * radius n ^ 3

def sliceBound (d : ℝ) := 32 * d ^ 3

namespace HeatBlocks

variable {g : Graph ι} {d : ℝ} (h : HeatBlocks g d)

lemma nonneg (n : ℕ) (i j : ι) : 0 ≤ h.C₁ n i j := (h.small n i j).trans (h.le n i j)

def Cpow (p n : ℕ) (i j : ι) := powerSlice p (fun l => h.C₁ l i j) n
def Kpow (p n : ℕ) (i j : ι) := powerSlice p (fun l => h.K₁ l i j) n
def major (n : ℕ) (i j : ι) := 4 * d / radius n * h.C₁ n i j

lemma square_le (n : ℕ) (i j : ι) : h.Cpow 2 n i j ≤ h.major n i j := by
  refine (powerSlice_le h.sizes.nonneg (fun l => h.nonneg l i j) (fun l => h.sup l i j) 2 n).trans_eq ?_
  unfold major
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma square_le' (n : ℕ) (i j : ι) : h.Kpow 2 n i j ≤ h.major n i j := by
  have hd := h.sizes.nonneg
  have hr := radius_pos n
  have hb := powerSlice_le hd (fun l => h.small l i j)
    (fun l => (h.le l i j).trans (h.sup l i j)) 2 n
  refine hb.trans ((mul_le_mul_of_nonneg_left (h.le n i j) (by positivity)).trans_eq ?_)
  unfold major
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma partial_diff (n : ℕ) (i j : ι) :
    prefixSum (fun l => h.C₁ l i j) n - prefixSum (fun l => h.K₁ l i j) n ∈ Set.Icc (0 : ℝ) d := by
  unfold prefixSum
  rw [← Finset.sum_sub_distrib]
  have hn (l : ℕ) := sub_nonneg.mpr (h.le l i j)
  have hs := (h.sumC i j).sub (h.sumK i j)
  refine ⟨Finset.sum_nonneg fun l _ => hn l, ?_⟩
  refine le_trans ?_ (h.qBound i j)
  rw [Q, ← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun l _ => hn l)


lemma enlarged {d : ℝ} (hd : 1 ≤ d) :
    d ≤ sliceBound d ∧ 4 * d ^ 2 ≤ sliceBound d ∧ 12 * d ^ 2 ≤ sliceBound d := by
  have h1 := pow_le_pow_right₀ hd (by decide : 2 ≤ 3)
  have h2 : d ≤ d ^ 2 := by nlinarith
  unfold sliceBound
  constructor
  · linarith
  constructor <;> linarith

lemma square_diff {u v x y r : ℝ} (hd : 1 ≤ d) (hr : 0 < r) (hr1 : r ≤ 1)
    (hu : 0 ≤ u) (hub : u ≤ d / r) (hv : u - v ∈ Set.Icc (0 : ℝ) d)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ d / r) (hl : x - y ≤ d * r ^ 2 * x) :
    |((v + y) ^ 2 - v ^ 2) - ((u + x) ^ 2 - u ^ 2)| ≤
      sliceBound d * r * (4 * d / r * x) := by
  have hd0 : 0 ≤ d := by linarith
  have hx0 := hy.trans hyx
  have hm : 0 ≤ (x - y) * (2 * u + x + y) + 2 * y * (u - v) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hyx) (by positivity)) (mul_nonneg (by positivity) hv.1)
  rw [show ((v + y) ^ 2 - v ^ 2) - ((u + x) ^ 2 - u ^ 2) =
      -((x - y) * (2 * u + x + y) + 2 * y * (u - v)) by ring, abs_neg, abs_of_nonneg hm]
  have hp : 2 * u + x + y ≤ 4 * d / r := by rw [mul_div_assoc]; linarith
  have h1 := mul_le_mul hl hp (by positivity) (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hyx (by norm_num : (0 : ℝ) ≤ 2))
    hv.2 hv.1 (by positivity)
  refine (add_le_add h1 h2).trans ?_
  have ht : d * r ^ 2 * x * (4 * d / r) = 4 * d ^ 2 * x * r := by field_simp
  rw [ht, show sliceBound d * r * (4 * d / r * x) = 4 * d * sliceBound d * x by field_simp]
  have h3 := mul_le_of_le_one_right (by positivity : 0 ≤ 4 * d ^ 2 * x) hr1
  have h4 : 2 * d ≤ sliceBound d := by nlinarith [(enlarged hd).2.1]
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 4 * d * x)
  linarith only [h3, h5, mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2 * d * x),
    show 0 ≤ d ^ 2 * x by positivity]

theorem change (n : ℕ) (i j : ι) :
    |h.Kpow 2 n i j - h.Cpow 2 n i j| ≤ sliceBound d * radius n * h.major n i j := by
  unfold Kpow Cpow powerSlice major
  rw [prefix_succ, prefix_succ]
  exact square_diff h.one (radius_pos n) (radius_le_one n)
    (prefix_nonneg (fun l => h.nonneg l i j) n)
    (prefix_bound h.sizes.nonneg (fun l => h.sup l i j) n)
    (h.partial_diff n i j) (h.small n i j) (h.le n i j) (h.sup n i j) (h.loss n i j)


include h in
theorem sizes' : g.Bounds (sliceBound d) where
  nonneg := h.sizes.nonneg.trans (enlarged h.one).1
  weight := h.sizes.weight
  volume := h.sizes.volume.trans (enlarged h.one).1
  lam i := (h.sizes.lam i).trans (enlarged h.one).1
  beta i := (h.sizes.beta i).trans (enlarged h.one).1

def high : g.HighSlices (sliceBound d) where
  base := h.C₁
  H₃ := h.Cpow 3
  H₄ := h.Cpow 4
  sum3 i j := powerSlice_sum (fun n => h.nonneg n i j) (h.sumC i j) (by decide)
  sum4 i j := powerSlice_sum (fun n => h.nonneg n i j) (h.sumC i j) (by decide)
  cube n i j := by
    have hr := radius_pos n
    unfold Cpow
    rw [abs_of_nonneg (powerSlice_nonneg (fun l => h.nonneg l i j) 3 n)]
    refine (powerSlice_le h.sizes.nonneg (fun l => h.nonneg l i j)
      (fun l => h.sup l i j) 3 n).trans ?_
    apply mul_le_mul_of_nonneg_right _ (h.nonneg n i j)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, div_pow] using
      (show (3 : ℝ) * ((2 * d) ^ 2 / radius n ^ 2) ≤ sliceBound d / radius n ^ 2 by
        rw [← mul_div_assoc, show (3 : ℝ) * (2 * d) ^ 2 = 12 * d ^ 2 by ring]
        exact div_le_div_of_nonneg_right (enlarged h.one).2.2 (by positivity))
  fourth n i j := by
    unfold Cpow
    rw [abs_of_nonneg (powerSlice_nonneg (fun l => h.nonneg l i j) 4 n)]
    refine (powerSlice_le h.sizes.nonneg (fun l => h.nonneg l i j)
      (fun l => h.sup l i j) 4 n).trans_eq ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, sliceBound]
    ring
  var := h.var
  diff n := (h.diff n).trans (mul_le_mul_of_nonneg_right (enlarged h.one).1 (by positivity))
  qDiff n := (h.qDiff n).trans
    (mul_le_mul_of_nonneg_right (enlarged h.one).1 (pow_nonneg (radius_pos n).le 3))
  kDiff n := (h.kDiff n).trans
    (mul_le_mul_of_nonneg_right (enlarged h.one).1 (pow_nonneg (radius_pos n).le 3))

def square : g.SquareSlices (sliceBound d) where
  C₂ := h.Cpow 2
  K₂ := h.Kpow 2
  H := h.major
  sumC i j := powerSlice_sum (fun n => h.nonneg n i j) (h.sumC i j) (by decide)
  sumK i j := powerSlice_sum (fun n => h.small n i j) (h.sumK i j) (by decide)
  nonnegC n i j := powerSlice_nonneg (fun l => h.nonneg l i j) 2 n
  nonnegK n i j := powerSlice_nonneg (fun l => h.small l i j) 2 n
  leC := h.square_le
  leK := h.square_le'
  change := h.change
  sup n i j := by
    have hd := h.sizes.nonneg
    have hr := radius_pos n
    unfold major
    refine (mul_le_mul_of_nonneg_left (h.sup n i j) (by positivity)).trans ?_
    rw [div_mul_div_comm, ← pow_two, mul_assoc, ← pow_two]
    exact div_le_div_of_nonneg_right (enlarged h.one).2.1 (by positivity)
  row n i := by
    have hd := h.sizes.nonneg
    have hr := radius_pos n
    have he : single g.w (h.major n i) = 4 * d / radius n * single g.w (h.C₁ n i) := by
      unfold single major
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left (h.row n i) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (enlarged h.one).2.1 hr.le)
    apply le_of_eq
    field_simp
  symm n i j := by rw [major, major, h.symm n i j]
  energy n := by
    have hd := h.sizes.nonneg
    have hr := radius_pos n
    unfold major
    simp only [mul_assoc, pair_mul]
    refine (mul_le_mul_of_nonneg_left (h.diff n) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (enlarged h.one).2.1 (by positivity))
    apply le_of_eq
    field_simp


end HeatBlocks
end Graph
end Ordered.Scale
