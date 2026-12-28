-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVacuum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Dyadic summability for the subtracted diagrams

The slice estimates are
kept separate from their heat-kernel proofs. All sums use the graph weights.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ordered.Scale

def radius (n : ℕ) := (1 / 2 : ℝ) ^ n

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma radius_le_one (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

def geom (n : ℕ) := (4 / 5 : ℝ) ^ n

lemma geom_pos (n : ℕ) : 0 < geom n := by unfold geom; positivity

lemma geom_sum : Summable geom :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma radius_le_geom_cube (n : ℕ) : radius n ≤ geom n ^ 3 := by
  unfold radius geom
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- A summable majorant without sorting the whole series. -/
lemma tree_scales (n m l : ℕ) (hn : radius n ≤ radius l) (hm : radius m ≤ radius l) :
    radius n * radius m / radius l ≤ geom n * (geom m * geom l) := by
  have hn0 := radius_pos n
  have hm0 := radius_pos m
  have hl0 := radius_pos l
  have h1 : radius n * radius m / radius l ≤ radius n :=
    (div_le_iff₀ hl0).mpr (mul_le_mul_of_nonneg_left hm hn0.le)
  have h2 : radius n * radius m / radius l ≤ radius m :=
    (div_le_iff₀ hl0).mpr (by rw [mul_comm]; gcongr)
  have gn := geom_pos n
  have gm := geom_pos m
  have gl := geom_pos l
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow, mul_pow, pow_succ, pow_two]
  exact (show _ ≤ radius n * radius m * radius l from
    mul_le_mul (mul_le_mul h1 h2 (by positivity) hn0.le) (h1.trans hn)
      (by positivity) (by positivity)).trans (by
        rw [mul_assoc]
        gcongr <;> apply radius_le_geom_cube)

lemma geom_triple_sum :
    Summable (fun x : ℕ × ℕ × ℕ => geom x.1 * (geom x.2.1 * geom x.2.2)) :=
  geom_sum.mul_of_nonneg
    (geom_sum.mul_of_nonneg geom_sum (fun n => (geom_pos n).le) (fun n => (geom_pos n).le))
    (fun n => (geom_pos n).le) (fun _ => mul_nonneg (geom_pos _).le (geom_pos _).le)

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

lemma pair_mono (hw : ∀ i, 0 ≤ w i) {f g : ι → ι → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : pair w f ≤ pair w g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw i) (hw j))

lemma pair_abs_le (hw : ∀ i, 0 ≤ w i) {f g : ι → ι → ℝ}
    (h : ∀ i j, |f i j| ≤ g i j) : |pair w f| ≤ pair w g := by
  unfold pair
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hw i) (hw j))]
  exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hw i) (hw j))

lemma triple_abs_le (hw : ∀ i, 0 ≤ w i) {f g : ι → ι → ι → ℝ}
    (h : ∀ i j k, |f i j k| ≤ g i j k) : |triple w f| ≤ triple w g := by
  unfold triple
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  have hn := mul_nonneg (mul_nonneg (hw i) (hw j)) (hw k)
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (h i j k) hn

lemma pair_row_bound (hw : ∀ i, 0 ≤ w i) {A : ι → ι → ℝ} {a : ℝ}
    (hr : ∀ i, single w (A i) ≤ a) : pair w A ≤ (∑ i, w i) * a := by
  rw [pair, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hr i) (hw i)

lemma tree_row_bound (hw : ∀ i, 0 ≤ w i) {A B : ι → ι → ℝ} {b : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ j, single w (B j) ≤ b) :
    triple w (fun i j k => A i j * B j k) ≤ pair w A * b := by
  unfold pair triple
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb j)
    (mul_nonneg (mul_nonneg (hw i) (hw j)) (ha i j)))
  unfold single
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => by ring)

lemma tree_col_bound (hw : ∀ i, 0 ≤ w i) {A B : ι → ι → ℝ} {a : ℝ}
    (ha : ∀ j, single w (fun i => A i j) ≤ a) (hb : ∀ j k, 0 ≤ B j k) :
    triple w (fun i j k => A i j * B j k) ≤ pair w B * a := by
  rw [← triple_cycle, ← triple_swap, ← pair_swap w B]
  refine le_trans ?_ (tree_row_bound (A := fun i j => B j i) (B := fun i j => A j i)
    hw (fun i j => hb j i) ha)
  apply le_of_eq
  apply triple_congr
  intro i j k
  ring

lemma hasSum_pair {α : Type*} {A : α → ι → ι → ℝ} {f : ι → ι → ℝ}
    (h : ∀ i j, HasSum (fun x => A x i j) (f i j)) :
    HasSum (fun x => pair w (A x)) (pair w f) :=
  hasSum_sum fun i _ => hasSum_sum fun j _ => (h i j).mul_left (w i * w j)

lemma hasSum_triple {α : Type*} {A : α → ι → ι → ι → ℝ} {f : ι → ι → ι → ℝ}
    (h : ∀ i j k, HasSum (fun x => A x i j k) (f i j k)) :
    HasSum (fun x => triple w (A x)) (triple w f) :=
  hasSum_sum fun i _ => hasSum_sum fun j _ => hasSum_sum fun k _ =>
    (h i j k).mul_left (w i * w j * w k)

namespace Graph

/-- An envelope H for the C² and K² slices. The heat decomposition gives
H_n of order C_n / r. In particular the changed edge loses only C_n,
and the energy bound improves the integrated row by two powers of r. -/
structure SquareSlices (g : Graph ι) (d : ℝ) where
  C₂ : ℕ → ι → ι → ℝ
  K₂ : ℕ → ι → ι → ℝ
  H : ℕ → ι → ι → ℝ
  sumC : ∀ i j, HasSum (fun n => C₂ n i j) (g.C i j ^ 2)
  sumK : ∀ i j, HasSum (fun n => K₂ n i j) (g.K i j ^ 2)
  nonnegC : ∀ n i j, 0 ≤ C₂ n i j
  nonnegK : ∀ n i j, 0 ≤ K₂ n i j
  leC : ∀ n i j, C₂ n i j ≤ H n i j
  leK : ∀ n i j, K₂ n i j ≤ H n i j
  change : ∀ n i j, |K₂ n i j - C₂ n i j| ≤ d * radius n * H n i j
  sup : ∀ n i j, H n i j ≤ d / radius n ^ 2
  row : ∀ n i, single g.w (H n i) ≤ d * radius n
  symm : ∀ n i j, H n j i = H n i j
  energy : ∀ n, pair g.w (fun i j => H n i j * (g.lam i - g.lam j) ^ 2) ≤ d * radius n ^ 3

structure Bounds (g : Graph ι) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  weight : ∀ i, 0 ≤ g.w i
  volume : ∑ i, g.w i ≤ d
  lam : ∀ i, |g.lam i| ≤ d
  beta : ∀ i, |g.beta i| ≤ d


lemma edge_change {x y z u v w A B C e : ℝ} (he : 0 ≤ e)
    (hx : |x| ≤ A) (hy : |y| ≤ B) (hz : |z| ≤ C)
    (hu : |u| ≤ A) (hv : |v| ≤ B)
    (ha : |x - u| ≤ e * A) (hb : |y - v| ≤ e * B) (hc : |z - w| ≤ e * C) :
    |x * y * z - u * v * w| ≤ 3 * e * (A * B * C) := by
  have hA := (abs_nonneg x).trans hx
  have hB := (abs_nonneg y).trans hy
  have hC := (abs_nonneg z).trans hz
  rw [show x * y * z - u * v * w =
    (x - u) * y * z + u * (y - v) * z + u * v * (z - w) by ring]
  calc
    _ ≤ |(x - u) * y * z| + |u * (y - v) * z| + |u * v * (z - w)| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (e * A) * B * C + A * (e * B) * C + A * B * (e * C) := by
      simp only [abs_mul]
      gcongr
    _ = _ := by ring

variable {g : Graph ι} {d : ℝ}

/-- Control the difference along the third edge by the two tree increments. -/
lemma lambdaChange_bound (h : Bounds g d) (i j k : ι) :
    |g.lambdaChange i j k| ≤
      2 * d * ((g.lam i - g.lam j) ^ 2 + (g.lam j - g.lam k) ^ 2) := by
  have hd := h.nonneg
  have hadd : |g.lam i + g.lam j + g.lam k| ≤ 3 * d := by
    linarith [abs_add_le (g.lam i + g.lam j) (g.lam k), abs_add_le (g.lam i) (g.lam j),
      h.lam i, h.lam j, h.lam k]
  have hsq : (g.lam i - g.lam j) ^ 2 + (g.lam j - g.lam k) ^ 2 +
      (g.lam k - g.lam i) ^ 2 ≤
      4 * ((g.lam i - g.lam j) ^ 2 + (g.lam j - g.lam k) ^ 2) := by
    nlinarith [sq_nonneg (g.lam i - 2 * g.lam j + g.lam k),
      sq_nonneg (g.lam i - g.lam j), sq_nonneg (g.lam j - g.lam k)]
  rw [lambdaChange, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_nonneg (by positivity : 0 ≤ (g.lam i - g.lam j) ^ 2 + (g.lam j - g.lam k) ^ 2 +
      (g.lam k - g.lam i) ^ 2)]
  refine (mul_le_mul (div_le_div_of_nonneg_right hadd (by norm_num : (0 : ℝ) ≤ 6))
    hsq (by positivity) (by positivity)).trans_eq ?_
  ring

namespace SquareSlices

variable (S : SquareSlices g d)

def localTerm (n m l : ℕ) (i j k : ι) :=
  g.lam i * g.lam j * g.lam k *
    (S.K₂ n i j * S.K₂ m j k * S.K₂ l k i - S.C₂ n i j * S.C₂ m j k * S.C₂ l k i) -
  g.lambdaChange i j k * (S.C₂ n i j * S.C₂ m j k * S.C₂ l k i)

def term (n m l : ℕ) := triple g.w (S.localTerm n m l)

lemma cycle (n m l : ℕ) : S.term n m l = S.term m l n := by
  unfold term
  rw [← triple_cycle g.w (S.localTerm m l n)]
  apply triple_congr
  intro i j k
  unfold localTerm lambdaChange
  ring

lemma nonneg (n : ℕ) (i j : ι) : 0 ≤ S.H n i j := (S.nonnegC n i j).trans (S.leC n i j)

lemma edge_bound (h : Bounds g d) (n m l : ℕ) (hn : radius n ≤ radius l)
    (hm : radius m ≤ radius l) (i j k : ι) :
    |S.K₂ n i j * S.K₂ m j k * S.K₂ l k i - S.C₂ n i j * S.C₂ m j k * S.C₂ l k i| ≤
    3 * (d * radius l) * (S.H n i j * S.H m j k * S.H l k i) := by
  have hd := h.nonneg
  refine edge_change (mul_nonneg hd (radius_pos l).le)
    (by rw [abs_of_nonneg (S.nonnegK ..)]; apply S.leK)
    (by rw [abs_of_nonneg (S.nonnegK ..)]; apply S.leK)
    (by rw [abs_of_nonneg (S.nonnegK ..)]; apply S.leK)
    (by rw [abs_of_nonneg (S.nonnegC ..)]; apply S.leC)
    (by rw [abs_of_nonneg (S.nonnegC ..)]; apply S.leC)
    ((S.change ..).trans ?_) ((S.change ..).trans ?_) (S.change ..)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hd) (S.nonneg ..)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hd) (S.nonneg ..)

lemma local_bound (h : Bounds g d) (n m l : ℕ) (hn : radius n ≤ radius l)
    (hm : radius m ≤ radius l) (i j k : ι) :
    |S.localTerm n m l i j k| ≤
    (3 * d ^ 5 / radius l) * (S.H n i j * S.H m j k) +
    (2 * d ^ 2 / radius l ^ 2) * ((S.H n i j * (g.lam i - g.lam j) ^ 2) * S.H m j k +
      S.H n i j * (S.H m j k * (g.lam j - g.lam k) ^ 2)) := by
  have hd := h.nonneg
  have ht := radius_pos l
  have hA := S.nonneg n i j
  have hB := S.nonneg m j k
  have hC := S.nonneg l k i
  have hlam : |g.lam i * g.lam j * g.lam k| ≤ d * d * d := by
    rw [abs_mul, abs_mul]
    gcongr <;> apply h.lam
  have he : |S.C₂ n i j * S.C₂ m j k * S.C₂ l k i| ≤ S.H n i j * S.H m j k * S.H l k i := by
    rw [abs_mul, abs_mul, abs_of_nonneg (S.nonnegC ..), abs_of_nonneg (S.nonnegC ..),
      abs_of_nonneg (S.nonnegC ..)]
    exact mul_le_mul (mul_le_mul (S.leC ..) (S.leC ..) (S.nonnegC ..) hA)
      (S.leC ..) (S.nonnegC ..) (mul_nonneg hA hB)
  unfold localTerm
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul (g.lambdaChange ..)]
  refine (add_le_add (mul_le_mul hlam (S.edge_bound h n m l hn hm i j k)
      (abs_nonneg _) (by positivity))
    (mul_le_mul (lambdaChange_bound h i j k) he (abs_nonneg _) (by positivity))).trans ?_
  have hg := mul_le_mul_of_nonneg_left (S.sup l k i) (mul_nonneg hA hB)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq ?_
  field_simp


lemma tree_factor {r s t : ℝ} (_hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 < t)
    (hrt : r ≤ t) (hst : s ≤ t) (ht1 : t ≤ 1) :
    3 * d ^ 5 / t * (d * (d * r) * (d * s)) +
      2 * d ^ 2 / t ^ 2 * (d * r ^ 3 * (d * s) + d * s ^ 3 * (d * r)) ≤
      (3 * d ^ 8 + 4 * d ^ 4) * (r * s / t) := by
  have hr' : r ^ 2 ≤ t := by nlinarith
  have hs' : s ^ 2 ≤ t := by nlinarith
  have h : r ^ 2 + s ^ 2 ≤ 2 * t := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * d ^ 4 * r * s)]

/-- The volume and row estimates on the tree give r·s. The pointwise
estimate supplies 1/t for the changed kernel and 1/t² for the differences. -/
theorem bound_largest (h : Bounds g d) (n m l : ℕ) (hn : radius n ≤ radius l)
    (hm : radius m ≤ radius l) :
    |S.term n m l| ≤ (3 * d ^ 8 + 4 * d ^ 4) * (radius n * radius m / radius l) := by
  have hd := h.nonneg
  have hr := radius_pos n
  have hs := radius_pos m
  have ht := radius_pos l
  refine (triple_abs_le h.weight (S.local_bound h n m l hn hm)).trans ?_
  rw [triple_add, triple_mul, triple_mul, triple_add]
  refine le_trans ?_ (tree_factor hd hr.le hs.le ht hn hm (radius_le_one l))
  have hrow := (pair_row_bound h.weight (S.row n)).trans
    (mul_le_mul_of_nonneg_right h.volume (by positivity))
  have hcol : ∀ j, single g.w (fun i => S.H n i j) ≤ d * radius n := by
    intro j
    simpa only [S.symm n j] using S.row n j
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact (tree_row_bound h.weight (S.nonneg n) (S.row m)).trans
      (mul_le_mul_of_nonneg_right hrow (by positivity))
  · exact (tree_row_bound h.weight (fun i j => mul_nonneg (S.nonneg n i j) (sq_nonneg _))
      (S.row m)).trans (mul_le_mul_of_nonneg_right (S.energy n) (by positivity))
  · exact (tree_col_bound h.weight hcol (fun j k =>
      mul_nonneg (S.nonneg m j k) (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (S.energy m) (by positivity))

theorem bound (h : Bounds g d) (n m l : ℕ) :
    |S.term n m l| ≤ (3 * d ^ 8 + 4 * d ^ 4) * (geom n * (geom m * geom l)) := by
  have hd := h.nonneg
  have main (a b c : ℕ) (ha : radius a ≤ radius c) (hb : radius b ≤ radius c) :=
    (S.bound_largest h a b c ha hb).trans
      (mul_le_mul_of_nonneg_left (tree_scales a b c ha hb)
        (by positivity : 0 ≤ 3 * d ^ 8 + 4 * d ^ 4))
  rcases le_total (radius n) (radius m) with hn | hm
  · rcases le_total (radius m) (radius l) with hm | hl
    · exact main n m l (hn.trans hm) hm
    · rw [S.cycle, S.cycle m]
      exact (main l n m hl hn).trans_eq (by ring)
  · rcases le_total (radius n) (radius l) with hn | hl
    · exact main n m l hn (hm.trans hn)
    · rw [S.cycle]
      exact (main m l n hm hl).trans_eq (by ring)


omit [Fintype ι] in
/-- The product of the three sums is absolutely summable on each graph. -/
lemma sum_product {X : ℕ → ι → ι → ℝ} {C : ι → ι → ℝ}
    (hX : ∀ i j, HasSum (fun n => X n i j) (C i j ^ 2)) (hp : ∀ n i j, 0 ≤ X n i j)
    (i j k : ι) :
    HasSum (fun a : ℕ × ℕ × ℕ => X a.1 i j * X a.2.1 j k * X a.2.2 k i)
      (triangle C i j k) := by
  have hs := (hX j k).mul (hX k i) ((hX j k).summable.mul_of_nonneg
    (hX k i).summable (fun n => hp n j k) (fun n => hp n k i))
  have ht := (hX i j).mul hs ((hX i j).summable.mul_of_nonneg hs.summable
    (fun n => hp n i j) (fun a => mul_nonneg (hp a.1 j k) (hp a.2 k i)))
  simpa only [triangle, mul_assoc] using ht

def diagramValue (g : Graph ι) := triple g.w (fun i j k =>
  g.lam i * g.lam j * g.lam k * g.triangleChange i j k -
  g.lambdaChange i j k * triangle g.C i j k)

theorem term_sum :
    HasSum (fun x : ℕ × ℕ × ℕ => S.term x.1 x.2.1 x.2.2) (diagramValue g) := by
  unfold diagramValue term
  apply hasSum_triple
  intro i j k
  rw [g.triangleChange_eq]
  have hC := sum_product S.sumC S.nonnegC i j k
  have hK := sum_product S.sumK S.nonnegK i j k
  exact ((hK.sub hC).mul_left (g.lam i * g.lam j * g.lam k)).sub
    (hC.mul_left (g.lambdaChange i j k))


end SquareSlices


def covDiff (g : Graph ι) (i j : ι) := g.D i + g.D j - 2 * g.Q i j

def pairFour (g : Graph ι) (L : ι → ι → ℝ) (i j : ι) :=
  6 * (g.lam i - g.lam j) ^ 2 * L i j

def pairCube (g : Graph ι) (L : ι → ι → ℝ) (i j : ι) :=
  -24 * g.lam i * g.lam j * L i j * g.covDiff i j

def mixedCube (g : Graph ι) (L : ι → ι → ℝ) (i j k : ι) :=
  -48 * g.beta i * g.lam j * g.lam k * L j k * (g.K i j - g.K i k) ^ 2

def regularPair (g : Graph ι) (i j : ι) :=
  -(g.beta i * g.beta j * g.K i j ^ 2) -
  12 * g.lam i * g.lam j * g.Q i j ^ 2 *
    (6 * g.C i j ^ 2 - 4 * g.C i j * g.Q i j + g.Q i j ^ 2)

def regularTriple (g : Graph ι) (i j k : ι) :=
  4 / 3 * g.beta i * g.beta j * g.beta k * g.K i j * g.K j k * g.K k i +
  12 * g.lam i * g.beta j * g.beta k * g.K i j ^ 2 * g.K i k ^ 2 -
  96 * g.beta i * g.lam j * g.lam k * g.K i j * g.K i k * g.Q j k *
    (g.C j k ^ 2 + g.C j k * g.K j k + g.K j k ^ 2)

def regular (g : Graph ι) := g.P + pair g.w g.regularPair + triple g.w g.regularTriple

def singular (g : Graph ι) (A B : ι → ι → ℝ) :=
  pair g.w (g.pairFour A) + pair g.w (g.pairCube B) + triple g.w (g.mixedCube B)

theorem finitePart_split (g : Graph ι) : g.finitePart = g.regular +
    g.singular (fun i j => g.C i j ^ 4) (fun i j => g.C i j ^ 3) +
    288 * SquareSlices.diagramValue g := by
  have hp : pair g.w g.finitePair = pair g.w g.regularPair +
      pair g.w (g.pairFour (fun i j => g.C i j ^ 4)) +
      pair g.w (g.pairCube (fun i j => g.C i j ^ 3)) := by
    rw [← pair_add, ← pair_add]
    apply pair_congr
    intro i j
    unfold finitePair regularPair pairFour pairCube covDiff
    ring
  have ht : triple g.w g.finiteTriple = triple g.w g.regularTriple +
      triple g.w (g.mixedCube (fun i j => g.C i j ^ 3)) + 288 * SquareSlices.diagramValue g := by
    rw [SquareSlices.diagramValue, ← triple_mul, ← triple_add, ← triple_add]
    apply triple_congr
    intro i j k
    unfold finiteTriple regularTriple mixedCube
    ring
  rw [finitePart, regular, singular, hp, ht]
  ring

/-- The inputs (vac:dyadic), (vac:diff), (vac:Q), (vac:K) used on the
cubic and quartic kernels. The PSD increment is stated separately. -/
structure HighSlices (g : Graph ι) (d : ℝ) where
  base : ℕ → ι → ι → ℝ
  H₃ : ℕ → ι → ι → ℝ
  H₄ : ℕ → ι → ι → ℝ
  sum3 : ∀ i j, HasSum (fun n => H₃ n i j) (g.C i j ^ 3)
  sum4 : ∀ i j, HasSum (fun n => H₄ n i j) (g.C i j ^ 4)
  cube : ∀ n i j, |H₃ n i j| ≤ d / radius n ^ 2 * base n i j
  fourth : ∀ n i j, |H₄ n i j| ≤ d / radius n ^ 3 * base n i j
  var : ∀ i j, 0 ≤ g.covDiff i j
  diff : ∀ n, pair g.w (fun i j => base n i j * (g.lam i - g.lam j) ^ 2) ≤ d * radius n ^ 4
  qDiff : ∀ n, pair g.w (fun i j => base n i j * g.covDiff i j) ≤ d * radius n ^ 3
  kDiff : ∀ n, triple g.w (fun i j k => base n j k * (g.K i j - g.K i k) ^ 2) ≤ d * radius n ^ 3

namespace HighSlices

variable (S : HighSlices g d)

def term (n : ℕ) := g.singular (S.H₄ n) (S.H₃ n)

theorem term_sum :
    HasSum S.term (g.singular (fun i j => g.C i j ^ 4) (fun i j => g.C i j ^ 3)) := by
  unfold term singular
  refine HasSum.add (HasSum.add (hasSum_pair ?_) (hasSum_pair ?_)) (hasSum_triple ?_)
  · intro i j
    exact (S.sum4 i j).mul_left _
  · intro i j
    exact ((S.sum3 i j).mul_left _).mul_right _
  · intro i j k
    exact ((S.sum3 j k).mul_left _).mul_right _


lemma quartic_bound (h : Bounds g d) (n : ℕ) :
    |pair g.w (g.pairFour (S.H₄ n))| ≤ 6 * d ^ 2 * radius n := by
  have hd := h.nonneg
  have hr := radius_pos n
  have hp : ∀ i j, |g.pairFour (S.H₄ n) i j| ≤ (6 * (d / radius n ^ 3)) *
      (S.base n i j * (g.lam i - g.lam j) ^ 2) := by
    intro i j
    rw [pairFour, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 6 * (g.lam i - g.lam j) ^ 2)]
    exact (mul_le_mul_of_nonneg_left (S.fourth n i j) (by positivity)).trans_eq (by ring)
  refine (pair_abs_le h.weight hp).trans ?_
  rw [pair_mul]
  refine (mul_le_mul_of_nonneg_left (S.diff n) (by positivity)).trans_eq ?_
  field_simp

lemma cube_bound (h : Bounds g d) (n : ℕ) :
    |pair g.w (g.pairCube (S.H₃ n))| ≤ 24 * d ^ 4 * radius n := by
  have hd := h.nonneg
  have hr := radius_pos n
  have hp : ∀ i j, |g.pairCube (S.H₃ n) i j| ≤ (24 * d * d * (d / radius n ^ 2)) *
      (S.base n i j * g.covDiff i j) := by
    intro i j
    have hc : |(-24 : ℝ) * g.lam i * g.lam j| ≤ 24 * d * d := by
      rw [abs_mul, abs_mul]
      gcongr <;> first | apply h.lam | norm_num
    rw [pairCube, abs_mul, abs_mul, abs_of_nonneg (S.var i j)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc (S.cube n i j)
      (abs_nonneg _) (by positivity)) (S.var i j)).trans_eq (by ring)
  refine (pair_abs_le h.weight hp).trans ?_
  rw [pair_mul]
  refine (mul_le_mul_of_nonneg_left (S.qDiff n) (by positivity)).trans_eq ?_
  field_simp

lemma mixed_bound (h : Bounds g d) (n : ℕ) :
    |triple g.w (g.mixedCube (S.H₃ n))| ≤ 48 * d ^ 5 * radius n := by
  have hd := h.nonneg
  have hr := radius_pos n
  have hp : ∀ i j k, |g.mixedCube (S.H₃ n) i j k| ≤ (48 * d * d * d * (d / radius n ^ 2)) *
      (S.base n j k * (g.K i j - g.K i k) ^ 2) := by
    intro i j k
    have hc : |(-48 : ℝ) * g.beta i * g.lam j * g.lam k| ≤ 48 * d * d * d := by
      rw [abs_mul, abs_mul, abs_mul]
      gcongr <;> first | apply h.beta | apply h.lam | norm_num
    rw [mixedCube, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (g.K i j - g.K i k))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc (S.cube n j k)
      (abs_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq (by ring)
  refine (triple_abs_le h.weight hp).trans ?_
  rw [triple_mul]
  refine (mul_le_mul_of_nonneg_left (S.kDiff n) (by positivity)).trans_eq ?_
  field_simp

theorem bound (h : Bounds g d) (n : ℕ) :
    |S.term n| ≤ (6 * d ^ 2 + 24 * d ^ 4 + 48 * d ^ 5) * radius n := by
  unfold term singular
  rw [add_mul, add_mul]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (S.quartic_bound h n) (S.cube_bound h n))) (S.mixed_bound h n))


end HighSlices


/-- Convergence for growing graphs at a fixed q. The three convergence inputs
are the regular part (square-row terms) and each individual slice or triple
of slices. In particular no control of the infinite tails is an input. -/
theorem finitePart_tendsto {α : Type*} {l : Filter α} {I : α → Type*} [∀ a, Fintype (I a)]
    {G : ∀ a, Graph (I a)} (hb : ∀ a, (G a).Bounds d)
    (H : ∀ a, (G a).HighSlices d) (S : ∀ a, (G a).SquareSlices d)
    {b : ℝ} {u : ℕ → ℝ} {v : ℕ × ℕ × ℕ → ℝ}
    (hr : Tendsto (fun a => (G a).regular) l (𝓝 b))
    (hu : ∀ n, Tendsto (fun a => (H a).term n) l (𝓝 (u n)))
    (hv : ∀ x : ℕ × ℕ × ℕ, Tendsto (fun a => (S a).term x.1 x.2.1 x.2.2) l (𝓝 (v x))) :
    Tendsto (fun a => (G a).finitePart) l (𝓝 (b + (∑' n, u n) + 288 * ∑' x, v x)) := by
  have hrad : Summable radius := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 := tendsto_tsum_of_dominated_convergence (f := fun a n => (H a).term n)
    (hrad.mul_left (6 * d ^ 2 + 24 * d ^ 4 + 48 * d ^ 5)) hu
    (Eventually.of_forall fun a n => by rw [Real.norm_eq_abs]; exact (H a).bound (hb a) n)
  have h2 := tendsto_tsum_of_dominated_convergence
    (f := fun a (x : ℕ × ℕ × ℕ) => (S a).term x.1 x.2.1 x.2.2)
    (geom_triple_sum.mul_left (3 * d ^ 8 + 4 * d ^ 4)) hv
    (Eventually.of_forall fun a x => by rw [Real.norm_eq_abs]; exact (S a).bound (hb a) ..)
  refine ((hr.add h1).add (h2.const_mul 288)).congr' (Eventually.of_forall fun a => ?_)
  change (G a).regular + (∑' n, (H a).term n) +
    288 * (∑' x : ℕ × ℕ × ℕ, (S a).term x.1 x.2.1 x.2.2) = (G a).finitePart
  rw [(H a).term_sum.tsum_eq, (S a).term_sum.tsum_eq, finitePart_split]


end Graph
end Ordered.Scale
