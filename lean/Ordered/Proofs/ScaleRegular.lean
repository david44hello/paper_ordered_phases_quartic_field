-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHeat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Regular terms of §15

A common dyadic proof
for the square-row terms, allowing all graph cardinalities to vary.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ordered.Scale

def atom (n : ℕ) : ℝ := if n = 0 then 1 else 0

lemma atom_sum : HasSum atom 1 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)

lemma atom_bound (n : ℕ) : 0 ≤ atom n ∧ atom n ≤ radius n := by
  cases n with
  | zero => simp [atom, radius]
  | succ n => simpa only [atom, Nat.succ_ne_zero, ite_false, le_refl, true_and] using
      (radius_pos (n + 1)).le

lemma prod3_sum {f g h : ℕ → ℝ} {a b c : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hh : HasSum h c) :
    HasSum (fun x : ℕ × ℕ × ℕ => f x.1 * (g x.2.1 * h x.2.2)) (a * (b * c)) := by
  have hbc := hg.mul hh (summable_mul_of_summable_norm hg.summable.norm hh.summable.norm)
  exact hf.mul hbc (summable_mul_of_summable_norm hf.summable.norm hbc.summable.norm)

namespace Graph.HeatBlocks

variable {ι : Type*} [Fintype ι] {g : Graph ι} {d : ℝ} (h : HeatBlocks g d)

def env (n : ℕ) (i j : ι) := h.major n i j + atom n

lemma major_le (n : ℕ) (i j : ι) : h.major n i j ≤ h.env n i j :=
  le_add_of_nonneg_right (atom_bound n).1

lemma env_nonneg (n : ℕ) (i j : ι) : 0 ≤ h.env n i j :=
  (h.square.nonneg n i j).trans (h.major_le n i j)

lemma base_le (n : ℕ) (i j : ι) : h.C₁ n i j ≤ radius n * h.env n i j := by
  have hr := radius_pos n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.major_le n i j) hr.le)
  rw [major, ← mul_assoc, mul_div_cancel₀ _ hr.ne']
  exact le_mul_of_one_le_left (h.nonneg ..) (by linarith [h.one])

lemma atom_le (n : ℕ) (i j : ι) : atom n ≤ radius n * h.env n i j := by
  by_cases hn : n = 0
  · subst n
    rw [show radius 0 = 1 by simp [radius], one_mul]
    exact le_add_of_nonneg_left (h.square.nonneg 0 i j)
  · rw [show atom n = 0 by simp [atom, hn]]
    exact mul_nonneg (radius_pos n).le (h.env_nonneg ..)

lemma env_row (n : ℕ) (i : ι) : single g.w (h.env n i) ≤ (sliceBound d + d) * radius n := by
  have he : single g.w (h.env n i) =
      single g.w (h.square.H n i) + (∑ j, g.w j) * atom n := by
    change single g.w (h.env n i) = single g.w (h.major n i) + _
    simp only [single, env, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [he, add_mul]
  exact add_le_add (h.square.row n i)
    (mul_le_mul h.sizes.volume (atom_bound n).2 (atom_bound n).1 h.sizes.nonneg)

lemma env_sup (n : ℕ) (i j : ι) : h.env n i j ≤ (sliceBound d + d) / radius n ^ 2 := by
  rw [env, add_div]
  refine add_le_add (h.square.sup n i j) ?_
  have hr := radius_pos n
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_of_le_one_left (sq_nonneg _) ((atom_bound n).2.trans
    (radius_le_one n))).trans ((pow_le_one₀ hr.le (radius_le_one n)).trans h.one)

def tree (n m l : ℕ) := triple g.w (fun i j k => h.env n i j * h.env m j k * h.env l k i)

lemma tree_cycle (n m l : ℕ) : h.tree n m l = h.tree m l n := by
  unfold tree
  rw [← triple_cycle g.w (fun i j k => h.env m i j * h.env l j k * h.env n k i)]
  apply triple_congr
  intro i j k
  ring

lemma tree_bound (n m l : ℕ) (hn : radius n ≤ radius l) (hm : radius m ≤ radius l) :
    radius l * h.tree n m l ≤
      (sliceBound d + d) ^ 4 * (geom n * (geom m * geom l)) := by
  let D := sliceBound d + d
  have hd : 0 ≤ D := add_nonneg h.sizes'.nonneg h.sizes.nonneg
  have hr := radius_pos n
  have hs := radius_pos m
  have ht := radius_pos l
  have hv : ∑ i, g.w i ≤ D := h.sizes.volume.trans (le_add_of_nonneg_left h.sizes'.nonneg)
  have htree := (tree_row_bound h.sizes.weight (h.env_nonneg n) (h.env_row m)).trans
    (mul_le_mul_of_nonneg_right ((pair_row_bound h.sizes.weight (h.env_row n)).trans
      (mul_le_mul_of_nonneg_right hv (mul_nonneg hd hr.le))) (mul_nonneg hd hs.le))
  have hp (i j k : ι) :
      |h.env n i j * h.env m j k * h.env l k i| ≤
        (D / radius l ^ 2) * (h.env n i j * h.env m j k) := by
    have h0 := mul_nonneg (h.env_nonneg n i j) (h.env_nonneg m j k)
    rw [abs_of_nonneg (mul_nonneg h0 (h.env_nonneg ..)), mul_comm]
    exact mul_le_mul_of_nonneg_right (h.env_sup l k i) h0
  have hu := triple_abs_le h.sizes.weight hp
  rw [triple_mul] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tree_scales n m l hn hm)
    (pow_nonneg hd 4))
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu.trans
    (mul_le_mul_of_nonneg_left htree (by positivity)))) ht.le).trans_eq ?_
  unfold D
  field_simp

/-- Gain of any one edge in the tree estimate. -/
lemma tree_gain (n m l : ℕ) :
    max (radius n) (max (radius m) (radius l)) * h.tree n m l ≤
      (sliceBound d + d) ^ 4 * (geom n * (geom m * geom l)) := by
  rcases le_total (radius n) (radius m) with hn | hm
  · rcases le_total (radius m) (radius l) with hm | hl
    · rw [max_eq_right hm, max_eq_right (hn.trans hm)]
      exact h.tree_bound n m l (hn.trans hm) hm
    · rw [max_eq_left hl, max_eq_right hn, h.tree_cycle, h.tree_cycle m]
      exact (h.tree_bound l n m hl hn).trans_eq (by ring)
  · rcases le_total (radius n) (radius l) with hn | hl
    · rw [max_eq_right (hm.trans hn), max_eq_right hn]
      exact h.tree_bound n m l hn (hm.trans hn)
    · rw [max_eq_left (max_le hm hl), h.tree_cycle]
      exact (h.tree_bound m l n hm hl).trans_eq (by ring)


include h in
lemma Q_nonneg (i j : ι) : 0 ≤ g.Q i j :=
  HasSum.nonneg (fun n => sub_nonneg.mpr (h.le n i j)) ((h.sumC i j).sub (h.sumK i j))

include h in
lemma Q_abs (i j : ι) : |g.Q i j| ≤ d := by
  rw [abs_of_nonneg (h.Q_nonneg i j)]
  exact h.qBound i j

/-- Decompose the mixed quadratic kernel by polarization.
The bounded Q² term is placed at the top scale. -/
def middle (n : ℕ) (i j : ι) :=
  (3 / 2) * (h.Cpow 2 n i j + h.Kpow 2 n i j) - atom n * (g.Q i j ^ 2 / 2)

def restPair (n : ℕ) (i j : ι) :=
  -(g.beta i * g.beta j * h.Kpow 2 n i j) -
  12 * g.lam i * g.lam j * g.Q i j ^ 2 *
    (6 * h.Cpow 2 n i j - 4 * h.C₁ n i j * g.Q i j + atom n * g.Q i j ^ 2)

def restTriple (n m l : ℕ) (i j k : ι) :=
  4 / 3 * g.beta i * g.beta j * g.beta k *
    (h.K₁ n i j * (h.K₁ m j k * h.K₁ l k i)) +
  12 * g.lam i * g.beta j * g.beta k *
    (h.Kpow 2 n i j * (atom m * h.Kpow 2 l k i)) -
  96 * g.beta i * g.lam j * g.lam k * g.Q j k *
    (h.K₁ n i j * (h.middle m j k * h.K₁ l k i))

def pairTerm (n : ℕ) := pair g.w (h.restPair n)
def tripleTerm (x : ℕ × ℕ × ℕ) := triple g.w (h.restTriple x.1 x.2.1 x.2.2)

lemma middle_sum (i j : ι) : HasSum (fun n => h.middle n i j)
    (g.C i j ^ 2 + g.C i j * g.K i j + g.K i j ^ 2) := by
  have hs := (((h.square.sumC i j).add (h.square.sumK i j)).mul_left (3 / 2)).sub
    (atom_sum.mul_right (g.Q i j ^ 2 / 2))
  convert hs using 1
  · rfl
  unfold Q
  ring

theorem pair_sum : HasSum h.pairTerm (pair g.w g.regularPair) := by
  unfold pairTerm
  apply hasSum_pair
  intro i j
  have hs := (((h.square.sumC i j).mul_left 6).sub
    (((h.sumC i j).mul_left 4).mul_right (g.Q i j))).add (atom_sum.mul_right (g.Q i j ^ 2))
  have ht := ((h.square.sumK i j).mul_left (g.beta i * g.beta j)).neg.sub
    (hs.mul_left (12 * g.lam i * g.lam j * g.Q i j ^ 2))
  rw [one_mul] at ht
  exact ht

theorem triple_sum : HasSum h.tripleTerm (triple g.w g.regularTriple) := by
  unfold tripleTerm
  apply hasSum_triple
  intro i j k
  have h1 := (prod3_sum (h.sumK i j) (h.sumK j k) (h.sumK k i)).mul_left
    (4 / 3 * g.beta i * g.beta j * g.beta k)
  have h2 := (prod3_sum (h.square.sumK i j) atom_sum (h.square.sumK k i)).mul_left
    (12 * g.lam i * g.beta j * g.beta k)
  have h3 := (prod3_sum (h.sumK i j) (h.middle_sum j k) (h.sumK k i)).mul_left
    (96 * g.beta i * g.lam j * g.lam k * g.Q j k)
  convert (h1.add h2).sub h3 using 1
  · rfl
  unfold regularTriple
  rw [g.symK i k]
  ring


lemma C₂_le (n : ℕ) (i j : ι) : |h.Cpow 2 n i j| ≤ h.env n i j := by
  rw [abs_of_nonneg (show 0 ≤ h.Cpow 2 n i j from h.square.nonnegC n i j)]
  exact (h.square_le ..).trans (h.major_le ..)

lemma K₂_le (n : ℕ) (i j : ι) : |h.Kpow 2 n i j| ≤ h.env n i j := by
  rw [abs_of_nonneg (show 0 ≤ h.Kpow 2 n i j from h.square.nonnegK n i j)]
  exact (h.square_le' ..).trans (h.major_le ..)

lemma C₁_le (n : ℕ) (i j : ι) : |h.C₁ n i j| ≤ h.env n i j := by
  rw [abs_of_nonneg (h.nonneg ..)]
  exact (h.base_le ..).trans (mul_le_of_le_one_left (h.env_nonneg ..) (radius_le_one n))

lemma K₁_le (n : ℕ) (i j : ι) : |h.K₁ n i j| ≤ h.env n i j := by
  rw [abs_of_nonneg (h.small ..)]
  exact (h.le ..).trans ((le_abs_self _).trans (h.C₁_le ..))

lemma atom_abs (n : ℕ) (i j : ι) : |atom n| ≤ h.env n i j := by
  rw [abs_of_nonneg (atom_bound n).1]
  exact (h.atom_le ..).trans (mul_le_of_le_one_left (h.env_nonneg ..) (radius_le_one n))

lemma middle_bound (n : ℕ) (i j : ι) :
    |h.middle n i j| ≤ (3 + d ^ 2 / 2) * h.env n i j := by
  have hd := h.sizes.nonneg
  have ha := h.env_nonneg n i j
  have hs := (abs_add_le ..).trans (add_le_add (h.C₂_le n i j) (h.K₂_le n i j))
  have hq0 := h.Q_nonneg i j
  have hv := h.qBound i j
  unfold middle
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul (atom n), abs_div (g.Q i j ^ 2), abs_pow]
  norm_num
  refine le_trans (b := 3 / 2 * (h.env n i j + h.env n i j) + h.env n i j * (d ^ 2 / 2)) ?_
    (le_of_eq (by ring))
  gcongr
  exact h.atom_abs n i j

def pairConst (d : ℝ) := d ^ 2 + 12 * d ^ 4 * (6 + 4 * d + d ^ 2)

lemma restPair_bound (n : ℕ) (i j : ι) :
    |h.restPair n i j| ≤ pairConst d * h.env n i j := by
  have hd := h.sizes.nonneg
  have ha := h.env_nonneg n i j
  have hq := h.Q_abs i j
  have hq0 := h.Q_nonneg i j
  have hv := h.qBound i j
  have hb := h.sizes.beta
  have hl := h.sizes.lam
  have hp : |6 * h.Cpow 2 n i j - 4 * h.C₁ n i j * g.Q i j + atom n * g.Q i j ^ 2| ≤
      (6 + 4 * d + d ^ 2) * h.env n i j := by
    refine (abs_add_le ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
    simp only [abs_mul, abs_pow]
    norm_num
    refine le_trans (b := 6 * h.env n i j + 4 * h.env n i j * d + h.env n i j * d ^ 2)
      ?_ (le_of_eq (by ring))
    gcongr
    · exact h.C₂_le ..
    · exact h.C₁_le ..
    · exact h.atom_abs ..
  unfold restPair
  refine (abs_sub ..).trans ?_
  rw [abs_neg, abs_mul, abs_mul (g.beta i), abs_mul (12 * _ * _ * _ ^ 2), abs_mul,
    abs_mul, abs_mul, abs_pow]
  norm_num
  refine le_trans (b := d * d * h.env n i j +
    12 * d * d * d ^ 2 * ((6 + 4 * d + d ^ 2) * h.env n i j)) ?_
      (le_of_eq (by unfold pairConst; ring))
  gcongr <;> first | apply hb | apply hl | apply h.K₂_le

theorem pair_bound (n : ℕ) :
    |h.pairTerm n| ≤ (pairConst d * d * (sliceBound d + d)) * radius n := by
  have hd := h.sizes.nonneg
  have hd' := h.sizes'.nonneg
  have hp : 0 ≤ pairConst d := by unfold pairConst; positivity
  have hr := radius_pos n
  refine (pair_abs_le h.sizes.weight (h.restPair_bound n)).trans ?_
  rw [pair_mul]
  have hb := (pair_row_bound h.sizes.weight (h.env_row n)).trans
    (mul_le_mul_of_nonneg_right h.sizes.volume (by positivity))
  exact (mul_le_mul_of_nonneg_left hb hp).trans_eq (by ring)


def tripleConst (d : ℝ) := 4 / 3 * d ^ 3 + 12 * d ^ 3 + 96 * d ^ 4 * (3 + d ^ 2 / 2)

lemma restTriple_bound (n m l : ℕ) (i j k : ι) :
    |h.restTriple n m l i j k| ≤ (tripleConst d * max (radius n) (max (radius m) (radius l))) *
      (h.env n i j * h.env m j k * h.env l k i) := by
  have hd := h.sizes.nonneg
  let t := max (radius n) (max (radius m) (radius l))
  have hn : radius n ≤ t := le_max_left ..
  have hm : radius m ≤ t := le_trans (le_max_left ..) (le_max_right ..)
  have ht := (radius_pos n).le.trans hn
  have ha := h.env_nonneg n i j
  have hb := h.env_nonneg m j k
  have hc := h.env_nonneg l k i
  have hk1 : |h.K₁ n i j| ≤ t * h.env n i j := by
    rw [abs_of_nonneg (h.small ..)]
    exact (h.le ..).trans ((h.base_le ..).trans (mul_le_mul_of_nonneg_right hn ha))
  have hat : |atom m| ≤ t * h.env m j k := by
    rw [abs_of_nonneg (atom_bound m).1]
    exact (h.atom_le ..).trans (mul_le_mul_of_nonneg_right hm hb)
  have hmid := h.middle_bound m j k
  have hq := h.Q_abs j k
  unfold restTriple
  refine (abs_sub ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  simp only [abs_mul]
  norm_num
  refine le_trans (b :=
    4 / 3 * d * d * d * (t * h.env n i j * (h.env m j k * h.env l k i)) +
    12 * d * d * d * (h.env n i j * (t * h.env m j k * h.env l k i)) +
    96 * d * d * d * d * (t * h.env n i j * ((3 + d ^ 2 / 2) * h.env m j k * h.env l k i)))
    ?_ (le_of_eq (by unfold tripleConst t; ring))
  gcongr <;> first | apply h.sizes.beta | apply h.sizes.lam | apply h.K₁_le | apply h.K₂_le

theorem triple_bound (x : ℕ × ℕ × ℕ) :
    |h.tripleTerm x| ≤ tripleConst d * (sliceBound d + d) ^ 4 *
      (geom x.1 * (geom x.2.1 * geom x.2.2)) := by
  have hd := h.sizes.nonneg
  have hp : 0 ≤ tripleConst d := by unfold tripleConst; positivity
  refine (triple_abs_le h.sizes.weight (h.restTriple_bound x.1 x.2.1 x.2.2)).trans ?_
  rw [triple_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.tree_gain ..) hp


/-- Every input concerns a single fixed index or a single triple of indices.
The conclusion includes the full sums, with no tail estimate as a hypothesis. -/
theorem regular_tendsto {α : Type*} {l : Filter α} {I : α → Type*} [∀ a, Fintype (I a)]
    {G : ∀ a, Graph (I a)} (H : ∀ a, (G a).HeatBlocks d)
    {b : ℝ} {u : ℕ → ℝ} {v : ℕ × ℕ × ℕ → ℝ}
    (hp : Tendsto (fun a => (G a).P) l (𝓝 b))
    (hu : ∀ n, Tendsto (fun a => (H a).pairTerm n) l (𝓝 (u n)))
    (hv : ∀ x, Tendsto (fun a => (H a).tripleTerm x) l (𝓝 (v x))) :
    Tendsto (fun a => (G a).regular) l (𝓝 (b + (∑' n, u n) + ∑' x, v x)) := by
  have hrad : Summable radius := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 := tendsto_tsum_of_dominated_convergence (f := fun a => (H a).pairTerm)
    (hrad.mul_left (pairConst d * d * (sliceBound d + d))) hu
    (Eventually.of_forall fun a n => by rw [Real.norm_eq_abs]; exact (H a).pair_bound n)
  have h2 := tendsto_tsum_of_dominated_convergence (f := fun a => (H a).tripleTerm)
    (geom_triple_sum.mul_left (tripleConst d * (sliceBound d + d) ^ 4)) hv
    (Eventually.of_forall fun a x => by rw [Real.norm_eq_abs]; exact (H a).triple_bound x)
  refine ((hp.add h1).add h2).congr' (Eventually.of_forall fun a => ?_)
  change (G a).P + (∑' n, (H a).pairTerm n) + (∑' x, (H a).tripleTerm x) = (G a).regular
  rw [(H a).pair_sum.tsum_eq, (H a).triple_sum.tsum_eq, regular]

end Graph.HeatBlocks
end Ordered.Scale
