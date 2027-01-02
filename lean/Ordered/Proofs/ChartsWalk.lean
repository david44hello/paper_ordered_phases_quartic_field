-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsFaces
public import Ordered.Proofs.ChartsGreen
public import Mathlib.Algebra.Order.Star.Int
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The infinite reference Green functions
Construct the mass-one
resolvent on a possibly infinite state space with finitely many outgoing
moves. Sum the probabilities of being killed at the target. Site volume
is divided out only when passing to a kernel density.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ordered.Charts

structure Walk (S D : Type*) where
  jump : S → D → S
  rate : S → D → ℝ
  nn : ∀ i d, 0 ≤ rate i d

namespace Walk

variable {S D : Type*} [Fintype D] (A : Walk S D)

open Classical in
def hit (i j : S) : ℝ := if i = j then 1 else 0

def out (i : S) := 1 + ∑ d, A.rate i d

theorem positive (i : S) : 0 < A.out i :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => A.nn ..)

/-- Probability of death at j before making n moves, starting at i. -/
def approx : ℕ → S → S → ℝ
  | 0, _, _ => 0
  | n+1, i, j => (hit i j + ∑ d, A.rate i d * approx n (A.jump i d) j) / A.out i

theorem nonneg (n : ℕ) (i j : S) : 0 ≤ A.approx n i j := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [approx]
    exact div_nonneg (add_nonneg (by unfold hit; split <;> norm_num)
      (Finset.sum_nonneg fun d _ => mul_nonneg (A.nn ..) (ih _))) (A.positive _).le

theorem mono (i j : S) : Monotone fun n => A.approx n i j := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i with
  | zero => exact A.nonneg 1 i j
  | succ n ih =>
    simp only [approx]
    apply div_le_div_of_nonneg_right _ (A.positive _).le
    apply add_le_add le_rfl
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih _) (A.nn ..)

theorem row_le (n : ℕ) (i : S) (s : Finset S) : ∑ j ∈ s, A.approx n i j ≤ 1 := by
  classical
  induction n generalizing i with
  | zero => simp [approx]
  | succ n ih =>
    simp only [approx, ← Finset.sum_div, Finset.sum_add_distrib]
    apply (div_le_iff₀ (A.positive _)).mpr
    rw [one_mul, out, Finset.sum_comm (s := s) (t := Finset.univ)]
    apply add_le_add
    · by_cases h : i ∈ s <;> simp [hit, h]
    · apply Finset.sum_le_sum
      intro d _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (A.nn ..) (ih _)

def prob (i j : S) := ⨆ n, A.approx n i j

theorem tendsto (i j : S) : Tendsto (fun n => A.approx n i j) atTop (𝓝 (A.prob i j)) := by
  refine tendsto_atTop_ciSup (A.mono i j) ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  simpa using A.row_le n i {j}

theorem prob_nonneg (i j : S) : 0 ≤ A.prob i j :=
  ge_of_tendsto (A.tendsto i j) (Eventually.of_forall fun n => A.nonneg n i j)

theorem mass_le (i : S) (s : Finset S) : ∑ j ∈ s, A.prob i j ≤ 1 :=
  le_of_tendsto (tendsto_finsetSum s fun j _ => A.tendsto i j)
    (Eventually.of_forall fun n => A.row_le n i s)

theorem summable (i : S) : Summable (A.prob i) :=
  summable_of_sum_le (fun j => A.prob_nonneg i j) (A.mass_le i)

theorem summable_cube (i : S) : Summable (fun j => A.prob i j ^ 3) := by
  apply summable_of_sum_le (c := 1) (fun j => pow_nonneg (A.prob_nonneg i j) 3)
  intro s
  refine le_trans (Finset.sum_le_sum ?_) (A.mass_le i s)
  intro j _
  have hj : A.prob i j ≤ 1 := by simpa using A.mass_le i {j}
  simpa using pow_le_pow_of_le_one (A.prob_nonneg i j) hj (by decide : 1 ≤ 3)

theorem equation (i j : S) :
    A.out i * A.prob i j = hit i j + ∑ d, A.rate i d * A.prob (A.jump i d) j := by
  have ht := (A.tendsto i j).comp (tendsto_add_atTop_nat 1)
  have hs := tendsto_finsetSum Finset.univ fun d _ =>
    (A.tendsto (A.jump i d) j).const_mul (A.rate i d)
  apply tendsto_nhds_unique (ht.const_mul (A.out i))
  refine (hs.const_add (hit i j)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, approx]
  have h := A.positive i
  field_simp

theorem solve (i j : S) :
    A.prob i j + (∑ d, A.rate i d * (A.prob i j - A.prob (A.jump i d) j)) = hit i j := by
  have he := A.equation i j
  simp only [out, add_mul, one_mul, Finset.sum_mul] at he
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem invariant (e : S ≃ S)
    (hj : ∀ i d, A.jump (e i) d = e (A.jump i d))
    (hr : ∀ i d, A.rate (e i) d = A.rate i d) (i j : S) :
    A.prob (e i) (e j) = A.prob i j := by
  have h : ∀ n i, A.approx n (e i) (e j) = A.approx n i j := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      have he : hit (e i) (e j) = hit i j := by
        by_cases hi : i = j
        · simp [hit, hi]
        · simp [hit, hi, e.injective.ne hi]
      simp only [approx, out, hr, hj, ih, he]
  exact iSup_congr (fun n => h n i)

end Walk

namespace Cubic

abbrev Direction := Axis × Bool

def walk (h : ℝ) : Walk Lattice Direction where
  jump := Grid.step
  rate _ _ := 1 / h ^ 2
  nn _ _ := by positivity

def reference {h : ℝ} (hh : 0 < h) : Cubic where
  h := h
  E z := (walk h).prob z 0 / h^3
  hpos := hh

theorem translation (h : ℝ) (x y z : Lattice) :
    (walk h).prob (x + z) (y + z) = (walk h).prob x y := by
  apply (walk h).invariant (Equiv.addRight z) _ _ x y
  · intro i d
    funext j
    simp [walk, Grid.step]
    split <;> ring
  · intros; rfl

theorem density {h : ℝ} (hh : 0 < h) (x y : Lattice) :
    (reference hh).E (x - y) = (walk h).prob x y / h^3 := by
  have he := translation h x y (-y)
  rw [add_neg_cancel, ← sub_eq_add_neg] at he
  exact congrArg (· / h^3) he

theorem summable_reference {h : ℝ} (hh : 0 < h) :
    Summable (fun z => h ^ 3 * (reference hh).E z ^ 3) := by
  have hs := ((walk h).summable_cube 0).comp_injective
    (Equiv.neg Lattice).injective
  have ht := (hs.div_const ((h^3)^3)).mul_left (h^3)
  refine ht.congr fun z => ?_
  have he := translation h z 0 (-z)
  simp only [add_neg_cancel, zero_add] at he
  simp only [reference, Function.comp_apply, Equiv.neg_apply, he, div_pow]

/-- 1 − Δ_h with the mass-one point source normalized in h³ volume. -/
theorem green {h : ℝ} (hh : 0 < h) (z : Lattice) :
    (reference hh).E z +
    (∑ d : Direction, ((reference hh).E z - (reference hh).E (Grid.step z d)) / h^2) =
      Walk.hit z 0 / h^3 := by
  have he := (walk h).solve z 0
  rw [← he, add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  simp only [reference, walk]
  ring

end Cubic

namespace Mesh.Valid

variable {ι : Type*} [Fintype ι] {G : Mesh ι} (g : G.Valid) (wind : ι → ι → ℤ)

/-- Lifting an edge changes the copy index by its winding number.
The rates use the original cylinder volumes, before conjugation. -/
def cover : Walk (ι × ℤ) ι where
  jump p j := (j,p.2 + wind p.1 j)
  rate p j := G.c p.1 j / G.w p.1
  nn p j := div_nonneg (g.nonneg p.1 j) (g.pos p.1).le

theorem translate (i j : ι) (z k : ℤ) :
    (g.cover wind).prob (i,k) (j,z) = (g.cover wind).prob (i,0) (j,z-k) := by
  let e : (ι × ℤ) ≃ (ι × ℤ) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (-k))
  have h := (g.cover wind).invariant e (by
    rintro ⟨x,n⟩ d
    simp [cover, e]
    ring) (fun _ _ => rfl) (i,k) (j,z)
  simpa [e, sub_eq_add_neg] using h.symm

def image (i j : ι) (z : ℤ) := (g.cover wind).prob (i,0) (j,z) / G.w j

theorem summable_image (i j : ι) : Summable (g.image wind i j) :=
  (((g.cover wind).summable (i,0)).comp_injective
    (show Function.Injective (fun z : ℤ => (j,z)) from fun _ _ he => congrArg Prod.snd he)).div_const _

theorem summable_image_cube (i j : ι) : Summable (fun z => g.image wind i j z ^ 3) := by
  simp only [image, div_pow]
  exact (((g.cover wind).summable_cube (i,0)).comp_injective
    (show Function.Injective (fun z : ℤ => (j,z)) from fun _ _ he => congrArg Prod.snd he)).div_const _

theorem image_equation (i j : ι) (z : ℤ) :
    g.image wind i j z +
      (∑ k, G.c i k * (g.image wind i j z - g.image wind k j (z - wind i k))) / G.w i =
      Walk.hit (i,0) (j,z) / G.w j := by
  rw [← (g.cover wind).solve, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change G.c i k * (_ - _) / G.w i =
    G.c i k / G.w i * (_ - (g.cover wind).prob (k,0 + wind i k) (j,z)) / G.w j
  rw [zero_add, g.translate wind k j z (wind i k)]
  unfold image
  ring

/-- Representatives may be chosen separately in each row. Shifting a lift
never changes the periodized kernel or the sum of cubes. -/
def reference (offset : ι → ι → ℤ) : Line ι where
  F i j z := g.image wind i j (z + offset i j)

theorem line_summable (offset : ι → ι → ℤ) (i j : ι) :
    Summable (fun z => ((g.reference wind offset).F i j z)^3) :=
  (g.summable_image_cube wind i j).comp_injective (Equiv.addRight (offset i j)).injective

theorem line_cube (offset : ι → ι → ℤ) (i : ι) :
    (g.reference wind offset).cube G i =
      ∑ j, G.w j * ∑' z : ℤ, g.image wind i j z ^ 3 := by
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (G.w j * ·) ((Equiv.addRight (offset i j)).tsum_eq
    (fun z => g.image wind i j z ^ 3))

theorem periodized (offset : ι → ι → ℤ) : (g.reference wind offset).periodic = g.C := by
  classical
  let f (j i : ι) := ∑' z, g.image wind i j z
  have hsum : ∀ j, G.op (f j) = G.delta j := by
    intro j
    funext i
    let a (k : ι) (z : ℤ) := G.c i k *
      (g.image wind i j z - g.image wind k j (z - wind i k))
    have hs : ∀ k, Summable (a k) := fun k =>
      ((g.summable_image wind i j).sub ((g.summable_image wind k j).comp_injective
        (Equiv.subRight (wind i k)).injective)).mul_left _
    have hrow : ∀ k, ∑' z, a k z = G.c i k * (f j i - f j k) := by
      intro k
      unfold a f
      have hk : Summable (fun z => g.image wind k j (z - wind i k)) :=
        (g.summable_image wind k j).comp_injective (Equiv.subRight (wind i k)).injective
      rw [tsum_mul_left, (g.summable_image wind i j).tsum_sub hk]
      congr 2
      exact (Equiv.subRight (wind i k)).tsum_eq (g.image wind k j)
    have he : (∑' z, (g.image wind i j z + (∑ k, a k z) / G.w i)) = G.delta j i := by
      simp only [a, image_equation]
      have hh : ∀ z : ℤ, Walk.hit (i,0) (j,z) / G.w j =
          if z = 0 then G.delta j i else 0 := by
        intro z
        by_cases hz : z = 0 <;> by_cases hij : i = j <;> simp [Walk.hit, delta, hz, hij, Ne.symm]
      simp [hh]
    rw [(g.summable_image wind i j).tsum_add
        ((summable_sum (s := Finset.univ) (fun k _ => hs k)).div_const _),
      tsum_div_const, Summable.tsum_finsetSum (fun k _ => hs k)] at he
    simp only [hrow] at he
    exact he
  funext i j
  have he := g.injective ((hsum j).trans (g.solve (G.delta j)).symm)
  exact ((Equiv.addRight (offset i j)).tsum_eq (g.image wind i j)).trans (congrFun he i)

end Mesh.Valid

namespace TimeLift

variable {N : ℕ}

/-- A deterministic nearest lift. At a tie keep the displayed period. -/
def winding (t u : ZMod N) : ℤ :=
  if 2 * u.val > 2 * t.val + N then -1
  else if 2 * t.val > 2 * u.val + N then 1 else 0

def displacement (t u : ZMod N) : ℤ := (u.val : ℤ) - t.val + winding t u * N

theorem nearest [NeZero N] (t u : ZMod N) : 2 * |displacement t u| ≤ (N : ℤ) := by
  have ht := ZMod.val_lt t
  have hu := ZMod.val_lt u
  unfold displacement winding
  split_ifs <;> rw [abs_eq_max_neg] <;> omega

theorem symmetric (t u : ZMod N) : winding t u = -winding u t := by
  unfold winding
  split_ifs <;> omega

theorem self (t : ZMod N) : winding t t = 0 := by
  have := symmetric t t
  omega

theorem forward [NeZero N] (hn : 3 ≤ N) (t : ZMod N) : displacement t (t + 1) = 1 := by
  have ht := ZMod.val_lt t
  unfold displacement winding
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  by_cases he : t.val + 1 < N
  · rw [Nat.mod_eq_of_lt he]
    split_ifs <;> omega
  · rw [show t.val + 1 = N by omega, Nat.mod_self]
    split_ifs <;> omega

theorem backward [NeZero N] (hn : 3 ≤ N) (t : ZMod N) : displacement t (t - 1) = -1 := by
  have he := forward hn (t-1)
  rw [sub_add_cancel, displacement] at he
  rw [displacement, symmetric]
  linarith

variable {ι : Type*} [Fintype ι] [NeZero N] {G : Mesh (ZMod N × ι)}

def edges (i j : ZMod N × ι) := winding i.1 j.1

def line (g : G.Valid) := g.reference edges edges

theorem periodization (g : G.Valid) : (line g).periodic = g.C := g.periodized edges edges

theorem diagonal (g : G.Valid) (i : ZMod N × ι) :
    (line g).F i i 0 = (g.cover edges).prob (i,0) (i,0) / G.w i := by
  simp [line, Mesh.Valid.reference, Mesh.Valid.image, edges, self]

end TimeLift

end Ordered.Charts
