-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Star.Int
public import Ordered.Proofs.Mean
public import QuarticField.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical

/-! Shortest periodic displacements and lattice shells, adapted from
G's QuarticField/PeriodicGeometry.lean and QuarticField/Shells.lean
(Copyright Dave Goel 2026, Apache-2.0). Here we sum the inverse distance
itself, with the lattice-volume factor included. -/

namespace Lattice
open Finset
variable {n s : ℕ}

theorem long (n s : ℕ) : 4 ≤ period n s := by
  exact Nat.mul_le_mul (show 2 ≤ side s by unfold side; omega)
    (Nat.le_self_pow (by omega : n+1 ≠ 0) 2)

theorem mesh_period (n s : ℕ) : mesh n * (period n s : ℝ) = side s := by
  rw [period, mesh]
  push_cast
  rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]

/-- Euclidean distance using shortest periodic displacements in each coordinate. -/
def axis (z : ZMod (period n s)) := mesh n * (z.valMinAbs.natAbs : ℝ)

def sqDist (x y : Torus n s) := ∑ i, axis (x i - y i) ^ 2

def distance (x y : Torus n s) := Real.sqrt (sqDist x y)

def cube (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ)

def radius (x : Site) := Finset.univ.sup fun i => (x i).natAbs

theorem mem_cube (x : Site) (r : ℕ) : x ∈ cube r ↔ radius x ≤ r := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, radius, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i => by omega

theorem cube_card (r : ℕ) : (cube r).card = (2*r+1)^3 := by
  simp only [cube, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

variable {I : Type} [Fintype I]

theorem shell_card (f : I → Site) (hf : Function.Injective f) (r : ℕ) :
    (Finset.univ.filter fun y => radius (f y) = r).card ≤ 26 * (r+1)^2 := by
  cases r with
  | zero =>
    refine (card_le_card_of_injOn (t := cube 0) f ?_ hf.injOn).trans ?_
    · exact fun y h => (mem_cube _ _).mpr (mem_filter.mp h).2.le
    · rw [cube_card]; norm_num
  | succ r =>
    have sub : cube r ⊆ cube (r+1) := fun x hx =>
      (mem_cube _ _).mpr ((mem_cube _ _).mp hx |>.trans (Nat.le_succ _))
    refine (card_le_card_of_injOn (t := cube (r+1) \ cube r) f ?_ hf.injOn).trans ?_
    · intro y h
      have he := (mem_filter.mp h).2
      simp only [Finset.mem_coe, Finset.mem_sdiff, mem_cube, he]
      omega
    · rw [card_sdiff_of_subset sub, cube_card, cube_card, Nat.sub_le_iff_le_add]
      nlinarith [Nat.zero_le (r^2), Nat.zero_le r]

def lift (x y : Torus n s) : Site := fun i => (x i - y i).valMinAbs

theorem lift_inj (x : Torus n s) : Function.Injective (lift x) := by
  intro y z h
  funext i
  have he : x i - y i = x i - z i := ZMod.valMinAbs_inj.mp (congrFun h i)
  exact sub_right_inj.mp he

theorem radius_lt (x y : Torus n s) : radius (lift x y) < period n s := by
  have he : radius (lift x y) ≤ period n s / 2 :=
    Finset.sup_le fun i _ => ZMod.natAbs_valMinAbs_le (x i - y i)
  have := long n s
  omega

theorem radius_distance (x y : Torus n s) : mesh n * (radius (lift x y) : ℝ) ≤ distance x y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (lift x y i).natAbs)
  unfold radius
  rw [hi]
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f := fun j => axis (x j - y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The row of a positive periodic kernel satisfying Lemma 3.1 has
bounded lattice-volume integral at fixed physical side length. The r=0
shell includes coincident points. -/
theorem row_sum (x : Torus n s) (f : Torus n s → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, 0 ≤ f y) (hb : ∀ y, f y * (distance x y + mesh n) ≤ C) :
    mesh n ^ 3 * (∑ y, f y) ≤ 26 * C * (side s : ℝ)^2 := by
  have ha := mesh_pos n
  let g := fun y => radius (lift x y)
  have hs (r : ℕ) (hr : r ∈ Finset.range (period n s)) :
      mesh n ^ 3 * (∑ y ∈ Finset.univ.filter (fun z => g z = r), f y) ≤
        26 * C * mesh n ^ 2 * (period n s : ℝ) := by
    let a := mesh n
    let t := (r : ℝ) + 1
    have ht : 0 < t := by unfold t; positivity
    have ha' : 0 < a := ha
    have hp : t ≤ (period n s : ℝ) := by
      unfold t
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    calc
      _ ≤ a^3 * (∑ _y ∈ Finset.univ.filter (fun z => g z = r), C / (a*t)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy =>
          (le_div_iff₀ (mul_pos ha' ht)).mpr ?_) (pow_pos ha _).le
        have he := (mem_filter.mp hy).2
        have hd : a*t ≤ distance x y + mesh n := by
          unfold t
          rw [← he, mul_add, mul_one]
          exact add_le_add (radius_distance x y) le_rfl
        exact (mul_le_mul_of_nonneg_left hd (hf y)).trans (hb y)
      _ ≤ a^3 * ((26 * t^2) * (C / (a*t))) := by
        rw [sum_const, nsmul_eq_mul]
        have hc : ((Finset.univ.filter fun z => g z = r).card : ℝ) ≤ 26 * t^2 := by
          unfold t g
          exact_mod_cast shell_card (lift x) (lift_inj x) r
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity))
          (pow_pos ha' _).le
      _ = 26 * C * a^2 * t := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hg (y : Torus n s) (_ : y ∈ Finset.univ) : g y ∈ Finset.range (period n s) :=
    mem_range.mpr (radius_lt x y)
  rw [← sum_fiberwise_of_maps_to hg f, mul_sum]
  refine (sum_le_sum hs).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mesh_period n s]
  ring

theorem mesh_volume (n s : ℕ) :
    mesh n ^ 3 * (Fintype.card (Torus n s) : ℝ) = (side s : ℝ) ^ 3 := by
  simp only [Torus, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [← mul_pow, mesh_period]

/-- One representative of each residue class in the centered chart. -/
def rep (x : Torus n s) : Site := fun i => (x i).valMinAbs

def wrap (n s : ℕ) (k : Site) : Torus n s := fun i => k i

theorem wrap_rep (x : Torus n s) : wrap n s (rep x) = x := by
  funext i
  exact ZMod.coe_valMinAbs (x i)

theorem rep_wrap (hs : 2 < side s) {k : Site} (hk : ‖point n k‖ ≤ 1) :
    rep (wrap n s k) = k := by
  funext i
  have hb := (norm_le_pi_norm (point n k) i).trans hk
  change ‖mesh n * (k i : ℝ)‖ ≤ 1 at hb
  rw [Real.norm_eq_abs, abs_le] at hb
  have hL : 2 < mesh n * (period n s : ℝ) := by
    rw [mesh_period]
    exact_mod_cast hs
  have hl : -(period n s : ℝ) < (k i : ℝ) * 2 := by
    apply lt_of_mul_lt_mul_left _ (mesh_pos n).le
    linarith
  have hu : (k i : ℝ) * 2 ≤ (period n s : ℝ) := by
    apply le_of_mul_le_mul_left _ (mesh_pos n)
    linarith
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨rfl,by exact_mod_cast hl,by exact_mod_cast hu⟩

/-- There is no wrapping multiplicity on the unit cube when L > 2. -/
theorem field_sum (hs : 2 < side s) (f : Test)
    (hf : tsupport f ⊆ Metric.closedBall (0 : Space) 1) (φ : Torus n s → ℝ) :
    torusField n s φ f = mesh n^3 * ∑ x, f (point n (rep x)) * φ x := by
  let F := fun k : Site => f (point n k) * φ (wrap n s k)
  have hi : Function.Injective (rep (n := n) (s := s)) := Function.LeftInverse.injective wrap_rep
  have hzero (k : Site) (hk : k ∉ Finset.univ.image (rep (n := n) (s := s))) : F k = 0 := by
    suffices f (point n k) = 0 by simp [F,this]
    by_contra hn
    have hpt : ‖point n k‖ ≤ 1 := by
      simpa [Metric.mem_closedBall] using hf (subset_tsupport _ hn)
    exact hk (mem_image.mpr ⟨wrap n s k,mem_univ _,rep_wrap hs hpt⟩)
  change mesh n ^ 3 * (∑' k, F k) = _
  rw [tsum_eq_sum hzero, sum_image hi.injOn]
  simp only [F, wrap_rep]

end Lattice
end Ordered.Mean
end
