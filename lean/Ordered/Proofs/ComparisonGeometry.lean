-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Std.Tactic.BVDecide.Normalize.Prop
public import Ordered.Proofs.Interior
public import Aesop.Main

/-! Section 25. Euclidean balls, collar packing, and the lattice sup norm. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
namespace Ordered.Comparison

variable {s₀ s : ℕ} {R w : ℝ}

section Geometry

theorem mem_B {x : Space} {r : ℝ} : x ∈ B r ↔ ‖coord.symm x‖ < r := by
  simp [B, ball, Metric.mem_ball]

theorem mem_closure_B {x : Space} {r : ℝ} (hr : 0 < r) :
    x ∈ closure (B r) ↔ ‖coord.symm x‖ ≤ r := by
  change x ∈ closure (coord.symm.toHomeomorph ⁻¹' Metric.ball 0 r) ↔ _
  rw [← Homeomorph.preimage_closure, closure_ball 0 hr.ne', mem_preimage,
    Metric.mem_closedBall, dist_zero_right]
  rfl

theorem frontier_B_norm {x : Space} {r : ℝ} (hr : 0 < r) (hx : x ∈ frontier (B r)) :
    ‖coord.symm x‖ = r := by
  rw [frontier, (isOpen_ball 0 r).interior_eq] at hx
  exact le_antisymm ((mem_closure_B hr).mp hx.1) (not_lt.mp (mt mem_B.mpr hx.2))

theorem norm_coord_le (x : E) : ‖coord x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => PiLp.norm_apply_le x i

theorem norm_le_euclidean (x : Space) : ‖x‖ ≤ ‖coord.symm x‖ := by
  simpa using norm_coord_le (coord.symm x)

theorem B_subset_cube (r : ℝ) : B r ⊆ Metric.ball (0 : Space) r := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_euclidean x).trans_lt (mem_B.mp hx)

/-- The squared Euclidean radius is a global defining function up to an additive
constant. Its derivative at a boundary point is nonzero on the radial vector. -/
theorem boundedDomain_B {r : ℝ} (hr : 0 < r) : BoundedDomain (B r) := by
  refine ⟨⟨isOpen_ball 0 _, ?_⟩, Metric.isBounded_ball.subset (B_subset_cube r)⟩
  intro x hx
  have hnorm := frontier_B_norm hr hx
  refine ⟨fun y => ‖coord.symm y‖ ^ 2 - r^2, univ, univ_mem,
    ((coord.symm.contDiff.norm_sq ℝ).sub contDiff_const).contDiffOn, by simp [hnorm],
    ?_, fun y _ => ?_⟩
  · have hd : HasFDerivAt coord.symm coord.symm.toContinuousLinearMap x :=
      coord.symm.toContinuousLinearMap.hasFDerivAt
    rw [(hd.norm_sq.sub_const (r^2)).fderiv]
    intro hzero
    have h := DFunLike.congr_fun hzero x
    simp [two_smul, innerSL_apply_apply, hnorm] at h
    nlinarith
  · rw [mem_B, sub_neg, sq_lt_sq₀ (norm_nonneg _) hr.le]

theorem encloses_B (hr : 0 < R) (hs : 64 * R ≤ (side s : ℝ)) :
    Encloses (B (7*R)) s := by
  refine ⟨0, ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_euclidean x).trans_lt
    (((mem_closure_B (by positivity)).mp hx).trans_lt (by linarith))

/-- An open collar in the physical Euclidean metric, expressed in lattice coordinates. -/
def collar (R : ℝ) : Set Space :=
  {x | 7*R < ‖coord.symm x‖ ∧ ‖coord.symm x‖ < 7*R + 1/4}

theorem collar_eq (hr : 0 < R) :
    collar R = exterior (B (7*R)) ∩ B (7*R + 1/4) := by
  ext x
  simp only [collar, exterior, mem_ofPred_eq, mem_inter_iff, mem_compl_iff,
    mem_closure_B (show 0 < 7*R by positivity), not_le, mem_B]

end Geometry

/-- Select an even power of two at the physical scale, above the cutoff
once R is large. The bound is independent of the finite-ball law. -/
theorem dyadic_side (hr : 1 ≤ R) (hcut : (s₀ : ℝ) ≤ R) :
    ∃ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) ∧ 64*R ≤ (side s : ℝ) ∧ (side s : ℝ) ≤ 128*R := by
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near (show 1 ≤ 64*R by linarith)
    (show (1 : ℝ) < 2 by norm_num)
  rw [pow_succ] at hhi
  have hj : s₀ < 2 ^ j := by
    exact_mod_cast (show (s₀ : ℝ) < 2^j by linarith)
  have he : side (2^j - 1) = 2^(j+1) := by
    rw [side, Nat.sub_add_cancel (by omega), pow_succ, mul_comm]
  refine ⟨2^j - 1, by omega, ⟨j+1, he⟩, ?_⟩
  rw [he]
  push_cast
  rw [pow_succ]
  constructor <;> linarith

/-- Conversion of a lattice distance to a physical Euclidean distance.
The factor 2 is a convenient upper bound for the square root of 3. -/
theorem euclidean_le_twice (x : Space) : ‖coord.symm x‖ ≤ 2 * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have h (i : Fin 3) : ‖coord.symm x i‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
  rw [Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]

section Packing

/-- Centers lie in the physical collar. The open Euclidean balls used
for packing have half the radius of the eventual covering cubes. -/
def Packed (R w : ℝ) (F : Finset E) : Prop :=
  (∀ x ∈ F, coord x ∈ collar R) ∧
    Set.PairwiseDisjoint (F : Set E) (fun x => Metric.ball x (w / 4))

/-- For R ≥ 1, the difference of the cubes of 7R ± 1/2 is at most 148R².
The common factor from the volume of a Euclidean unit ball cancels. -/
def coverCost (w : ℝ) : ℝ := 148 / (w / 4)^3

private theorem real_ball (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r^3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

theorem Packed.card_le {F : Finset E} (hF : Packed R w F)
    (hr : 1 ≤ R) (hw : 0 < w) (hw' : w ≤ 1/4) :
    (F.card : ℝ) ≤ coverCost w * R^2 := by
  let A := Metric.ball (0 : E) (7*R+1/2)
  let B' := Metric.ball (0 : E) (7*R-1/2)
  have hsub : (⋃ z ∈ F, Metric.ball z (w/4)) ⊆ A \ B' := by
    intro x hx
    obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp hx
    have hnorm := hF.1 z hz
    simp only [collar, mem_ofPred_eq, ContinuousLinearEquiv.symm_apply_apply] at hnorm
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have hb := abs_lt.mp ((abs_norm_sub_norm_le x z).trans_lt hdist)
    simp only [A, B', Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
    constructor <;> linarith
  have hvol := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset measure_ball_ne_top)
  have hBA : B' ⊆ A := Metric.ball_subset_ball (by linarith)
  rw [measureReal_sdiff hBA Metric.isOpen_ball.measurableSet,
    measureReal_biUnion_finset hF.2 (fun _ _ => Metric.isOpen_ball.measurableSet)] at hvol
  simp only [A, B', real_ball _ (show 0 ≤ w/4 by positivity),
    real_ball _ (show 0 ≤ 7*R+1/2 by linarith),
    real_ball _ (show 0 ≤ 7*R-1/2 by linarith), Finset.sum_const, nsmul_eq_mul] at hvol
  have ha : (F.card : ℝ) * (w/4)^3 ≤ (7*R+1/2)^3 - (7*R-1/2)^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.pi*4/3 by positivity)
    rw [sub_mul, mul_assoc]
    exact hvol
  rw [coverCost, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact ha.trans (by nlinarith)

/-- A packing of maximum cardinality covers after doubling the radius.
Passing from Euclidean balls to cubes only enlarges the cover. -/
theorem packed_cover (hr : 1 ≤ R) (hw : 0 < w) (hw' : w ≤ 1/4) :
    ∃ F : Finset E, Packed R w F ∧
      ∀ x ∈ collar R, ∃ z ∈ F, x ∈ Metric.ball (coord z) (w/2) := by
  classical
  let S := {n : ℕ | ∃ F : Finset E, Packed R w F ∧ F.card = n}
  have hne : S.Nonempty := ⟨0, ∅, by simp [Packed]⟩
  have hb : BddAbove S := by
    obtain ⟨m, hm⟩ := exists_nat_gt (coverCost w * R^2)
    refine ⟨m, ?_⟩
    rintro n ⟨F, hF, rfl⟩
    exact_mod_cast ((hF.card_le hr hw hw').trans hm.le)
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hne hb
  refine ⟨F, hF, ?_⟩
  intro x hx
  by_contra! hmiss
  let y := coord.symm x
  have hfar (z : E) (hz : z ∈ F) : w/2 ≤ dist y z := by
    have h := mt Metric.mem_ball.mpr (hmiss z hz)
    refine (le_of_not_gt h).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    simpa [y] using norm_coord_le (y - z)
  have hy : y ∉ F := by
    intro hy
    have hh := hfar y hy
    rw [dist_self] at hh
    linarith
  have hmore : Packed R w (insert y F) := by
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [y] using hx
      · exact hF.1 z hz
    · rw [Finset.coe_insert]
      exact hF.2.insert fun z hz _ => Metric.ball_disjoint_ball (by linarith [hfar z hz])
  have hle : (insert y F).card ≤ sSup S := le_csSup hb ⟨_, hmore, rfl⟩
  rw [Finset.card_insert_of_notMem hy, hcard] at hle
  omega

end Packing

/-- Geometry at side w for a cut torus estimate. Separation holds in the
maximum norm, including across the periodic seam. -/
structure CubeCover (s : ℕ) (R w : ℝ) (F : Finset E) : Prop where
  cover : ∀ x ∈ collar R, ∃ z ∈ F, x ∈ Metric.ball (coord z) (w/2)
  centers : ∀ z ∈ F, coord z ∈ collar R
  chart : ∀ z ∈ F, Metric.closedBall (coord z) (w/2) ⊆ QuarticField.chart s
  separated : ∀ z ∈ F, ∀ x ∈ Metric.closedBall (coord z) (w/2), ∀ y ∈ B (5*R),
    ∀ k : Site, w ≤ dist (fun i => x i + (side s : ℝ) * k i) y

private theorem norm_period (k : Site) (hk : k ≠ 0) (s : ℕ) :
    (side s : ℝ) ≤ ‖(fun i => (side s : ℝ) * k i : Space)‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! hh
    exact hk (funext hh)
  have hlo : (1 : ℝ) ≤ |(k i : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k i| by have := abs_pos.mpr hi; omega)
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlo

theorem cube_cover (hr : 1 ≤ R) (hw : 0 < w) (hw' : w ≤ 1/4)
    (hs : 64*R ≤ (side s : ℝ)) :
    ∃ F : Finset E, CubeCover s R w F ∧ (F.card : ℝ) ≤ coverCost w * R^2 := by
  obtain ⟨F, hf, hcover⟩ := packed_cover hr hw hw'
  have hb : ∀ z ∈ F, ∀ x ∈ Metric.closedBall (coord z) (w/2), ‖x‖ ≤ 8*R := by
    intro z hz x hx
    have h := (norm_le_euclidean (coord z)).trans_lt (hf.1 z hz).2
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    linarith [norm_sub_norm_le x (coord z)]
  refine ⟨F, ⟨hcover, hf.1, ?_, ?_⟩, hf.card_le hr hw hw'⟩
  · intro z hz x hx
    rw [QuarticField.chart, Metric.mem_ball, dist_zero_right]
    linarith [hb z hz x hx]
  intro z hz x hx y hy k
  by_cases hk : k = 0
  · simp only [hk, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, dist_eq_norm]
    have e := euclidean_le_twice (coord z - y)
    rw [map_sub] at e
    have hdist := norm_sub_norm_le (coord.symm (coord z)) (coord.symm y)
    have he := dist_triangle (coord z) x y
    rw [dist_comm (coord z) x, dist_eq_norm, dist_eq_norm, dist_eq_norm] at he
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    linarith [(hf.1 z hz).1, mem_B.mp hy]
  · let v : Space := fun i => (side s : ℝ) * k i
    change w ≤ dist (x + v) y
    rw [dist_eq_norm]
    have h' := norm_sub_norm_le v (-x)
    rw [sub_neg_eq_add, add_comm v x, norm_neg] at h'
    have hv : (side s : ℝ) ≤ ‖v‖ := norm_period k hk s
    linarith [hb z hz x hx, (norm_le_euclidean y).trans_lt (mem_B.mp hy),
      norm_sub_norm_le (x + v) y]

end Ordered.Comparison
end
