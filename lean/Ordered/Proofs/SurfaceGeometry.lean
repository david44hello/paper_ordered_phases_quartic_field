-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model
public import Ordered.Proofs.ComparisonCut
public import Mathlib.Algebra.Order.Star.Int

/-! The open intermediate cube, its nearest exterior neighbours, and
a cover of the inner boundary layer by six grids on the faces.
The grid has 24 L² centres before coincidences are removed. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Ordered.Comparison

variable {n s : ℕ} {B : Finset Site} {x y : Site}

def inner (s : ℕ) := Metric.ball (0 : Space) ((side s : ℝ)/4)

def Middle (n s : ℕ) (B : Finset Site) : Prop :=
  ∀ x, x ∈ B ↔ ‖point n x‖ < 3*(side s : ℝ)/8

def Core (n s : ℕ) (x : Site) := ‖point n x‖ < (side s : ℝ)/4 - mesh n

def Layer (n s : ℕ) (x : Site) := point n x ∈ inner s ∧ ¬Core n s x

theorem mem_inner : point n x ∈ inner s ↔ ‖point n x‖ < (side s : ℝ)/4 := by
  simp [inner, Metric.mem_ball]

theorem fine : ∀ᶠ n in atTop, mesh n ≤ 1/8 := by
  have h : Tendsto mesh atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
  exact h.eventually (ge_mem_nhds (by norm_num))

theorem step_norm (he : adj x y) (n : ℕ) : ‖point n y‖ ≤ ‖point n x‖ + mesh n := by
  have ha := mesh_pos n
  refine (norm_le_norm_add_norm_sub' (point n y) (point n x)).trans
    (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg ha.le).mpr ?_))
  obtain ⟨k,hk,ho⟩ := he
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  by_cases hi : i = k
  · subst i
    rcases hk with h|h <;> simp [point,h,mul_add,mul_sub,abs_of_pos ha]
  · simp [point,ho i hi,ha.le]

theorem core_inner (h : Core n s x) : point n x ∈ inner s :=
  mem_inner.mpr (h.trans (sub_lt_self _ (mesh_pos n)))

theorem core_step (h : Core n s x) (he : adj x y) : point n y ∈ inner s :=
  mem_inner.mpr ((step_norm he n).trans_lt (lt_sub_iff_add_lt.mp h))

-- Neighbour descriptions adapted from QuarticField.Shifted and
-- QuarticField.TorusChart (the author's earlier library, Dave Goel, Apache-2.0).
theorem boundary (hx : x ∈ B) (hy : y ∉ B) (ha : adj x y) :
    y ∈ exteriorSites B := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,?_⟩,hy⟩
  obtain ⟨i,hi,h⟩ := ha
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hi with hi|hi
  · left
    ext j
    by_cases hj : j = i
    · subst j; simp [QuarticField.shift,hi]
    · simp [QuarticField.shift,hj,h _ hj]
  · right
    ext j
    by_cases hj : j = i
    · subst j; simp [QuarticField.shift,hi,sub_eq_add_neg]
    · simp [QuarticField.shift,hj,h _ hj]

theorem exterior_neighbor (hy : y ∈ exteriorSites B) : ∃ x ∈ B, adj x y := by
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hy).1
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
  refine ⟨i,hi,k,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl <;> simp [QuarticField.shift,sub_eq_add_neg]

theorem residue_inj (hx : ‖point n x‖ < (side s : ℝ)/2)
    (hy : ‖point n y‖ < (side s : ℝ)/2) (he : residue n s x = residue n s y) : x = y := by
  obtain ⟨k,hk⟩ := point_of_residue_eq he
  funext i
  have h₁ := (norm_le_pi_norm (point n x) i).trans_lt hx
  have h₂ := (norm_le_pi_norm (point n y) i).trans_lt hy
  rw [Real.norm_eq_abs,abs_lt] at h₁ h₂
  have hi : point n x i = point n y i + (side s : ℝ) * k i := congrFun hk i
  have hp : 0 < (side s : ℝ) := by unfold side; positivity
  have hk0 : k i = 0 := by
    obtain h|h|h := lt_trichotomy (k i) 0
    · have hle : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left hle hp.le]
    · exact h
    · have hle : (1:ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by omega)
      linarith [mul_le_mul_of_nonneg_left hle hp.le]
  rw [hk0,Int.cast_zero,mul_zero,add_zero] at hi
  exact_mod_cast mul_left_cancel₀ (mesh_pos n).ne'
    (show mesh n * (x i : ℝ) = mesh n * (y i : ℝ) from hi)

theorem exists_middle (n s : ℕ) : ∃ B, Middle n s B := by
  let U := {x : Site | ‖point n x‖ < 3*(side s : ℝ)/8}
  have h : U.Finite := by
    refine Set.Finite.of_finite_image (Set.toFinite (residue n s '' U)) ?_
    intro x hx y hy
    have hlt : 3*(side s : ℝ)/8 < (side s : ℝ)/2 := by
      have : 0 < (side s : ℝ) := by unfold side; positivity
      linarith
    exact residue_inj (lt_trans hx hlt) (lt_trans hy hlt)
  exact ⟨h.toFinset, fun _ => h.mem_toFinset⟩

theorem Middle.inner_subset (h : Middle n s B) (hx : point n x ∈ inner s) : x ∈ B :=
  (h x).mpr ((mem_inner.mp hx).trans_le (by linarith [Nat.cast_nonneg (α := ℝ) (side s)]))

theorem Middle.fits (h : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (hx : x ∈ B) : ‖point n x‖ + mesh n < (side s : ℝ)/2 := by
  linarith [(h x).mp hx]

theorem Middle.buffer (h : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (hx : x ∈ B ∪ exteriorSites B) : ‖point n x‖ < (side s : ℝ)/2 := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (lt_add_of_pos_right _ (mesh_pos n)).trans (h.fits hs hn hx)
  obtain ⟨y,hy,he⟩ := exterior_neighbor hx
  exact (step_norm he n).trans_lt (h.fits hs hn hy)

theorem Middle.card (h : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8) :
    (B ∪ exteriorSites B).card ≤ Fintype.card (Torus n s) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun x : ↥(B ∪ exteriorSites B) => residue n s x.val)
    (fun i j he => Subtype.ext (residue_inj (h.buffer hs hn i.property)
      (h.buffer hs hn j.property) he))

abbrev FaceIndex (L : ℕ) := Fin 3 × Bool × (Fin 2 → Fin (2*L))

def centre (L : ℕ) (u : FaceIndex L) : Space :=
  Fin.insertNth (α := fun _ => ℝ) u.1 (if u.2.1 then (L:ℝ)/4 else -(L:ℝ)/4)
    (fun j => ((u.2.2 j).val + (1/2:ℝ) - L)/4)

def faces (L : ℕ) := Finset.univ.image (centre L)

theorem faces_card (L : ℕ) : ((faces L).card : ℝ) ≤ 24 * (L:ℝ)^2 := by
  have h : (faces L).card ≤ Fintype.card (FaceIndex L) :=
    Finset.card_image_le.trans_eq (Finset.card_univ)
  refine (Nat.cast_le.mpr h).trans_eq ?_
  simp [FaceIndex]
  ring

theorem norm_centre {L : ℕ} (u : FaceIndex L) : ‖centre L u‖ ≤ (L:ℝ)/4 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rcases Fin.eq_self_or_eq_succAbove u.1 i with rfl|⟨j,rfl⟩
  · rw [centre,Fin.insertNth_apply_same,Real.norm_eq_abs]
    split <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) L]
  · rw [centre,Fin.insertNth_apply_succAbove,Real.norm_eq_abs,abs_le]
    have hh' : ((u.2.2 j).val : ℝ) + 1 ≤ 2*L := by
      exact_mod_cast (show (u.2.2 j).val + 1 ≤ 2*L from (u.2.2 j).isLt)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u.2.2 j).val]

theorem faces_cover (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8) (hx : Layer n s x) :
    ∃ c ∈ faces (side s), dist (point n x) c ≤ 1/8 := by
  let L := side s
  let z := point n x
  have hsmall : ∀ i, |z i| < (L:ℝ)/4 := fun i =>
    (Real.norm_eq_abs _).symm.trans_lt ((norm_le_pi_norm z i).trans_lt (mem_inner.mp hx.1))
  have hlarge : ¬∀ i, ‖z i‖ < (L:ℝ)/4 - mesh n := by
    have hp : 0 < (L:ℝ)/4 - mesh n := by unfold L; linarith
    rw [← pi_norm_lt_iff hp]
    exact hx.2
  obtain ⟨k,hk⟩ := not_forall.mp hlarge
  rw [Real.norm_eq_abs,not_lt] at hk
  have hgrid (i : Fin 3) : ∃ j : Fin (2*L), |z i - ((j.val:ℝ) + 1/2 - L)/4| ≤ 1/8 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (hsmall i)
    have hp : 0 ≤ 4 * z i + L := by linarith
    have hj : ⌊4*z i + L⌋₊ < 2*L := by
      rw [Nat.floor_lt hp]
      push_cast
      linarith
    refine ⟨⟨_,hj⟩,?_⟩
    rw [abs_le]
    dsimp only
    constructor <;> linarith [Nat.floor_le hp,Nat.lt_floor_add_one (4*z i + L)]
  choose q hq using hgrid
  let u : FaceIndex L := (k,decide (0 ≤ z k),fun j => q (k.succAbove j))
  refine ⟨centre L u, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  change dist z (centre L u) ≤ _
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j,rfl⟩
  · simp only [centre,u,Fin.insertNth_apply_same,decide_eq_true_eq]
    split
    · rename_i h
      rw [abs_of_nonneg h] at hk
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp (hsmall i)).2]
    · rename_i h
      rw [abs_of_neg (not_le.mp h)] at hk
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp (hsmall i)).1]
  · simp only [centre,u,Fin.insertNth_apply_succAbove]
    exact hq _

/-- Any lift within 1/4 of a closed covering cube is still free.
This checks separation in the periodic metric, including the seams. -/
theorem faces_buffer (h : Middle n s B) (hs : 8 ≤ (side s : ℝ))
    (c : Space) (hc : c ∈ faces (side s)) (z : Site) (hz : dist (point n z) c ≤ 3/8) :
    z ∈ B := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
  apply (h z).mpr
  rw [dist_eq_norm] at hz
  linarith [norm_centre u,norm_le_norm_add_norm_sub' (point n z) (centre (side s) u)]

end Ordered.Surface
end
