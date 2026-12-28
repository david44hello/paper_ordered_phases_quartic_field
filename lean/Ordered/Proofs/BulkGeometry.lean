-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Surface
public import Ordered.Proofs.Slabs
public import Ordered.Proofs.SurfaceChart

/-! Section 17, two separating layers in the physical Euclidean metric.
We observe the open annulus, resample all of it and read the spins just
outside it. Periodic separation is checked for every lift. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

open Ordered.Comparison Ordered.Surface Ordered.Surface.Split

variable {n s : ℕ} {R : ℝ} {D : Finset Site} {i j : Site}

/-- The sites on which the conditional equation is cubic. -/
def Window (n : ℕ) (R : ℝ) (D : Finset Site) : Prop :=
  ∀ i, i ∈ D ↔ ‖coord.symm (point n i)‖ ∈ Ioo (8/5*R) (4*R)

def Seen (n : ℕ) (R : ℝ) (i : Site) := point n i ∈ annulus 0 R

theorem seen_iff : Seen n R i ↔
    19/10*R < ‖coord.symm (point n i)‖ ∧ ‖coord.symm (point n i)‖ < 31/10*R := by
  simp [Seen, annulus]

/-- Inner and outer exterior neighbours of the observation annulus. -/
def Separators (n : ℕ) (R : ℝ) (j : Site) :=
  ¬Seen n R j ∧ ∃ i, Seen n R i ∧ adj i j

theorem mesh_small : ∀ᶠ n in atTop, mesh n ≤ 1/32 := by
  have h : Tendsto mesh atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
  exact h.eventually (ge_mem_nhds (by norm_num))

theorem radial_dist (x y : Space) :
    |‖coord.symm x‖ - ‖coord.symm y‖| ≤ 2 * dist x y := by
  have h := euclidean_le_twice (x-y)
  rw [map_sub] at h
  exact (abs_norm_sub_norm_le _ _).trans h

theorem radial_step (e : adj i j) (n : ℕ) :
    |‖coord.symm (point n j)‖ - ‖coord.symm (point n i)‖| ≤ 2 * mesh n := by
  apply (radial_dist _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mesh_pos n).le]
  obtain ⟨k,hk,ho⟩ := e
  intro l
  rw [Pi.sub_apply,Real.norm_eq_abs]
  by_cases hl : l = k
  · subst l
    rcases hk with h|h <;> simp [point,h,mul_add,mul_sub,abs_of_pos (mesh_pos n)]
  · simp [point,ho l hl,(mesh_pos n).le]

theorem exists_window (n : ℕ) (R : ℝ) : ∃ D, Window n R D := by
  obtain ⟨s,hs⟩ := exists_nat_gt (4*R)
  have hs' : 4*R < (side s : ℝ)/2 := by unfold side; push_cast; linarith
  let U := {i : Site | ‖coord.symm (point n i)‖ ∈ Ioo (8/5*R) (4*R)}
  have h : U.Finite := by
    refine Set.Finite.of_finite_image (Set.toFinite (residue n s '' U)) ?_
    intro i hi j hj
    exact residue_inj ((norm_le_euclidean _).trans_lt (hi.2.trans hs'))
      ((norm_le_euclidean _).trans_lt (hj.2.trans hs'))
  exact ⟨h.toFinset, fun _ => h.mem_toFinset⟩

theorem Window.contains (w : Window n R D) (hR : 4 ≤ R) (hi : Seen n R i) : i ∈ D := by
  obtain ⟨a,b⟩ := seen_iff.mp hi
  exact (w i).mpr ⟨by linarith, by linarith⟩

theorem Window.neighbor (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (hi : Seen n R i) (he : adj i j) : j ∈ D := by
  obtain ⟨a,b⟩ := seen_iff.mp hi
  obtain ⟨c,d⟩ := abs_le.mp (radial_step he n)
  exact (w j).mpr ⟨by linarith, by linarith⟩

/-- Even the outside nearest neighbours lie in the prescribed mass region. -/
theorem Window.physical (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (hi : i ∈ D ∪ exteriorSites D) :
    ‖coord.symm (point n i)‖ ∈ Ioo (29/20*R) (83/20*R) := by
  rcases Finset.mem_union.mp hi with hi | hi
  · obtain ⟨a,b⟩ := (w i).mp hi
    exact ⟨by linarith,by linarith⟩
  obtain ⟨j,hj,he⟩ := exterior_neighbor hi
  obtain ⟨a,b⟩ := (w j).mp hj
  obtain ⟨c,d⟩ := abs_le.mp (radial_step he n)
  exact ⟨by linarith,by linarith⟩

theorem Window.fits (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (hs : 64*R ≤ (side s : ℝ)) : Periodic.Fits n s D :=
  fun _ hi => (norm_le_euclidean _).trans_lt
    ((w.physical hR hn hi).2.trans (by linarith))

theorem site_count (fit : Periodic.Fits n s D) :
    (D ∪ exteriorSites D).card ≤ Fintype.card (Torus n s) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (fun x : ↥(D ∪ exteriorSites D) => residue n s x.val)
    (fun i j he => Subtype.ext (residue_inj (fit _ i.property) (fit _ j.property) he))

/-- Use the Section 25 collar packing centered on a prescribed radius. -/
def band (r : ℝ) := collar ((r - 1/8)/7)

theorem mem_band {x : Space} {r : ℝ} :
    x ∈ band r ↔ r - 1/8 < ‖coord.symm x‖ ∧ ‖coord.symm x‖ < r + 1/8 := by
  unfold band collar
  simp only [mem_ofPred_eq]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem separator_bands (hn : mesh n ≤ 1/32) (hj : Separators n R j) :
    point n j ∈ band (19/10*R) ∪ band (31/10*R) := by
  obtain ⟨hj,i,hi,he⟩ := hj
  obtain ⟨a,b⟩ := seen_iff.mp hi
  obtain ⟨c,d⟩ := abs_le.mp (radial_step he n)
  rw [seen_iff] at hj
  by_cases h : 19/10*R < ‖coord.symm (point n j)‖
  · have := not_lt.mp (fun h' => hj ⟨h,h'⟩)
    exact .inr (mem_band.mpr ⟨by linarith,by linarith⟩)
  · exact .inl (mem_band.mpr ⟨by linarith,by linarith⟩)

theorem band_cover {r : ℝ} (hl : 7 + 1/8 ≤ r) (hu : r ≤ 7*R) :
    ∃ C : Finset Space, (C.card : ℝ) ≤ coverCost (1/4) * R^2 ∧
      (∀ c ∈ C, c ∈ band r) ∧ ∀ x ∈ band r, ∃ c ∈ C, dist x c ≤ 1/8 := by
  have hr : 1 ≤ (r - 1/8)/7 := by linarith
  obtain ⟨F,hF,hc⟩ := packed_cover hr (by norm_num : (0:ℝ) < 1/4) le_rfl
  refine ⟨F.image coord, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans ((hF.card_le hr (by norm_num) le_rfl).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (by unfold coverCost; positivity)))
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    exact hF.1 z hz
  · intro x hx
    obtain ⟨z,hz,hd⟩ := hc x hx
    exact ⟨coord z, Finset.mem_image_of_mem _ hz,(Metric.mem_ball.mp hd).le.trans (by norm_num)⟩

def area := 2 * coverCost (1/4)

theorem area_nonneg : 0 ≤ area := by unfold area coverCost; positivity

/-- The size of the cover does not depend on the mesh. The last condition
makes all lifts within distance 1/4 of a covering cube free. -/
theorem layer_cover (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32) :
    ∃ C : Finset Space, (C.card : ℝ) ≤ area * R^2 ∧
      (∀ i, Separators n R i → ∃ c ∈ C, dist (point n i) c ≤ 1/8) ∧
      ∀ c ∈ C, ∀ i, dist (point n i) c ≤ 3/8 → i ∈ D := by
  obtain ⟨L,hl,l,hL⟩ := band_cover (R := R) (r := 19/10*R) (by linarith) (by linarith)
  obtain ⟨U,hu,u,hU⟩ := band_cover (R := R) (r := 31/10*R) (by linarith) (by linarith)
  refine ⟨L ∪ U, ?_, ?_, ?_⟩
  · have h : ((L ∪ U).card : ℝ) ≤ L.card + (U.card : ℝ) := by
      exact_mod_cast Finset.card_union_le L U
    unfold area
    linarith
  · intro i hi
    rcases separator_bands hn hi with h | h
    · obtain ⟨c,hc,hd⟩ := hL _ h
      exact ⟨c,Finset.mem_union_left _ hc,hd⟩
    · obtain ⟨c,hc,hd⟩ := hU _ h
      exact ⟨c,Finset.mem_union_right _ hc,hd⟩
  · intro c hc i hi
    obtain ⟨a,b⟩ := abs_le.mp (radial_dist (point n i) c)
    apply (w i).mpr
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨h,k⟩ := mem_band.mp (l c hc)
      exact ⟨by linarith,by linarith⟩
    · obtain ⟨h,k⟩ := mem_band.mp (u c hc)
      exact ⟨by linarith,by linarith⟩

end Ordered.Bulk
end
