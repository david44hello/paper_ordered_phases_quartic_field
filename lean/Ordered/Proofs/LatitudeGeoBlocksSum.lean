-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoBlocksShell

/-! The labels of one copy as a finite set of lattice sites, and the sum of squared differences
over all pairs of labels at distance at most 6r. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set QuarticField
open scoped Classical
namespace Ordered.Charts.Physical.Folded

variable {P : Physical} {v : E} {a : Motion.Axes v} {ℓ : ℝ} {hℓ : 0 < ℓ} {hT : 20*ℓ < P.period}
  {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)

def labels (β : Bool) : Finset Y.I := Finset.univ.filter fun i => Y.copy i = β
def sites (β : Bool) : Finset Site := (Y.labels β).image Y.site

/-- A label function on the sites of one copy. -/
def spread (u : Y.I → ℝ) (β : Bool) (z : Site) : ℝ :=
  if h : ∃ i, Y.site i = z ∧ Y.copy i = β then u h.choose else 0

theorem mem_labels {β : Bool} {i : Y.I} : i ∈ Y.labels β ↔ Y.copy i = β := by simp [labels]

theorem mem_sites {β : Bool} {z : Site} : z ∈ Y.sites β ↔ lattice n z ∈ P.shell := by
  rw [← Y.member z β, sites, Finset.mem_image]
  exact ⟨fun ⟨i,hi,he⟩ => ⟨i,he,Y.mem_labels.mp hi⟩,fun ⟨i,he,hi⟩ => ⟨i,Y.mem_labels.mpr hi,he⟩⟩

theorem spread_site (u : Y.I → ℝ) {β : Bool} {i : Y.I} (hi : Y.copy i = β) :
    Y.spread u β (Y.site i) = u i := by
  have h : ∃ j, Y.site j = Y.site i ∧ Y.copy j = β := ⟨i,rfl,hi⟩
  rw [spread, dite_eq_left h]
  congr 1
  exact Y.inj (Prod.ext h.choose_spec.1 (h.choose_spec.2.trans hi.symm))

theorem sum_sites (β : Bool) (g : Site → ℝ) :
    ∑ z ∈ Y.sites β, g z = ∑ i ∈ Y.labels β, g (Y.site i) := by
  refine Finset.sum_image fun i hi j hj h => Y.inj (Prod.ext h ?_)
  exact (Y.mem_labels.mp hi).trans (Y.mem_labels.mp hj).symm

/-- Each lattice edge has conductance at least mesh/5. -/
theorem one_step (u : Y.I → ℝ) (β : Bool) :
    OneStep (Y.sites β) (Y.spread u β) (10 / mesh n * Y.G.energy u) := by
  intro p
  have hm := mesh_pos n
  have hn : ∀ i j, 0 ≤ Y.G.c i j * (u i - u j) * (u i - u j) / 2 := fun i j => by
    rw [mul_assoc, ← sq]
    exact div_nonneg (mul_nonneg (Y.valid.nonneg i j) (sq_nonneg _)) (by norm_num)
  rw [Finset.sum_filter, Y.sum_sites, Mesh.energy, Mesh.form, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Y.labels β)) fun i _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hn i j))
  have hi' := Y.mem_labels.mp hi
  split_ifs with h
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have hj' := Y.mem_labels.mp hj
    rw [← he, Y.spread_site u hi', Y.spread_site u hj']
    have hc := Y.edge_lower (hi'.trans hj'.symm) ((adj_iff _ _).mpr ⟨p,he⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hn i j) (Finset.mem_univ j)) (by positivity))
    calc
      (u j - u i)^2 = 10 / mesh n * (mesh n / 5 * (u i - u j)^2 / 2) := by field_simp; ring
      _ ≤ 10 / mesh n * (Y.G.c i j * (u i - u j)^2 / 2) := by gcongr
      _ = _ := by ring
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hn i j)

/-- Two labels in one copy at distance at most 6r. -/
def close (r : ℝ) (i j : Y.I) : Prop :=
  Y.copy i = Y.copy j ∧ ‖lattice n (Y.site i) - lattice n (Y.site j)‖ ≤ 6*r

theorem close_sum {r : ℝ} (hr : mesh n ≤ r) (hr' : r ≤ P.R/300) (u : Y.I → ℝ) :
    ∑ i, ∑ j, (if Y.close r i j then (u i - u j)^2 else 0) ≤
      1790115600 * r^5 / mesh n ^ 6 * Y.G.energy u := by
  have hm := mesh_pos n
  have hr0 : 0 < r := hm.trans_le hr
  have hE := Y.valid.energy_nn u
  let ρ := r / mesh n
  have hρ : 1 ≤ ρ := (one_le_div hm).mpr hr
  have hρr : ρ * mesh n = r := div_mul_cancel₀ _ hm.ne'
  let M := ⌊6*ρ⌋₊
  let N := ⌈24*ρ⌉₊
  have hM : (M:ℝ) ≤ 6*ρ := Nat.floor_le (by positivity)
  have hN : 24*ρ ≤ N := Nat.le_ceil _
  have hN' : (N:ℝ) ≤ 25*ρ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 24*ρ by positivity)).le
    change (N:ℝ) ≤ _ at this
    linarith
  have hD : 0 ≤ 10 / mesh n * Y.G.energy u := by positivity
  have hcopy : ∀ β, ∑ i ∈ Y.labels β, ∑ j, (if Y.close r i j then (u i - u j)^2 else 0) ≤
      6 * (2*M+1)^3 * (5 * (2*(N:ℝ)^2 + 3*(M:ℝ)^2) * (10 / mesh n * Y.G.energy u)) := by
    intro β
    refine le_trans (le_of_eq ?_) ((Y.one_step u β).pairs hD N M
      (fun z y => ‖lattice n z - lattice n y‖ ≤ 6*r) ?_)
    · rw [Y.sum_sites]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Y.mem_labels.mp hi
      rw [Y.sum_sites, labels, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold close
      by_cases hj : Y.copy j = β
      · rw [ite_eq_left hj, Y.spread_site u hi', Y.spread_site u hj]
        simp only [hi'.trans hj.symm, true_and]
      · rw [ite_eq_right hj, ite_eq_right fun h => hj (h.1.symm.trans hi')]
    · intro z hz y hy hd
      refine ⟨fun k => ?_,P.good_of_near (n := n) (r := r) hr' ?_ ?_
        (fun w hw => Y.mem_sites.mpr hw) (Y.mem_sites.mp hz) (Y.mem_sites.mp hy) hd⟩
      · have h1 := coordinate_le (lattice n (y-z)) k
        rw [lattice_apply, abs_mul, abs_of_pos hm, lattice_sub, norm_sub_rev] at h1
        have h2 : (((y-z) k).natAbs : ℝ) ≤ 6*ρ := by
          rw [Nat.cast_natAbs, Int.cast_abs]
          refine le_of_mul_le_mul_left ?_ hm
          calc
            _ ≤ 6*r := h1.trans hd
            _ = _ := by rw [← hρr]; ring
        have h3 : ((y-z) k).natAbs ≤ M := Nat.le_floor h2
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h3
      · calc
          24*r = 24*ρ*mesh n := by rw [mul_assoc, hρr]
          _ ≤ _ := mul_le_mul_of_nonneg_right hN hm.le
      · calc
          N*mesh n ≤ 25*ρ*mesh n := mul_le_mul_of_nonneg_right hN' hm.le
          _ = _ := by rw [mul_assoc, hρr]
  have hbound : 6 * (2*(M:ℝ)+1)^3 * (5 * (2*(N:ℝ)^2 + 3*(M:ℝ)^2) * (10 / mesh n * Y.G.energy u)) ≤
      6 * (13*ρ)^3 * (5 * (2*(25*ρ)^2 + 3*(6*ρ)^2) * (10 / mesh n * Y.G.energy u)) := by
    have : 2*(M:ℝ)+1 ≤ 13*ρ := by linarith
    gcongr
  calc
    _ = ∑ β, ∑ i ∈ Y.labels β, ∑ j, (if Y.close r i j then (u i - u j)^2 else 0) :=
      (Finset.sum_fiberwise _ _ _).symm
    _ ≤ ∑ _β : Bool, 6 * (13*ρ)^3 *
        (5 * (2*(25*ρ)^2 + 3*(6*ρ)^2) * (10 / mesh n * Y.G.energy u)) :=
      Finset.sum_le_sum fun β _ => (hcopy β).trans hbound
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      simp only [ρ]
      push_cast
      field_simp
      ring

end Ordered.Charts.Physical.Folded
end
