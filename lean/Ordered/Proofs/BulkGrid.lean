-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkDiagonal
public import Ordered.Proofs.SurfaceChart

/-! Passage from the ordinary cubic conductance rows to the abstract
conditional chart. The remaining vertices and their degrees are arbitrary.
Only the window and its immediate exterior need lattice coordinates. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

open Ordered.Comparison Ordered.Surface Ordered.Surface.Split
variable {I : Type} [Fintype I] {p : Parameters} {n : ℕ} {D : Finset Site}
  {J : I → I → ℝ}

abbrev Direction := Fin 3 × Bool

def neighbor (x : Site) (d : Direction) :=
  QuarticField.shift x d.1 (if d.2 then 1 else -1)

theorem adj_neighbor (x : Site) (d : Direction) : adj x (neighbor x d) := by
  refine ⟨d.1,?_,fun j hj => by simp [neighbor,QuarticField.shift,hj]⟩
  cases h : d.2 <;> simp [neighbor,QuarticField.shift,h,sub_eq_add_neg]

theorem neighbor_adj {x y : Site} (h : adj x y) : ∃ d, neighbor x d = y := by
  obtain ⟨i,hi,h⟩ := h
  rcases hi with hi|hi
  · refine ⟨(i,true),?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp [neighbor,QuarticField.shift,hi]
    · simp [neighbor,QuarticField.shift,hj,h j hj]
  · refine ⟨(i,false),?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp [neighbor,QuarticField.shift,hi,sub_eq_add_neg]
    · simp [neighbor,QuarticField.shift,hj,h j hj]

theorem neighbor_injective (x : Site) : Function.Injective (neighbor x) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he := congrFun h i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [neighbor,QuarticField.shift] at he ⊢
  · cases b <;> simp [neighbor,QuarticField.shift,hij] at he

/-- The vertex addressing function is arbitrary off the window and its
neighbours. The rows leaving the window are specified by their support
and the weights of the six actual edges. -/
structure Grid (n : ℕ) (D : Finset Site) (J : I → I → ℝ) where
  node : Site → I
  inj : InjOn node (↑(D ∪ exteriorSites D) : Set Site)
  edge : ∀ i ∈ D, ∀ j, adj i j → J (node i) (node j) = mesh n
  support : ∀ i ∈ D, ∀ u, J (node i) u ≠ 0 → ∃ j, adj i j ∧ node j = u

namespace Grid

variable (t : Grid n D J)

theorem along {i j : Site} (hi : i ∈ D) (e : adj i j) : j ∈ D ∪ exteriorSites D := by
  by_cases hj : j ∈ D
  · exact Finset.mem_union_left _ hj
  · exact Finset.mem_union_right _ (boundary hi hj e)

omit [Fintype I] in
theorem entry (i : ↥D) {j : Site} (hj : j ∈ D ∪ exteriorSites D) :
    J (t.node i.val) (t.node j) = interaction n adj i.val j := by
  unfold interaction
  split
  · exact t.edge _ i.property _ ‹_›
  · rename_i h
    by_contra hn
    obtain ⟨k,hk,he⟩ := t.support _ i.property _ hn
    exact h (t.inj (along i.property hk) hj he ▸ hk)

theorem row_sum (i : ↥D) : ∑ j, J (t.node i.val) j = 6 * mesh n := by
  let f := fun d => t.node (neighbor i.val d)
  have hf : Function.Injective f := fun a b he => neighbor_injective i.val
    (t.inj (along i.property (adj_neighbor i.val a)) (along i.property (adj_neighbor i.val b)) he)
  have h : (∑ _ : Direction, mesh n) = ∑ j, J (t.node i.val) j := by
    refine Fintype.sum_of_injective f hf _ _ ?_ (fun d => (t.edge _ i.property _
      (adj_neighbor _ d)).symm)
    intro u hu
    by_contra hne
    obtain ⟨j,hj,rfl⟩ := t.support _ i.property u hne
    obtain ⟨d,rfl⟩ := neighbor_adj hj
    exact hu ⟨d,rfl⟩
  rw [← h]
  simp [Direction]

def free (u : I) := u ∈ Set.range (fun i : ↥D => t.node i.val)

omit [Fintype I] in
theorem member (i : ↥D) : i.val ∈ D ∪ exteriorSites D := Finset.mem_union_left _ i.property

omit [Fintype I] in
theorem pin (i : ↥(exteriorSites D)) : i.val ∈ D ∪ exteriorSites D :=
  Finset.mem_union_right _ i.property

def sites : ↥D ≃ In t.free :=
  Equiv.ofInjective (fun i : ↥D => t.node i.val) fun i j he =>
    Subtype.ext (t.inj (member i) (member j) he)

def pins : ↥(exteriorSites D) ↪ Out t.free where
  toFun j := ⟨t.node j.val, by
    rintro ⟨i,he⟩
    have h := t.inj (member i) (pin j) he
    exact (Finset.mem_sdiff.mp j.property).2 (h ▸ i.property)⟩
  inj' i j he := Subtype.ext (t.inj (pin i) (pin j) (congrArg Subtype.val he))

theorem incoming (hz : p.field = 0) (y : Out t.free → ℝ) (i : ↥D) :
    source t.free J 0 y (t.sites i) = field p n D (y ∘ t.pins) i := by
  unfold source field
  rw [Pi.zero_apply,hz,mul_zero,zero_add,zero_add]
  symm
  refine Fintype.sum_of_injective t.pins t.pins.injective _ _ ?_ ?_
  · intro u hu
    have he : J (t.node i.val) u.val = 0 := by
      by_contra hn
      obtain ⟨j,hj,he⟩ := t.support _ i.property _ hn
      have hn' : j ∉ D := fun h => u.property ⟨⟨j,h⟩,he⟩
      exact hu ⟨⟨j,boundary i.property hn' hj⟩,Subtype.ext he⟩
    exact mul_eq_zero.mpr (.inl he)
  · intro j
    exact congrArg (· * y (t.pins j)) (t.entry i (pin j)).symm

def chart (hz : p.field = 0) : Chart p n D J 0 where
  A := t.free
  e := t.sites
  layer := t.pins
  edges i j := t.entry i (member j)
  incoming := t.incoming hz

end Grid

end Ordered.Bulk
end
