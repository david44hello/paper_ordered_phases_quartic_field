-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitShell

/-! Edges of the folded graph. Sums over the neighbours in one copy, the partner of a vertex in the other copy, and the two Cauchy–Schwarz inequalities. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

section Abstract
variable {ι : Type*} [Fintype ι]

theorem form_parts {b : ι → ι → ℝ} (hs : ∀ i j, b j i = b i j) (u v : ι → ℝ) :
    ∑ i, ∑ j, b i j*(u i - u j)*(v i - v j)/2 = ∑ i, u i * ∑ j, b i j*(v i - v j) := by
  have h1 : (∑ i, ∑ j, b i j * u j * (v i - v j)) = -∑ i, ∑ j, b i j * u i * (v i - v j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs i j]; ring
  have h2 : (∑ i, u i * ∑ j, b i j*(v i - v j)) = ∑ i, ∑ j, b i j * u i * (v i - v j) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ i, ∑ j, b i j*(u i - u j)*(v i - v j)/2) =
      ((∑ i, ∑ j, b i j * u i * (v i - v j)) - ∑ i, ∑ j, b i j * u j * (v i - v j))/2 := by
    simp only [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h3, h1]; ring

theorem form_cauchy {b c : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ b i j) (h1 : ∀ i j, b i j ≤ c i j)
    (u v : ι → ℝ) : |∑ i, ∑ j, b i j*(u i - u j)*(v i - v j)/2| ≤
      √(∑ i, ∑ j, c i j*(u i - u j)*(u i - u j)/2) * √(∑ i, ∑ j, b i j*(v i - v j)^2/2) := by
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => √(b p.1 p.2/2) * (u p.1 - u p.2)) (fun p => √(b p.1 p.2/2) * (v p.1 - v p.2))
  have hb (i j : ι) : √(b i j/2)^2 = b i j/2 := sq_sqrt (by linarith [h0 i j])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
  have e1 : (∑ i, ∑ j, √(b i j/2) * (u i - u j) * (√(b i j/2) * (v i - v j))) =
      ∑ i, ∑ j, b i j*(u i - u j)*(v i - v j)/2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      linear_combination (u i - u j) * (v i - v j) * hb i j
  have e2 : (∑ i, ∑ j, (√(b i j/2) * (v i - v j))^2) = ∑ i, ∑ j, b i j*(v i - v j)^2/2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      linear_combination (v i - v j)^2 * hb i j
  have e3 : (∑ i, ∑ j, (√(b i j/2) * (u i - u j))^2) ≤
      ∑ i, ∑ j, c i j*(u i - u j)*(u i - u j)/2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [mul_pow, hb]
      nlinarith [mul_nonneg (sub_nonneg.mpr (h1 i j)) (sq_nonneg (u i - u j))]
  simp only at h2
  rw [e1, e2] at h2
  have h4 : 0 ≤ ∑ i, ∑ j, b i j*(v i - v j)^2/2 := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by have := h0 i j; positivity
  rw [← sqrt_mul' _ h4]
  exact abs_le_sqrt (h2.trans (mul_le_mul_of_nonneg_right e3 h4))

theorem mass_cauchy {w D : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h0 : ∀ i, 0 ≤ D i) (h1 : ∀ i, D i ≤ 1)
    (u : ι → ℝ) : ∑ i, w i * D i * |u i| ≤ √(∑ i, w i * D i) * √(∑ i, w i * u i^2) := by
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => √(w i * D i)) (fun i => √(w i * D i) * |u i|)
  have hb (i : ι) : √(w i * D i)^2 = w i * D i := sq_sqrt (mul_nonneg (hw i) (h0 i))
  have e1 : (∑ i, √(w i * D i) * (√(w i * D i) * |u i|)) = ∑ i, w i * D i * |u i| :=
    Finset.sum_congr rfl fun i _ => by linear_combination |u i| * hb i
  have e2 : (∑ i, (√(w i * D i) * |u i|)^2) ≤ ∑ i, w i * u i^2 :=
    Finset.sum_le_sum fun i _ => by
      rw [mul_pow, hb, sq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i) (h1 i)) (sq_nonneg _)
  simp only [hb] at h2
  rw [e1] at h2
  have h3 : 0 ≤ ∑ i, w i * D i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (h0 i)
  rw [← sqrt_mul h3]
  exact le_sqrt_of_sq_le (h2.trans (mul_le_mul_of_nonneg_left e2 h3))

end Abstract

abbrev Dir := Fin 3 × Bool
def hop (n : ℕ) (s : Dir) : E := (if s.2 then mesh n else -mesh n) • axis s.1
def move (s : Dir) : Site := Pi.single s.1 (if s.2 then 1 else -1)

theorem lattice_move (n : ℕ) (z : Site) (s : Dir) :
    lattice n (z + move s) = lattice n z + hop n s := by
  ext k
  change mesh n * ((z k + move s k : ℤ) : ℝ) = mesh n * (z k : ℝ) + (hop n s) k
  rcases s with ⟨i,b⟩
  by_cases hk : k = i
  · subst hk
    cases b <;> simp [move, hop, axis] <;> ring
  · cases b <;> simp [move, hop, axis, hk]

theorem move_inj : Function.Injective move := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi := congrFun h i
  by_cases hij : i = j
  · subst hij
    cases b <;> cases c <;> simp [move] at hi ⊢
    all_goals omega
  · cases b <;> simp [move, hij] at hi

theorem adj_move (x y : Site) : adj x y ↔ ∃ s, y = x + move s := by
  constructor
  · rintro ⟨i,h,hj⟩
    rcases h with h | h
    · refine ⟨(i,true), funext fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp [move, h]
      · simp [move, hk, hj k hk]
    · refine ⟨(i,false), funext fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp [move, h, sub_eq_add_neg]
      · simp [move, hk, hj k hk]
  · rintro ⟨⟨i,b⟩,rfl⟩
    refine ⟨i, ?_, fun j hj => by simp [move, hj]⟩
    cases b
    · right; simp [move, sub_eq_add_neg]
    · left; simp [move]

variable {P : Physical} {v : E} {a : Motion.Axes v} {F : Factor P}

namespace Folded
variable {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)

theorem nbr_sum (i : Y.I) (g : E → ℝ) :
    ∑ j, (if Y.copy i = Y.copy j ∧ adj (Y.site i) (Y.site j) then g (Y.pos j) else 0) =
      ∑ s, (if Y.pos i + hop n s ∈ P.shell then g (Y.pos i + hop n s) else 0) := by
  have h1 (j : Y.I) : (if Y.copy i = Y.copy j ∧ adj (Y.site i) (Y.site j) then g (Y.pos j) else 0) =
      ∑ s, (if Y.copy i = Y.copy j ∧ Y.site j = Y.site i + move s then g (Y.pos j) else 0) := by
    by_cases h : Y.copy i = Y.copy j ∧ adj (Y.site i) (Y.site j)
    · obtain ⟨s,hs⟩ := (adj_move _ _).mp h.2
      rw [if_pos h, Finset.sum_eq_single s]
      · rw [if_pos ⟨h.1,hs⟩]
      · intro t _ ht
        rw [if_neg]
        rintro ⟨-,h2⟩
        exact ht (move_inj (add_left_cancel (h2.symm.trans hs)))
      · simp
    · rw [if_neg h, Finset.sum_eq_zero]
      intro s _
      rw [if_neg]
      rintro ⟨h2,h3⟩
      exact h ⟨h2,(adj_move _ _).mpr ⟨s,h3⟩⟩
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hp (j : Y.I) (hj : Y.site j = Y.site i + move s) : Y.pos j = Y.pos i + hop n s := by
    unfold pos; rw [hj, lattice_move]
  by_cases h : Y.pos i + hop n s ∈ P.shell
  · have h' : lattice n (Y.site i + move s) ∈ P.shell := by rw [lattice_move]; exact h
    obtain ⟨j,hj,hc⟩ := (Y.member _ (Y.copy i)).mpr h'
    rw [if_pos h, Finset.sum_eq_single j]
    · rw [if_pos ⟨hc.symm,hj⟩, hp j hj]
    · intro l _ hl
      rw [if_neg]
      rintro ⟨h2,h3⟩
      exact hl (Y.inj (Prod.ext (h3.trans hj.symm) (h2.symm.trans hc.symm)))
    · simp
  · rw [if_neg h, Finset.sum_eq_zero]
    intro j _
    rw [if_neg]
    rintro ⟨-,h3⟩
    exact h (hp j h3 ▸ Y.pos_shell j)

/-- The same lattice point in the other copy. -/
def twin (i : Y.I) : Y.I := ((Y.member (Y.site i) (!Y.copy i)).mpr (Y.pos_shell i)).choose

theorem twin_site (i : Y.I) : Y.site (Y.twin i) = Y.site i :=
  ((Y.member (Y.site i) (!Y.copy i)).mpr (Y.pos_shell i)).choose_spec.1
theorem twin_copy (i : Y.I) : Y.copy (Y.twin i) = !Y.copy i :=
  ((Y.member (Y.site i) (!Y.copy i)).mpr (Y.pos_shell i)).choose_spec.2
theorem twin_pos (i : Y.I) : Y.pos (Y.twin i) = Y.pos i := by unfold pos; rw [twin_site]

theorem twin_twin : Function.Involutive Y.twin := fun i => by
  apply Y.inj
  simp only [twin_site, twin_copy, Bool.not_not]

theorem twin_sum (f : Y.I → ℝ) : ∑ i, f (Y.twin i) = ∑ i, f i :=
  Equiv.sum_comp Y.twin_twin.toPerm f

/-- A vertex with a lattice neighbour outside the shell. -/
def Outer (i : Y.I) : Prop := ∃ s, Y.pos i + hop n s ∉ P.shell

theorem outer_twin (i : Y.I) : Y.Outer (Y.twin i) ↔ Y.Outer i := by
  unfold Outer; rw [twin_pos]

theorem step_norm (s : Dir) : ‖hop n s‖ = mesh n := by
  have := (mesh_pos n).le
  rw [hop, norm_smul, axis_norm, mul_one, Real.norm_eq_abs]
  split_ifs
  · exact abs_of_nonneg this
  · rw [abs_neg, abs_of_nonneg this]

theorem outer_close {i : Y.I} (h : Y.Outer i) :
    Y.pos i ∈ P.rim (2*mesh n) ∧ Close P (mesh n) (Y.pos i) := by
  obtain ⟨s,hs⟩ := h
  have hm := mesh_pos n
  have h1 := norm_add_le (Y.pos i) (hop n s)
  have h2 := norm_sub_le (Y.pos i + hop n s) (hop n s)
  rw [add_sub_cancel_right, step_norm] at h2
  rw [step_norm] at h1
  have h3 := Y.pos_shell i
  change ‖Y.pos i‖ ∈ Icc _ _ at h3
  change ¬(_ ≤ ‖Y.pos i + hop n s‖ ∧ ‖Y.pos i + hop n s‖ ≤ _) at hs
  rw [not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · exact ⟨Or.inl (by linarith), Or.inl (by
      rw [abs_of_nonneg (by linarith [h3.1])]; linarith)⟩
  · exact ⟨Or.inr (by linarith), Or.inr (by
      rw [abs_of_nonpos (by linarith [h3.2])]; linarith)⟩

theorem cross_twin (i j : Y.I) (h : Y.copy i ≠ Y.copy j) :
    Y.G.c i j = if j = Y.twin i ∧ Y.Outer i then mesh n else 0 := by
  rw [Y.cross i j h]
  have h1 : Y.site i = Y.site j ↔ j = Y.twin i := by
    constructor
    · intro hs
      apply Y.inj
      refine Prod.ext ?_ ?_
      · change Y.site j = Y.site (Y.twin i)
        rw [twin_site]; exact hs.symm
      change Y.copy j = Y.copy (Y.twin i)
      rw [twin_copy]
      revert h
      cases Y.copy i <;> cases Y.copy j <;> simp
    · rintro rfl; exact (Y.twin_site i).symm
  have h2 : (∃ z, adj (Y.site i) z ∧ lattice n z ∉ P.shell) ↔ Y.Outer i := by
    constructor
    · rintro ⟨z,hz,hs⟩
      obtain ⟨s,rfl⟩ := (adj_move _ _).mp hz
      exact ⟨s, by rw [lattice_move] at hs; exact hs⟩
    · rintro ⟨s,hs⟩
      exact ⟨_, (adj_move _ _).mpr ⟨s,rfl⟩, by rw [lattice_move]; exact hs⟩
  simp only [h1, h2]

/-- Edges inside one copy and edges between the copies. -/
def inner (i j : Y.I) : ℝ := if Y.copy i = Y.copy j then Y.G.c i j else 0
def outer (i j : Y.I) : ℝ := if Y.copy i = Y.copy j then 0 else Y.G.c i j

theorem split (i j : Y.I) : Y.G.c i j = Y.inner i j + Y.outer i j := by
  unfold inner outer; split_ifs <;> simp

theorem inner_symm (i j : Y.I) : Y.inner j i = Y.inner i j := by
  unfold inner; rw [Y.valid.symm i j]; simp only [eq_comm]

theorem outer_symm (i j : Y.I) : Y.outer j i = Y.outer i j := by
  unfold outer; rw [Y.valid.symm i j]; simp only [eq_comm]

theorem inner_nn (i j : Y.I) : 0 ≤ Y.inner i j := by
  unfold inner; split_ifs; exacts [Y.valid.nonneg i j, le_rfl]
theorem outer_nn (i j : Y.I) : 0 ≤ Y.outer i j := by
  unfold outer; split_ifs; exacts [le_rfl, Y.valid.nonneg i j]
theorem inner_le (i j : Y.I) : Y.inner i j ≤ Y.G.c i j := by
  rw [Y.split]; linarith [Y.outer_nn i j]
theorem outer_le (i j : Y.I) : Y.outer i j ≤ Y.G.c i j := by
  rw [Y.split]; linarith [Y.inner_nn i j]

theorem outer_sum (i : Y.I) (g : Y.I → ℝ) :
    ∑ j, Y.outer i j * g j = if Y.Outer i then mesh n * g (Y.twin i) else 0 := by
  have hc : Y.copy i ≠ Y.copy (Y.twin i) := by rw [twin_copy]; cases Y.copy i <;> simp
  rw [Finset.sum_eq_single (Y.twin i)]
  · rw [outer, if_neg hc, Y.cross_twin i _ hc]
    simp
  · intro j _ hj
    unfold outer
    split_ifs with h
    · exact zero_mul _
    · rw [Y.cross_twin i j h, if_neg (fun h' => hj h'.1), zero_mul]
  · simp

theorem inner_sum (i : Y.I) (g : E → ℝ) :
    ∑ j, Y.inner i j * g (Y.pos j) = ∑ s, (if Y.pos i + hop n s ∈ P.shell then
      mesh n * √(P.conformal F (Y.copy i) (Y.pos i) *
        P.conformal F (Y.copy i) (Y.pos i + hop n s)) * g (Y.pos i + hop n s) else 0) := by
  rw [← Y.nbr_sum i fun y => mesh n * √(P.conformal F (Y.copy i) (Y.pos i) *
        P.conformal F (Y.copy i) y) * g y]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold inner
  by_cases h : Y.copy i = Y.copy j
  · rw [if_pos h, Y.same i j h]
    by_cases h' : adj (Y.site i) (Y.site j)
    · rw [if_pos h', if_pos ⟨h,h'⟩, ← h]; rfl
    · rw [if_neg h', if_neg (fun hh => h' hh.2), zero_mul]
  · rw [if_neg h, if_neg (fun hh => h hh.1), zero_mul]

end Folded

end Ordered.Charts.Physical
end
