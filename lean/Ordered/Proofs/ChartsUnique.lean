-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsWalk

/-!
# Uniqueness of the infinite subtraction kernels
A strict supremum
estimate for mass one replaces boundary conditions at infinity.
-/

@[expose] public section
noncomputable section

open Set

namespace Ordered.Charts

namespace Walk

variable {S D : Type*} [Fintype D] (A : Walk S D)

def BoundedRates := ∃ M, ∀ i, A.out i ≤ M

theorem homogeneous (h : A.BoundedRates) {v : S → ℝ}
    (hb : ∃ b, ∀ i, |v i| ≤ b)
    (he : ∀ i, A.out i * v i = ∑ d, A.rate i d * v (A.jump i d)) (j : S) : v j = 0 := by
  let M := h.choose
  let r := ⨆ i, |v i|
  have hm : ∀ i, A.out i ≤ M := h.choose_spec
  have hM := (A.positive j).trans_le (hm j)
  have hr : ∀ i, |v i| ≤ r := by
    obtain ⟨b, hv⟩ := hb
    exact fun i => le_ciSup ⟨b, forall_mem_range.mpr hv⟩ i
  have hu : ∀ i, |v i| ≤ r - r/M := by
    intro i
    have heq : A.out i * |v i| ≤ (A.out i - 1) * r := by
      conv_lhs => rw [← abs_of_pos (A.positive i), ← abs_mul, he]
      rw [out, add_sub_cancel_left, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [abs_mul, abs_of_nonneg (A.nn i d)]
      exact mul_le_mul_of_nonneg_left (hr _) (A.nn ..)
    have hd := mul_le_mul_of_nonneg_right (hm i) (sub_nonneg.mpr (hr i))
    rw [le_sub_comm, div_le_iff₀ hM]
    linarith
  have : Nonempty S := ⟨j⟩
  have hc : r ≤ r - r/M := ciSup_le hu
  by_contra hn
  linarith [div_pos ((abs_pos.mpr hn).trans_le (hr j)) hM]

/-- Uniqueness on bounded functions for a specified source term. -/
theorem uniqueness (h : A.BoundedRates) {v w q : S → ℝ}
    (hv : ∃ b, ∀ i, |v i| ≤ b) (hw : ∃ b, ∀ i, |w i| ≤ b)
    (he : ∀ i, A.out i * v i = q i + ∑ d, A.rate i d * v (A.jump i d))
    (hf : ∀ i, A.out i * w i = q i + ∑ d, A.rate i d * w (A.jump i d)) : v = w := by
  obtain ⟨b, hu⟩ := hv
  obtain ⟨c, ht⟩ := hw
  funext i
  apply sub_eq_zero.mp
  apply A.homogeneous h (v := fun r => v r - w r)
    ⟨b+c, fun r => (abs_sub _ _).trans (add_le_add (hu r) (ht r))⟩ _ i
  intro r
  simp only [mul_sub, Finset.sum_sub_distrib, he, hf]
  ring

theorem prob_le (i j : S) : A.prob i j ≤ 1 := by simpa using A.mass_le i {j}

/-- The series accounts for all the mass, also on the infinite cover. -/
theorem normalized (h : A.BoundedRates) (i : S) : ∑' j, A.prob i j = 1 := by
  classical
  let v (k : S) := ∑' j, A.prob k j
  have hv : ∀ k, |v k| ≤ 1 := by
    intro k
    have hp : 0 ≤ v k := tsum_nonneg (A.prob_nonneg k)
    rw [abs_of_nonneg hp]
    exact Real.tsum_le_of_sum_le (fun j => A.prob_nonneg k j) (A.mass_le k)
  have eq : ∀ k, A.out k * v k = 1 + ∑ d, A.rate k d * v (A.jump k d) := by
    intro k
    have hh : Summable (hit k) := by
      exact summable_of_ne_finset_zero (s := {k}) fun j hj => by
        simp only [Finset.mem_singleton] at hj
        simp [hit, Ne.symm hj]
    have hs (d : D) : Summable (fun j => A.rate k d * A.prob (A.jump k d) j) :=
      (A.summable _).mul_left _
    unfold v
    rw [← tsum_mul_left]
    simp only [A.equation]
    rw [hh.tsum_add (summable_sum (s := Finset.univ) (fun d _ => hs d)),
      Summable.tsum_finsetSum (fun d _ => hs d)]
    simp [hit, tsum_mul_left]
  have h1 := A.uniqueness (v := v) (w := fun _ => 1) (q := fun _ => 1) h
    ⟨1,hv⟩ ⟨1,fun _ => by simp⟩ eq (fun k => by simp [out])
  exact congrFun h1 i

theorem green_unique (h : A.BoundedRates) (j : S) {v : S → ℝ}
    (hv : ∃ b, ∀ i, |v i| ≤ b)
    (he : ∀ i, v i + (∑ d, A.rate i d * (v i - v (A.jump i d))) = hit i j) :
    v = fun i => A.prob i j := by
  apply A.uniqueness h (q := fun i => hit i j) hv
    ⟨1, fun i => by simpa [abs_of_nonneg (A.prob_nonneg i j)] using A.prob_le i j⟩ _
    (fun i => A.equation i j)
  intro i
  have ht := he i
  simp only [mul_sub, Finset.sum_sub_distrib] at ht
  simp only [out, add_mul, one_mul, Finset.sum_mul]
  linarith

end Walk

namespace Cubic

theorem bounded (h : ℝ) : (walk h).BoundedRates :=
  ⟨(walk h).out 0, fun _ => le_rfl⟩

theorem mass {h : ℝ} (hh : 0 < h) :
    (∑' z, h ^ 3 * (reference hh).E z) = 1 := by
  calc
    _ = ∑' z, (walk h).prob 0 ((Equiv.neg Lattice) z) := by
      apply tsum_congr
      intro z
      have he := translation h z 0 (-z)
      simp only [zero_add, add_neg_cancel] at he
      simp only [reference, Equiv.neg_apply, he]
      field_simp
    _ = _ := ((Equiv.neg Lattice).tsum_eq ((walk h).prob 0)).trans
      ((walk h).normalized (bounded h) 0)

theorem unique {h : ℝ} (hh : 0 < h) {E : Lattice → ℝ}
    (hb : ∃ b, ∀ z, |E z| ≤ b)
    (he : ∀ z, E z + (∑ d : Direction, (E z - E (Grid.step z d)) / h^2) =
      Walk.hit z 0 / h^3) : E = (reference hh).E := by
  obtain ⟨b,hb⟩ := hb
  have eq : (fun z => h^3 * E z) = fun z => (walk h).prob z 0 := by
    apply (walk h).green_unique (bounded h) 0
    · refine ⟨h^3*b, fun i => ?_⟩
      rw [abs_mul, abs_of_pos (pow_pos hh 3)]
      exact mul_le_mul_of_nonneg_left (hb i) (by positivity)
    · intro i
      have ht := (eq_div_iff (pow_pos hh 3).ne').mp (he i)
      rw [← ht, add_mul, Finset.sum_mul, mul_comm (E i)]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      simp only [walk]
      ring
  funext i
  change E i = (walk h).prob i 0 / h^3
  rw [← show h^3 * E i = (walk h).prob i 0 from congrFun eq i]
  field_simp

end Cubic

namespace Mesh.Valid

variable {ι : Type*} [Fintype ι] {G : Mesh ι} (g : G.Valid) (wind : ι → ι → ℤ)

theorem cover_bounded : (g.cover wind).BoundedRates := by
  refine ⟨∑ i : ι, (g.cover wind).out (i,0), ?_⟩
  rintro ⟨i,n⟩
  exact Finset.single_le_sum (f := fun k => (g.cover wind).out (k,0))
    (fun k _ => ((g.cover wind).positive _).le) (Finset.mem_univ i)

theorem cover_mass (i : ι) : ∑' j, (g.cover wind).prob (i,0) j = 1 :=
  (g.cover wind).normalized (g.cover_bounded wind) (i,0)

end Mesh.Valid

end Ordered.Charts
