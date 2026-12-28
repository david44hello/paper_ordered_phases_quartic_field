-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoBlocksLattice

/-! Differences along lattice paths in a finite set of sites. All paths of one shape are translates
of each other, so every edge is used once for each shape and each position on the path. -/
@[expose] public section
noncomputable section
open QuarticField
open scoped Classical
namespace Ordered.Charts.Physical

/-- D bounds the sum of squared differences over the edges of each direction. -/
def OneStep (S : Finset Site) (U : Site → ℝ) (D : ℝ) : Prop :=
  ∀ p, ∑ z ∈ S.filter (fun z => z + step p ∈ S), (U (z + step p) - U z)^2 ≤ D

variable {S : Finset Site} {U : Site → ℝ} {D : ℝ}

/-- Straight paths of m edges, started at the translates z + c. -/
theorem OneStep.line (h : OneStep S U D) (p : Fin 3 × Bool) (m : ℕ) (A : Finset Site) (c : Site)
    (hA : ∀ z ∈ A, ∀ j ≤ m, z + c + j • step p ∈ S) :
    ∑ z ∈ A, (U (z + c + m • step p) - U (z + c))^2 ≤ (m:ℝ)^2 * D := by
  let d := fun (z : Site) (j : ℕ) => U (z + c + (j+1) • step p) - U (z + c + j • step p)
  have hd : ∀ z, U (z + c + m • step p) - U (z + c) = ∑ j ∈ Finset.range m, d z j := by
    intro z
    rw [Finset.sum_range_sub (fun j => U (z + c + j • step p)), zero_smul, add_zero]
  have hj : ∀ j ∈ Finset.range m, ∑ z ∈ A, d z j ^ 2 ≤ D := by
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have he : ∑ z ∈ A, d z j ^ 2 =
        ∑ y ∈ A.image (fun z => z + c + j • step p), (U (y + step p) - U y)^2 := by
      rw [Finset.sum_image (fun x _ y _ hxy => add_right_cancel (add_right_cancel hxy))]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [add_assoc (z + c), ← succ_nsmul]
    rw [he]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _).trans (h p)
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨hA z hz j hlt.le,?_⟩
    rw [add_assoc (z + c), ← succ_nsmul]
    exact hA z hz (j+1) hlt
  calc
    _ ≤ ∑ z ∈ A, (m:ℝ) * ∑ j ∈ Finset.range m, d z j ^ 2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hd]
      simpa only [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := d z)
    _ = (m:ℝ) * ∑ j ∈ Finset.range m, ∑ z ∈ A, d z j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (m:ℝ) * ∑ _j ∈ Finset.range m, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj) (Nat.cast_nonneg m)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem axis_leg (k : Fin 3) (t : ℤ) :
    ∃ p, t.natAbs • step p = (Pi.single k t : Site) ∧
      ∀ j : ℕ, j ≤ t.natAbs → ∃ s : ℤ, |s| ≤ |t| ∧ j • step p = (Pi.single k s : Site) := by
  have hstep : ∀ (j : ℕ) (b : Bool), j • step (k,b) = (Pi.single k ((j:ℤ) * if b then 1 else -1) : Site) := by
    intro j b
    ext i
    by_cases h : i = k
    · subst h; simp [step]
    · simp [step, h]
  rcases le_total 0 t with h | h
  · refine ⟨(k,true),?_,fun j hj => ⟨j,?_,?_⟩⟩
    · rw [hstep]; congr 1; simp [abs_of_nonneg h]
    · rw [abs_of_nonneg h, abs_of_nonneg (Int.natCast_nonneg j)]; omega
    · rw [hstep]; simp
  · refine ⟨(k,false),?_,fun j hj => ⟨-j,?_,?_⟩⟩
    · rw [hstep]; congr 1; simp [abs_of_nonpos h]
    · rw [abs_of_nonpos h, abs_neg, abs_of_nonneg (Int.natCast_nonneg j)]; omega
    · rw [hstep]; simp

/-- Straight path of signed length t along axis k. -/
theorem OneStep.leg (h : OneStep S U D) (k : Fin 3) (t : ℤ) (A : Finset Site) (c : Site)
    (hA : ∀ z ∈ A, ∀ s : ℤ, |s| ≤ |t| → z + c + Pi.single k s ∈ S) :
    ∑ z ∈ A, (U (z + c + Pi.single k t) - U (z + c))^2 ≤ (t:ℝ)^2 * D := by
  obtain ⟨p,hp,hs⟩ := axis_leg k t
  have hl := h.line p t.natAbs A c fun z hz j hj => by
    obtain ⟨s,hst,he⟩ := hs j hj
    rw [he]
    exact hA z hz s hst
  rw [hp] at hl
  refine hl.trans_eq ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The site can be moved N steps inward, its partner at distance s as well, and
the box between the two moved sites lies in the set. -/
structure Good (S : Finset Site) (p : Fin 3 × Bool) (N : ℕ) (s z : Site) : Prop where
  first : ∀ j ≤ N, z + j • step p ∈ S
  second : ∀ j ≤ N, z + s + j • step p ∈ S
  box : ∀ t : Site, (∀ k, |t k| ≤ |s k|) → z + N • step p + t ∈ S

theorem OneStep.pair (h : OneStep S U D) (p : Fin 3 × Bool) (N : ℕ) (s : Site) {M : ℝ}
    (hs : ∀ k, |(s k : ℝ)| ≤ M) (hD : 0 ≤ D) :
    ∑ z ∈ S.filter (Good S p N s), (U (z + s) - U z)^2 ≤ 5 * (2*(N:ℝ)^2 + 3*M^2) * D := by
  let A := S.filter (Good S p N s)
  have hA : ∀ z ∈ A, Good S p N s z := fun z hz => (Finset.mem_filter.mp hz).2
  let a := N • step p
  let e0 : Site := Pi.single 0 (s 0)
  let e1 : Site := Pi.single 1 (s 1)
  let e2 : Site := Pi.single 2 (s 2)
  have hse : s = e0 + e1 + e2 := by
    ext k
    fin_cases k <;> simp [e0, e1, e2]
  have h1 := h.line p N A 0 fun z hz j hj => by rw [add_zero]; exact (hA z hz).first j hj
  have h5 := h.line p N A s fun z hz j hj => (hA z hz).second j hj
  have h2 := h.leg 0 (s 0) A a fun z hz t ht => (hA z hz).box _ fun k => by
    fin_cases k <;> simp [ht]
  have h3 := h.leg 1 (s 1) A (a+e0) fun z hz t ht => by
    rw [← add_assoc, add_assoc (z+a)]
    exact (hA z hz).box _ fun k => by fin_cases k <;> simp [e0, ht]
  have h4 := h.leg 2 (s 2) A (a+e0+e1) fun z hz t ht => by
    rw [← add_assoc, ← add_assoc, add_assoc (z+a), add_assoc (z+a)]
    exact (hA z hz).box _ fun k => by fin_cases k <;> simp [e0, e1, ht]
  have hM : ∀ k, (s k : ℝ)^2 * D ≤ M^2 * D := fun k =>
    mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hs k)).1 (abs_le.mp (hs k)).2) hD
  have hsum : ∑ z ∈ A, (U (z + s) - U z)^2 ≤
      5 * (∑ z ∈ A, (U (z + 0 + N • step p) - U (z + 0))^2 +
        ∑ z ∈ A, (U (z + a + Pi.single 0 (s 0)) - U (z + a))^2 +
        ∑ z ∈ A, (U (z + (a+e0) + Pi.single 1 (s 1)) - U (z + (a+e0)))^2 +
        ∑ z ∈ A, (U (z + (a+e0+e1) + Pi.single 2 (s 2)) - U (z + (a+e0+e1)))^2 +
        ∑ z ∈ A, (U (z + s + N • step p) - U (z + s))^2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have q0 : z + 0 + N • step p = z + a := by rw [add_zero]
    have q1 : z + a + Pi.single 0 (s 0) = z + (a+e0) := add_assoc _ _ _
    have q2 : z + (a+e0) + Pi.single 1 (s 1) = z + (a+e0+e1) := add_assoc _ _ _
    have q3 : z + (a+e0+e1) + Pi.single 2 (s 2) = z + s + N • step p := by
      conv_rhs => rw [hse]
      change z + (a+e0+e1) + e2 = z + (e0+e1+e2) + a
      abel
    rw [q0, q1, q2, q3, add_zero]
    have five : ∀ x y z u v : ℝ, (x+y+z+u-v)^2 ≤ 5*(x^2+y^2+z^2+u^2+v^2) := by
      intro x y z u v
      nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (x-u), sq_nonneg (x+v),
        sq_nonneg (y-z), sq_nonneg (y-u), sq_nonneg (y+v), sq_nonneg (z-u), sq_nonneg (z+v),
        sq_nonneg (u+v)]
    refine le_trans (le_of_eq ?_) (five _ _ _ _ _)
    ring
  have := hM 0
  have := hM 1
  have := hM 2
  linarith

/-- Displacements with coordinates at most M. -/
def boxSites (M : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(M:ℤ)) M

theorem mem_box {M : ℕ} {s : Site} : s ∈ boxSites M ↔ ∀ k, |s k| ≤ M := by
  simp only [boxSites, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem box_card (M : ℕ) : ((boxSites M).card : ℝ) = (2*M+1)^3 := by
  have h : (boxSites M).card = (2*M+1)^3 := by
    rw [boxSites, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  rw [h]
  push_cast
  ring

/-- Sum over all pairs which can be joined. The six directions and the box of displacements
count the shapes of the paths. -/
theorem OneStep.pairs (h : OneStep S U D) (hD : 0 ≤ D) (N M : ℕ) (rel : Site → Site → Prop)
    (hrel : ∀ z ∈ S, ∀ y ∈ S, rel z y → (∀ k, |(y-z) k| ≤ M) ∧ ∃ p, Good S p N (y-z) z) :
    ∑ z ∈ S, ∑ y ∈ S, (if rel z y then (U z - U y)^2 else 0) ≤
      6 * (2*M+1)^3 * (5 * (2*(N:ℝ)^2 + 3*(M:ℝ)^2) * D) := by
  let T := fun (p : Fin 3 × Bool) (s z : Site) => if Good S p N s z then (U (z+s) - U z)^2 else 0
  have hT : ∀ p s z, 0 ≤ T p s z := fun p s z => by simp only [T]; split_ifs <;> positivity
  have h1 : ∀ z ∈ S, ∑ y ∈ S, (if rel z y then (U z - U y)^2 else 0) ≤
      ∑ p, ∑ s ∈ boxSites M, T p s z := by
    intro z hz
    rw [Finset.sum_comm, ← Finset.sum_filter]
    calc
      _ = ∑ s ∈ (S.filter (rel z)).image (fun y => y - z), (U z - U (z+s))^2 := by
        rw [Finset.sum_image fun x _ y _ hxy => sub_left_injective hxy]
        exact Finset.sum_congr rfl fun y _ => by rw [add_sub_cancel]
      _ ≤ ∑ s ∈ (S.filter (rel z)).image (fun y => y - z), ∑ p, T p s z := by
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
        obtain ⟨p,hp⟩ := (hrel z hz y hy hr).2
        refine le_trans (le_of_eq ?_)
          (Finset.single_le_sum (fun p _ => hT p (y-z) z) (Finset.mem_univ p))
        simp only [T, ite_eq_left hp]
        ring
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ =>
          Finset.sum_nonneg fun p _ => hT p s z
        intro s hs
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
        exact mem_box.mpr (hrel z hz y hy hr).1
  calc
    _ ≤ ∑ z ∈ S, ∑ p, ∑ s ∈ boxSites M, T p s z := Finset.sum_le_sum h1
    _ = ∑ p, ∑ s ∈ boxSites M, ∑ z ∈ S, T p s z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ ≤ ∑ _p : Fin 3 × Bool, ∑ _s ∈ boxSites M, 5 * (2*(N:ℝ)^2 + 3*(M:ℝ)^2) * D := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun s hs => ?_
      simp only [T]
      rw [← Finset.sum_filter]
      exact h.pair p N s (fun k => by exact_mod_cast mem_box.mp hs k) hD
    _ = _ := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, box_card,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      ring

end Ordered.Charts.Physical
end
